import OMAStatements.S_oeis_a342321

-- Reduction of OEIS A342321 by @dywsy21.
-- The derivative identity was suggested in note 585020
-- by @fabiengrilleau. The degree argument below works for composite n too.

namespace OMA.R_oeis_a342321_R1

open Polynomial hiding bernoulli
open OMA.S_oeis_a342321

-- For e = n mod 2 and m = n + e we construct the integer polynomial
-- F = (n+1)! p n / (X (X-1)^e). Its value at 1 is ±(m+1)! B_m.
-- At each prime l in (m/2,m), the homogeneous reduction of F has
-- multiplicities n-l, 2l-m-2 and n-l+1 at zero, one and infinity.
-- If l avoids the numerator of B_m, none of the three multiplicities
-- can split between two factors. Three such primes exclude every
-- proper factor degree, including at composite indices.
--
-- The first question concerns just the prime divisors of a Bernoulli numerator.
-- The same triple serves indices m and m-1.
def H1 : Prop :=
  ∀ m : ℕ, 18 ≤ m → Even m →
    ∃ r s t : ℕ, r < s ∧ s < t ∧
      ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
        l.Prime ∧ m < 2 * l ∧ l < m ∧ ¬ (l : ℤ) ∣ (bernoulli m).num

-- Small indices have individual finite-field certificates. In order for
-- n = 3,5,6,...,16 the primes are 5,11,13,13,19,13,59,67,19,17,73,19,31.
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≠ 4 → n < 17 →
    ∃ l : ℕ, l.Prime ∧ n < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
      (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
        (X - 1) ^ (n % 2) * Q

section Local

lemma two_roots_bound {K : Type*} [Field K] {G : K[X]} (hG : G ≠ 0) :
    G.rootMultiplicity 0 + G.rootMultiplicity 1 ≤ G.natDegree := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (a := (0 : K)) (b := 1) (by simp)
  have hd := hc.pow.mul_dvd (G.pow_rootMultiplicity_dvd 0) (G.pow_rootMultiplicity_dvd 1)
  have h := natDegree_le_of_dvd hd hG
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one] at h
  exact h

lemma shape_data {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (a b : ℕ)
    {P : K[X]} (he : P = C u * X ^ a * (X - 1) ^ b) :
    P ≠ 0 ∧ P.natDegree = a + b ∧ P.rootMultiplicity 0 = a ∧ P.rootMultiplicity 1 = b := by
  have h0 := pow_ne_zero a (X_sub_C_ne_zero (0 : K))
  have h1 := pow_ne_zero b (X_sub_C_ne_zero (1 : K))
  have hC : C u ≠ 0 := C_ne_zero.mpr hu
  have h01 := mul_ne_zero (mul_ne_zero hC h0) h1
  have he' : P = C u * (X - C 0) ^ a * (X - C 1) ^ b := by simpa using he
  rw [he']
  refine ⟨h01, ?_, ?_, ?_⟩
  · rw [natDegree_mul (mul_ne_zero hC h0) h1, natDegree_C_mul hu, natDegree_pow,
      natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]
  · rw [rootMultiplicity_mul h01, rootMultiplicity_mul (mul_ne_zero hC h0),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero
        (p := (X - C 1 : K[X]) ^ b) (by simp [IsRoot]), zero_add, add_zero]
  · rw [rootMultiplicity_mul h01, rootMultiplicity_mul (mul_ne_zero hC h0),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero
        (p := (X - C 0 : K[X]) ^ a) (by simp [IsRoot]), zero_add, zero_add]

lemma one_nonzero {l : ℕ} {a b : ℤ} (hs : ¬ (l : ℤ) ^ 2 ∣ a * b) :
    (a : ZMod l) ≠ 0 ∨ (b : ZMod l) ≠ 0 := by
  by_contra! h
  rw [sq] at hs
  exact hs (mul_dvd_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2))

lemma root_side {l : ℕ} [Fact l.Prime] {G H : ℤ[X]} (x : ℤ)
    (hs : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval x) :
    (G.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 ∨
    (H.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 := by
  rw [eval_mul] at hs
  have aux (A : ℤ[X]) (h : ((A.eval x : ℤ) : ZMod l) ≠ 0) :
      (A.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 := by
    apply rootMultiplicity_eq_zero
    change (A.map (Int.castRingHom (ZMod l))).eval (Int.castRingHom (ZMod l) x) ≠ 0
    rw [eval_map_apply]
    exact h
  exact (one_nonzero hs).imp (aux G) (aux H)

-- Each of the multiplicities at zero, one and infinity must be
-- allocated in its entirety to one of the two factors.
lemma local_degree {l a b : ℕ} [Fact l.Prime] {G H : ℤ[X]}
    (hpos : 0 < G.natDegree) (hle : G.natDegree ≤ H.natDegree)
    (hd : (G * H).natDegree = a + b + (a + 1))
    (hz : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval 0)
    (ho : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval 1)
    (hi : ¬ (l : ℤ) ^ 2 ∣ (G * H).leadingCoeff)
    {u : ZMod l} (hu : u ≠ 0)
    (he : (G * H).map (Int.castRingHom (ZMod l)) = C u * X ^ a * (X - 1) ^ b) :
    G.natDegree = a ∨ G.natDegree = a + 1 ∨
    G.natDegree = 2 * a + 1 ∨ G.natDegree = b := by
  let φ := Int.castRingHom (ZMod l)
  have hG : G ≠ 0 := by rintro rfl; simp at hpos
  have hH : H ≠ 0 := by rintro rfl; simp at hle; omega
  rw [natDegree_mul hG hH] at hd
  rw [Polynomial.map_mul] at he
  obtain ⟨hne, hdeg, ha, hb⟩ := shape_data hu a b he
  have hG' := left_ne_zero_of_mul hne
  have hH' := right_ne_zero_of_mul hne
  rw [natDegree_mul hG' hH'] at hdeg
  rw [rootMultiplicity_mul hne] at ha hb
  have hgm := two_roots_bound hG'
  have hhm := two_roots_bound hH'
  have hgl : (G.map φ).natDegree ≤ G.natDegree := natDegree_map_le
  have hhl : (H.map φ).natDegree ≤ H.natDegree := natDegree_map_le
  have hn0 := root_side 0 hz
  have hn1 := root_side 1 ho
  rw [Int.cast_zero] at hn0
  rw [Int.cast_one] at hn1
  rw [leadingCoeff_mul] at hi
  have htop : (G.map φ).natDegree = G.natDegree ∨ (H.map φ).natDegree = H.natDegree :=
    (one_nonzero hi).imp (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
      (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
  dsimp only [φ] at hgl hhl htop
  omega

end Local

-- Remove the content before using Gauss's lemma. The modular restrictions
-- apply to any positive-degree splitting of the original integer row.
lemma rational_irreducible {F : ℤ[X]} (hd : 0 < F.natDegree)
    (no_split : ∀ G H : ℤ[X], F = G * H → 0 < G.natDegree → G.natDegree ≤ H.natDegree → False) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  have hn : F ≠ 0 := by rintro rfl; simp at hd
  have hc : F.content ≠ 0 := content_eq_zero_iff.not.mpr hn
  have hd' : 0 < F.primPart.natDegree := by rwa [natDegree_primPart]
  have hu (G : ℤ[X]) (hg : G ∣ F.primPart) (hg0 : G.natDegree = 0) : IsUnit G := by
    rw [eq_C_of_natDegree_eq_zero hg0] at hg ⊢
    exact (F.isPrimitive_primPart _ hg).map C
  have hprim : Irreducible F.primPart := by
    refine ⟨fun h => hd'.ne' (natDegree_eq_zero_of_isUnit h), ?_⟩
    intro G H he
    by_cases hG : G.natDegree = 0
    · exact .inl (hu G ⟨H, he⟩ hG)
    by_cases hH : H.natDegree = 0
    · exact .inr (hu H ⟨G, he.trans (mul_comm ..)⟩ hH)
    have he' := F.eq_C_content_mul_primPart
    rw [he] at he'
    exfalso
    rcases le_total G.natDegree H.natDegree with h | h
    · exact no_split G (C F.content * H) (he'.trans (mul_left_comm ..))
        (Nat.pos_of_ne_zero hG) (by rwa [natDegree_C_mul hc])
    · exact no_split H (C F.content * G) (he'.trans (by ring))
        (Nat.pos_of_ne_zero hH) (by rwa [natDegree_C_mul hc])
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast F.isPrimitive_primPart).mp hprim
  have hc' : IsUnit (C (Int.castRingHom ℚ F.content) : ℚ[X]) :=
    (isUnit_iff_ne_zero.mpr (by simpa using hc : Int.castRingHom ℚ F.content ≠ 0)).map C
  rw [F.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, irreducible_isUnit_mul hc']
  exact hq

lemma finite_field_test {l : ℕ} [Fact l.Prime] {F : ℤ[X]}
    (hd : 0 < F.natDegree) (hl : (F.leadingCoeff : ZMod l) ≠ 0)
    (hir : Irreducible (F.map (Int.castRingHom (ZMod l)))) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  apply rational_irreducible hd
  intro G H he hp hle
  let φ := Int.castRingHom (ZMod l)
  rw [he, leadingCoeff_mul, Int.cast_mul] at hl
  rw [he, Polynomial.map_mul] at hir
  rcases hir.isUnit_or_isUnit rfl with h | h
  · have hgd : (G.map φ).natDegree = G.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero φ (left_ne_zero_of_mul hl)
    exact hp.ne' (hgd.symm.trans (natDegree_eq_zero_of_isUnit h))
  · have hhd : (H.map φ).natDegree = H.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero φ (right_ne_zero_of_mul hl)
    exact (hp.trans_le hle).ne' (hhd.symm.trans (natDegree_eq_zero_of_isUnit h))

lemma factorial_square {l n : ℕ} (hl : l.Prime) (hn : n < 2 * l) :
    ¬ (l : ℤ) ^ 2 ∣ (n.factorial : ℤ) := by
  have hpow : n < l ^ 2 := hn.trans_le (by rw [sq]; exact Nat.mul_le_mul_right l hl.two_le)
  have hlog : Nat.log l n < 2 := Nat.log_lt_of_lt_pow' (by decide) hpow
  have hh : ¬ l ^ 2 ∣ n.factorial := by
    rw [hl.pow_dvd_factorial_iff hlog, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide,
      Finset.sum_singleton, pow_one, not_le, Nat.div_lt_iff_lt_mul hl.pos]
    exact hn
  exact_mod_cast hh

lemma eval_square {l m : ℕ} (hl : l.Prime) (hm : m + 1 < 2 * l)
    (hnum : ¬ (l : ℤ) ∣ (bernoulli m).num) {z : ℤ}
    (hz : (z : ℚ) = ((m + 1).factorial : ℚ) * bernoulli m) :
    ¬ (l : ℤ) ^ 2 ∣ z := by
  have heq : z * ((bernoulli m).den : ℤ) =
      ((m + 1).factorial : ℤ) * (bernoulli m).num := by
    have heq' : (z : ℚ) * ((bernoulli m).den : ℚ) =
        ((m + 1).factorial : ℚ) * (bernoulli m).num := by
      rw [hz, mul_assoc]
      have hden : ((bernoulli m).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli m).den_ne_zero
      rw [← (div_eq_iff hden).mp (bernoulli m).num_div_den]
    exact_mod_cast heq'
  intro hd
  apply factorial_square hl hm
  apply (Nat.prime_iff_prime_int.mp hl).pow_dvd_of_dvd_mul_right 2 hnum
  rw [← heq]
  exact dvd_mul_of_dvd_left hd _

-- For fixed k, at most one of the primes can give k in {a,a+1}
-- since the a's are two apart. At most one can give k in {2a+1,b}
-- since b is even and strictly increases with the prime.
lemma incompatible_degrees {n k r s t : ℕ}
    (hrs : r < s) (hst : s < t)
    (h : ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
      Odd l ∧ l ≤ n ∧ n + n % 2 + 2 ≤ 2 * l ∧
      (k = n - l ∨ k = n - l + 1 ∨ k = 2 * (n - l) + 1 ∨ k = 2 * l - n - n % 2 - 2)) :
    False := by
  obtain ⟨hr, hrn, hr', kr⟩ := h r (.inl rfl)
  obtain ⟨hs, hsn, hs', ks⟩ := h s (.inr (.inl rfl))
  obtain ⟨ht, htn, ht', kt⟩ := h t (.inr (.inr rfl))
  rw [Nat.odd_iff] at hr hs ht
  omega

lemma three_primes {n : ℕ} (hn : 17 ≤ n)
    (hpr : ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
      l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
        ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) {F : ℤ[X]}
    (hd : F.natDegree = n - 1 - n % 2)
    (hc : F.leadingCoeff = (n.factorial : ℤ))
    (hz : F.eval 0 = -((n - 1).factorial : ℤ))
    (ho : ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
      (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2))
    (hmod : ∀ l : ℕ, l.Prime → n + n % 2 < 2 * l → l ≤ n →
      ∃ u : ZMod l, u ≠ 0 ∧ F.map (Int.castRingHom (ZMod l)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - n % 2 - 2)) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  obtain ⟨r, s, t, hrs, hst, h⟩ := hpr
  apply rational_irreducible (by omega)
  intro G H he hp hle
  apply incompatible_degrees (k := G.natDegree) (n := n) hrs hst
  intro l hl
  obtain ⟨hlp, hlb, hlt, hln⟩ := h l hl
  have : Fact l.Prime := ⟨hlp⟩
  have hlN : l ≤ n := by omega
  have hb : n + n % 2 + 2 ≤ 2 * l := by omega
  refine ⟨hlp.odd_of_ne_two (by omega), hlN, hb, ?_⟩
  obtain ⟨u, hu, hshape⟩ := hmod l hlp hlb hlN
  rw [he] at hd hc hz ho hshape
  refine local_degree (l := l) (a := n - l) (b := 2 * l - n - n % 2 - 2)
    hp hle (by omega) ?_ ?_ ?_ hu hshape
  · rw [hz, dvd_neg]
    exact factorial_square hlp (by omega)
  · obtain ⟨z, hs, hz'⟩ := ho
    have hns := eval_square hlp (by omega) hln hz'
    rcases hs with h | h
    · rwa [← h]
    · rwa [h, dvd_neg] at hns
  · rw [hc]
    exact factorial_square hlp (by omega)

section Rows

lemma eulerian_vanish (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) : eulerian n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [eulerian, Nat.sub_eq_zero_of_le (show n ≤ k by omega), zero_mul, add_zero]
      cases n with
      | zero => rw [eulerian, mul_zero]
      | succ n => rw [ih (k + 1) (by omega) (by omega), mul_zero]

lemma eulerian_edge (n : ℕ) : eulerian (n + 1) n = 1 := by
  induction n with
  | zero => rw [eulerian, eulerian]
  | succ n ih =>
    rw [eulerian, eulerian_vanish (n + 1) (n + 1) (by omega) le_rfl, ih]
    simp

lemma eulerian_start (n : ℕ) : eulerian n 0 = 1 := by
  induction n with
  | zero => rw [eulerian]
  | succ n ih => rw [eulerian, ih]

lemma row_data {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    S.natDegree = n - 1 ∧ S.leadingCoeff = (n.factorial : ℤ) ∧
    S.eval 0 = (-1 : ℤ) ^ (n - 1) * (n - 1).factorial := by
  have htop : S.coeff (n - 1) = (n.factorial : ℤ) := by
    rw [hs, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [eulerian_start]
    · intro k hk hk0
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hd : S.natDegree = n - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (htop ▸ by positivity)
    rw [hs]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le ..)
  refine ⟨hd, by rwa [leadingCoeff, hd], ?_⟩
  rw [← coeff_zero_eq_eval_zero, hs, finsetSum_coeff,
    Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.mpr (by omega))]
  · have he : eulerian n (n - 1) = 1 := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using eulerian_edge (n - 1)
    rw [coeff_C_mul_X_pow]
    simp [he, show n - (n - 1) = 1 by omega]
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma row_scaled {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    C ((n + 1).factorial : ℚ) * p n = X * S.map (Int.castRingHom ℚ) := by
  rw [p, Finset.sum_range_succ, eulerian_vanish n n (by omega) le_rfl,
    Nat.cast_zero, mul_zero, zero_div, map_zero, zero_mul, add_zero, Finset.mul_sum,
    hs, Polynomial.map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, mul_left_comm X,
    ← pow_succ', show n - 1 - k + 1 = n - k by omega, ← mul_assoc, ← C_mul]
  congr 2
  have hch : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
  rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk.le]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma row_map {n : ℕ} {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) (l : ℕ) :
    S.map (Int.castRingHom (ZMod l)) =
      ∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k) := by
  simp only [hs, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

lemma value_one (S : ℤ[X]) :
    (S.map (Int.castRingHom ℚ)).eval 1 = (S.eval 1 : ℤ) := by
  simp

section Moments

-- Worpitzky's identity in the falling factorial basis.
lemma eulerian_shift (n : ℕ) (f : ℕ → ℚ[X]) :
    (∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ[X]) * f k) =
      ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
        (((k : ℚ[X]) + 1) * f k + ((n : ℚ[X]) - k) * f (k + 1)) := by
  have htop : eulerian n (n + 1) = 0 := by
    cases n with
    | zero => rw [eulerian]
    | succ n => exact eulerian_vanish _ _ (by omega) (by omega)
  let A := fun k : ℕ => (eulerian n k : ℚ[X]) * (((k : ℚ[X]) + 1) * f k)
  let B := fun k : ℕ => (eulerian n k : ℚ[X]) * (((n : ℚ[X]) - k) * f (k + 1))
  have ha : ∑ k ∈ Finset.range (n + 2), A k = ∑ k ∈ Finset.range (n + 1), A k := by
    rw [Finset.sum_range_succ _ (n + 1)]
    simp [A, htop]
  have hstep (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (eulerian (n + 1) (k + 1) : ℚ[X]) * f (k + 1) = A (k + 1) + B k := by
    rw [Finset.mem_range] at hk
    dsimp [A, B]
    rw [eulerian, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [mul_add (eulerian n _ : ℚ[X]), Finset.sum_add_distrib]
  change _ = (∑ k ∈ Finset.range (n + 1), A k) + ∑ k ∈ Finset.range (n + 1), B k
  rw [← ha, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' A (n + 1),
    Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_right_comm]
  simp [A, eulerian_start]

lemma falling_right (n k : ℕ) :
    (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])) =
      (descPochhammer ℚ n).comp (X + (k : ℚ[X])) * (X + (k : ℚ[X]) - (n : ℚ[X])) := by
  rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp]

lemma falling_left (n k : ℕ) :
    (descPochhammer ℚ (n + 1)).comp (X + ((k + 1 : ℕ) : ℚ[X])) =
      (X + (k : ℚ[X]) + 1) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) := by
  rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp,
    X_comp, one_comp, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

lemma worpitzky (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
      (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) = (n.factorial : ℚ[X]) * X ^ n := by
  induction n with
  | zero => simp [eulerian]
  | succ n ih =>
    rw [eulerian_shift n (fun k => (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X]))),
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = ((n + 1 : ℕ) : ℚ[X]) * X *
          (∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
            (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [falling_right, falling_left, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [ih]; ring

lemma moment_exists : ∃ L : ℚ[X] →ₗ[ℚ] ℚ, ∀ i : ℕ, L (X ^ i) = bernoulli i := by
  refine ⟨(basisMonomials ℚ).constr ℚ bernoulli, fun i => ?_⟩
  simpa only [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, C_1, one_mul] using
    (basisMonomials ℚ).constr_basis ℚ bernoulli i

lemma moment_const (L : ℚ[X] →ₗ[ℚ] ℚ) (c : ℚ) (P : ℚ[X]) :
    L (C c * P) = c * L P := by rw [C_mul', map_smul, smul_eq_mul]

lemma moment_nat (L : ℚ[X] →ₗ[ℚ] ℚ) (c : ℕ) (P : ℚ[X]) :
    L ((c : ℚ[X]) * P) = (c : ℚ) * L P := by rw [← C_eq_natCast, moment_const]

-- The Bernoulli functional of a forward difference is the derivative at zero.
lemma forward_difference (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    (P : ℚ[X]) :
    L (P.comp (X + 1) - P) = (derivative P).eval 0 := by
  have hm (n : ℕ) : L ((X + 1) ^ n - X ^ n) = (derivative (X ^ n)).eval 0 := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
      mul_one, add_sub_cancel_right, map_sum, ← coeff_zero_eq_eval_zero, coeff_derivative,
      coeff_X_pow]
    have he (j : ℕ) : L ((X : ℚ[X]) ^ j * 1 ^ (n - j) * (n.choose j : ℚ[X])) =
        (n.choose j : ℚ) * bernoulli j := by
      rw [one_pow, mul_one, mul_comm, moment_nat, hL]
    simp only [he, _root_.sum_bernoulli, zero_add, Nat.cast_zero, mul_one, eq_comm]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_comp, add_sub_add_comm, map_add, hP, hQ, map_add, eval_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← mul_sub,
      moment_const, hm, derivative_mul, derivative_C, zero_mul, zero_add, eval_C_mul]

lemma falling_derivative {n k : ℕ} (hk : k ≤ n) :
    (derivative ((descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])))).eval 0 =
      (-1 : ℚ) ^ (n - k) * k.factorial * (n - k).factorial := by
  have hminus (d : ℕ) : (descPochhammer ℚ d).eval (-1) = (-1 : ℚ) ^ d * d.factorial := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring
  have he : (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])) =
      (descPochhammer ℚ k).comp (X + (k : ℚ[X])) * descPochhammer ℚ (n - k + 1) := by
    have hd := descPochhammer_mul ℚ k (n - k + 1)
    rw [show k + (n - k + 1) = n + 1 by omega] at hd
    rw [← hd, mul_comp, comp_assoc, sub_comp, X_comp, natCast_comp, add_sub_cancel_right, comp_X]
  rw [he, derivative_mul, eval_add, eval_mul, descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero (n - k)),
    mul_zero, zero_add, eval_mul, eval_comp, eval_add, eval_X, zero_add, eval_natCast,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self,
    descPochhammer_succ_left ℚ (n - k), derivative_mul, derivative_X, eval_add, eval_mul,
    eval_one, eval_comp, eval_sub, eval_X, eval_one, zero_sub, hminus, eval_mul, eval_X]
  ring

lemma falling_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    ((n : ℚ) + 1) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) =
      (-1 : ℚ) ^ (n - k) * k.factorial * (n - k).factorial := by
  have he := forward_difference L hL ((descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])))
  rw [falling_derivative hk, comp_assoc, add_comp, X_comp, natCast_comp,
    show (X + 1 + (k : ℚ[X]) : ℚ[X]) = X + ((k + 1 : ℕ) : ℚ[X]) by push_cast; ring,
    falling_left, falling_right] at he
  rw [show (X + (k : ℚ[X]) + 1) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) -
        (descPochhammer ℚ n).comp (X + (k : ℚ[X])) * (X + (k : ℚ[X]) - (n : ℚ[X])) =
        ((n + 1 : ℕ) : ℚ[X]) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) by push_cast; ring,
      moment_nat, Nat.cast_add, Nat.cast_one] at he
  exact he

lemma falling_next_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    ((n : ℚ) + 2) * L (X * (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) =
      -((k : ℚ) + 1) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
  have hn := falling_moment L hL hk
  have hs := falling_moment L hL (show k ≤ n + 1 by omega)
  rw [falling_right, mul_comm _ (X + (k : ℚ[X]) - (n : ℚ[X])), sub_mul, add_mul X, map_sub, map_add, moment_nat,
    moment_nat, show n + 1 - k = n - k + 1 by omega, pow_succ, Nat.factorial_succ] at hs
  push_cast at hs
  rw [Nat.cast_sub hk] at hs
  linear_combination hs + ((n : ℚ) - k + 1) * hn

lemma normalized_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℚ) ^ n * (n.factorial : ℚ) *
      ((-1 : ℚ) ^ k * (eulerian n k : ℚ) / ((n + 1 : ℚ) * (n.choose k : ℚ))) =
      (eulerian n k : ℚ) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
  have hs : (-1 : ℚ) ^ n * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (n - k) := by
    rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have hn := falling_moment L hL hk
  have hc : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
  rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.cast_mul, Nat.cast_mul]
  field_simp
  linear_combination (eulerian n k : ℚ) * (k.factorial : ℚ) * (n - k).factorial * hs -
    (eulerian n k : ℚ) * hn

lemma value_moment (n : ℕ) :
    (-1 : ℚ) ^ n * (p n).eval 1 = bernoulli n := by
  obtain ⟨L, hL⟩ := moment_exists
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_comm (n.factorial : ℚ), ← hL, ← moment_nat, ← worpitzky, map_sum]
  simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
    Finset.mul_sum, moment_nat]
  apply Finset.sum_congr rfl
  intro k hk
  exact normalized_moment L hL (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma derivative_moment (n : ℕ) :
    (-1 : ℚ) ^ n * (derivative (p n)).eval 1 =
      ((n : ℚ) + 1) * bernoulli n + ((n : ℚ) + 2) * bernoulli (n + 1) := by
  obtain ⟨L, hL⟩ := moment_exists
  have hx : (n.factorial : ℚ) * bernoulli (n + 1) = L (X * ((n.factorial : ℚ[X]) * X ^ n)) := by
    rw [mul_left_comm X, ← pow_succ', moment_nat, hL]
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_comm (n.factorial : ℚ), mul_add (n.factorial : ℚ),
    mul_left_comm (n.factorial : ℚ) ((n : ℚ) + 1), mul_left_comm (n.factorial : ℚ) ((n : ℚ) + 2),
    hx, ← hL n, ← moment_nat, ← worpitzky, Finset.mul_sum, map_sum, map_sum]
  simp only [p, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← mul_assoc, normalized_moment L hL hkn, Nat.cast_sub hkn,
    moment_nat, mul_left_comm X (eulerian n k : ℚ[X]), moment_nat,
    mul_left_comm ((n : ℚ) + 2) (eulerian n k : ℚ), falling_next_moment L hL hkn]
  ring

lemma moments (n : ℕ) (hn : 3 ≤ n) :
    (p n).eval 1 = bernoulli n ∧
    (Odd n → (derivative (p n)).eval 1 = -((n : ℚ) + 2) * bernoulli (n + 1)) := by
  have hv := value_moment n
  constructor
  · rcases Nat.even_or_odd n with h | h
    · rwa [h.neg_one_pow, one_mul] at hv
    · rw [bernoulli_eq_zero_of_odd h (by omega)] at hv ⊢
      exact (mul_eq_zero.mp hv).resolve_left (by simp)
  · intro ho
    have hd := derivative_moment n
    rw [ho.neg_one_pow, neg_one_mul, bernoulli_eq_zero_of_odd ho (by omega),
      mul_zero, zero_add] at hd
    rw [neg_mul]
    exact neg_eq_iff_eq_neg.mp hd

end Moments

lemma integral_factor {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hz : S.eval 0 = (-1 : ℤ) ^ (n - 1) * (n - 1).factorial)
    (hs : C ((n + 1).factorial : ℚ) * p n = X * S.map (Int.castRingHom ℚ)) :
    ∃ F : ℤ[X], S = (X - 1) ^ (n % 2) * F ∧
      F.eval 0 = -((n - 1).factorial : ℤ) ∧
      ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
        (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2) := by
  have hs1 := congrArg (eval (1 : ℚ)) hs
  rw [eval_mul, eval_C, (moments n hn).1, eval_mul, eval_X, one_mul, value_one] at hs1
  rcases Nat.even_or_odd n with h | h
  · have hodd : Odd (n - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega
    rw [Nat.even_iff] at h
    rw [hodd.neg_one_pow, neg_one_mul] at hz
    refine ⟨S, by rw [h, pow_zero, one_mul], hz, S.eval 1, .inl rfl, ?_⟩
    simpa only [h, add_zero] using hs1.symm
  · have hm := Nat.odd_iff.mp h
    have he : Even (n - 1) := by rw [Nat.even_iff]; omega
    rw [he.neg_one_pow, one_mul] at hz
    rw [bernoulli_eq_zero_of_odd h (by omega), mul_zero] at hs1
    have hroot : IsRoot S 1 := by
      rw [IsRoot]
      exact_mod_cast hs1.symm
    obtain ⟨F, hF⟩ := dvd_iff_isRoot.mpr hroot
    rw [map_one] at hF
    refine ⟨F, by rw [hm, pow_one, hF], ?_, -F.eval 1, .inr rfl, ?_⟩
    · rw [hF, eval_mul, eval_sub, eval_X, eval_one, zero_sub, neg_one_mul] at hz
      exact neg_eq_iff_eq_neg.mp hz
    · rw [hF, Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one] at hs
      have hd := congrArg (fun P : ℚ[X] => (derivative P).eval 1) hs
      simp only [derivative_mul, derivative_C, derivative_X, map_sub, derivative_one, eval_add,
        eval_mul, eval_C, eval_one, eval_X, eval_sub, value_one, (moments n hn).2 h,
        zero_mul, zero_add, add_zero, sub_zero, sub_self, one_mul] at hd
      rw [hm, Nat.factorial_succ (n + 1), Int.cast_neg, ← hd]
      push_cast
      ring

end Rows

section Congruence

lemma signed_step (l n k : ℕ) :
    (eulerian (n + 1) (k + 1) : ZMod l) =
      ((k : ZMod l) + 2) * eulerian n (k + 1) +
      ((n : ZMod l) - k) * eulerian n k := by
  rw [eulerian, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rcases le_or_gt k n with h | h
  · rw [Nat.cast_sub h]
  · have hv : eulerian n k = 0 := by
      cases n with
      | zero =>
        cases k with
        | zero => omega
        | succ k => rw [eulerian]
      | succ n => exact eulerian_vanish _ _ (by omega) (by omega)
    rw [hv, Nat.cast_zero, mul_zero, mul_zero]

lemma alternating_row (l n k : ℕ) :
    (eulerian n k : ZMod l) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ZMod l) ^ j * (n + 1).choose j *
        ((k : ZMod l) + 1 - j) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [eulerian]
    | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hz : (∑ j ∈ Finset.range k, (-1 : ZMod l) ^ (j + 1 + 1) *
          (0 + 1).choose (j + 1 + 1) * (((k + 1 : ℕ) : ZMod l) + 1 - (↑(j + 1 + 1 : ℕ))) ^ 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
      rw [hz]
      simp [eulerian]
  | succ n ih =>
    cases k with
    | zero => simp [eulerian_start]
    | succ k =>
      rw [signed_step, ih (k + 1), ih k, Finset.sum_range_succ' _ (k + 1),
        Finset.sum_range_succ' _ (k + 1), mul_add, add_right_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        have hch := congrArg (fun v : ℕ => (v : ZMod l)) (Nat.add_one_mul_choose_eq (n + 1) j)
        rw [Nat.choose_succ_succ' (n + 1) j] at hch ⊢
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hch ⊢
        rw [add_sub_add_right_eq_sub, pow_succ (-1 : ZMod l) j,
          pow_succ _ n]
        linear_combination (-1 : ZMod l) ^ j * ((k : ZMod l) + 1 - j) ^ n * hch
      · simp only [Nat.cast_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, sub_zero,
          Nat.cast_add, pow_succ]
        ring

lemma prime_row {l : ℕ} [Fact l.Prime] (k : ℕ) (hk : k < l) :
    (eulerian l k : ZMod l) = 1 := by
  rw [alternating_row]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ j ∈ Finset.range k, (-1 : ZMod l) ^ (j + 1 + 1) *
        (l + 1).choose (j + 1 + 1) * (((k + 1 : ℕ) : ZMod l) + 1 - (↑(j + 1 + 1 : ℕ))) ^ l) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have hd : l ∣ (l + 1).choose (j + 1 + 1) :=
        (Fact.out : l.Prime).dvd_choose (by omega) (by omega) (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero, zero_mul]
    rw [hz]
    simp [ZMod.pow_card]
    ring

lemma constant_window {l : ℕ} [Fact l.Prime] (a k : ℕ) (ha : a ≤ k) (hk : k < l) :
    (eulerian (l + a) k : ZMod l) = ((a + 1).factorial : ZMod l) := by
  induction a generalizing k with
  | zero => simpa using prime_row k hk
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [← Nat.add_assoc, signed_step, ih (k + 1) (by omega) hk, ih k (by omega) (by omega),
        Nat.factorial_succ (a + 1)]
      push_cast
      rw [ZMod.natCast_self]
      ring

-- Inside the surviving window the two factorials are a binomial
-- coefficient times a constant, by taking the ratio at successive j.
lemma factorial_window {l a b : ℕ} [Fact l.Prime] (hab : a + 2 + b = l)
    (j : ℕ) (hj : j ≤ b) :
    ((a + 1 + j).factorial : ZMod l) * (l - 1 - j).factorial =
      ((a + 1).factorial : ZMod l) * (l - 1).factorial * b.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : ((j + 1 : ℕ) : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have he : ((b - j : ℕ) : ZMod l) = - ((a + 1 + j + 1 : ℕ) : ZMod l) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show b - j + (a + 1 + j + 1) = l by omega,
        ZMod.natCast_self]
    have hf : ((l - 1 - j).factorial : ZMod l) =
        - ((j + 1 : ℕ) : ZMod l) * (l - 1 - (j + 1)).factorial := by
      have he' : ((l - 1 - j : ℕ) : ZMod l) = - ((j + 1 : ℕ) : ZMod l) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show l - 1 - j + (j + 1) = l by omega,
          ZMod.natCast_self]
      rw [← he']
      have e : l - 1 - j = l - 1 - (j + 1) + 1 := by omega
      conv_lhs => rw [e, Nat.factorial_succ, Nat.cast_mul, ← e]
    have hc := congrArg (fun v : ℕ => (v : ZMod l)) (Nat.choose_succ_right_eq b j)
    simp only [Nat.cast_mul, he] at hc
    apply mul_right_cancel₀ hn
    rw [mul_assoc _ (↑(b.choose (j + 1)) : ZMod l), hc, ← mul_assoc, ← ih (by omega),
      hf, ← Nat.add_assoc, Nat.factorial_succ (a + 1 + j), Nat.cast_mul]
    ring

lemma row_congruence (n l : ℕ) (hn : 17 ≤ n) (hl : l.Prime)
    (hb : n + n % 2 < 2 * l) (hln : l ≤ n) :
    ∃ u : ZMod l, u ≠ 0 ∧
      (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - 2) := by
  have : Fact l.Prime := ⟨hl⟩
  set a := n - l
  set b := 2 * l - n - 2
  have hna : l + a = n := by omega
  have hab : a + 2 + b = l := by omega
  have hfact (k : ℕ) (hk : k < l) : (k.factorial : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hl.dvd_factorial]
    exact hk.not_ge
  have hzero (k : ℕ) (hk : l ≤ k) : (k.factorial : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hl.dvd_factorial.mpr hk)
  let u : ZMod l := (-1) ^ (a + 1) * (a + 1).factorial *
    ((a + 1).factorial * ((l - 1).factorial : ZMod l))
  refine ⟨u, mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (hfact _ (by omega))) (mul_ne_zero (hfact _ (by omega)) (hfact _ (by omega))), ?_⟩
  ext i
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, mul_assoc (C u), coeff_C_mul, coeff_X_pow_mul']
    by_cases hi : i < a
    · rw [if_neg (show ¬ a ≤ i by omega), mul_zero, hzero (n - 1 - i) (by omega),
        mul_zero, zero_mul, ite_self]
    rw [if_pos (show a ≤ i by omega), show (X - 1 : (ZMod l)[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    by_cases hj : b < i - a
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, mul_zero,
        hzero (n - (n - 1 - i)) (by omega), mul_zero, ite_self]
    rw [if_pos (show i = n - 1 - (n - 1 - i) by omega)]
    have hw := constant_window (l := l) a (n - 1 - i) (by omega) (by omega)
    rw [hna] at hw
    have hf := factorial_window hab (i - a) (by omega)
    rw [hw, show n - (n - 1 - i) = a + 1 + (i - a) by omega,
      show n - 1 - i = l - 1 - (i - a) by omega, mul_assoc, mul_comm (↑(l - 1 - (i - a)).factorial : ZMod l),
      hf, show l - 1 - (i - a) = a + 1 + (b - (i - a)) by omega, pow_add]
    dsimp [u]
    ring
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

end Congruence

lemma quotient_shape {n l : ℕ} (hn : 17 ≤ n) (hl : l.Prime)
    (hb : n + n % 2 < 2 * l) (hln : l ≤ n)
    {F S : ℤ[X]} (hf : S = (X - 1) ^ (n % 2) * F)
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    ∃ u : ZMod l, u ≠ 0 ∧ F.map (Int.castRingHom (ZMod l)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - n % 2 - 2) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨u, hu, he⟩ := row_congruence n l hn hl hb hln
  have hrow := (row_map hs l).trans he
  rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    Polynomial.map_one] at hrow
  refine ⟨u, hu, ?_⟩
  have hne : (X - 1 : (ZMod l)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod l)
  apply mul_left_cancel₀ (pow_ne_zero (n % 2) hne)
  rw [hrow, mul_left_comm, ← pow_add,
    show n % 2 + (2 * l - n - n % 2 - 2) = 2 * l - n - 2 by omega]

lemma quotient_irreducible {n : ℕ} (hn : 3 ≤ n)
    (cert :
      (17 ≤ n ∧ ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
        l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
          ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) ∨
      (∃ l : ℕ, l.Prime ∧ n < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
        (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
          k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
          (X - 1) ^ (n % 2) * Q))
    {F S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k))
    (hf : S = (X - 1) ^ (n % 2) * F)
    (hz : F.eval 0 = -((n - 1).factorial : ℤ))
    (ho : ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
      (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2)) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  obtain ⟨hd, hc, _⟩ := row_data hn hs
  have hF : F ≠ 0 := by
    intro h
    rw [hf, h, mul_zero, natDegree_zero] at hd
    omega
  have hx : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  rw [hf, natDegree_mul (pow_ne_zero _ hx) hF, natDegree_pow,
    show (X - 1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℤ), mul_one] at hd
  rw [hf, leadingCoeff_mul, leadingCoeff_pow,
    show (X - 1 : ℤ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_sub_C (1 : ℤ),
    one_pow, one_mul] at hc
  rcases cert with ⟨hge, hpr⟩ | hmod
  · apply three_primes hge hpr (by omega) hc hz ho
    intro l hl hb hln
    exact quotient_shape hge hl hb hln hf hs
  · obtain ⟨l, hl, hln, Q, hQ, he⟩ := hmod
    have : Fact l.Prime := ⟨hl⟩
    have hrow := (row_map hs l).trans he
    rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hrow
    have hne' : (X - 1 : (ZMod l)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod l)
    have hq := mul_left_cancel₀ (pow_ne_zero (n % 2) hne') hrow
    apply finite_field_test (l := l) (by omega)
    · rw [hc, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, hl.dvd_factorial]
      exact hln.not_ge
    · rw [hq]
      exact hQ

-- A certificate at just one index suffices to conclude that instance.
lemma criterion (n : ℕ) (hn : 3 ≤ n)
    (cert :
      (17 ≤ n ∧ ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
        l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
          ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) ∨
      (∃ l : ℕ, l.Prime ∧ n < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
        (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
          k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
          (X - 1) ^ (n % 2) * Q)) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  let S : ℤ[X] := ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)
  have hscaled := row_scaled hn (S := S) rfl
  obtain ⟨F, hf, hz, ho⟩ := integral_factor hn (S := S) (row_data hn rfl).2.2 hscaled
  have hir := quotient_irreducible hn cert rfl hf hz ho
  let c : ℚ := (n + 1).factorial
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨C c⁻¹ * F.map (Int.castRingHom ℚ), ?_, ?_⟩
  · rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hscaled
    calc
      p n = C c⁻¹ * (C c * p n) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = _ := by rw [show C c * p n = _ from hscaled]; ring
  · exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C)).mpr hir

lemma assembled (h1 : H1) (h2 : H2)
    (n : ℕ) (hn : 3 ≤ n) (hne : n ≠ 4) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  apply criterion n hn
  rcases lt_or_ge n 17 with hlt | hge
  · exact .inr (h2 n hn hne hlt)
  · exact .inl ⟨hge, h1 _ (by omega) (by rw [Nat.even_iff]; omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342321.main := by
  intro h1 h2
  constructor
  · intro n hn he
    simpa only [Nat.even_iff.mp he, pow_zero, mul_one] using
      assembled h1 h2 n (by omega) (by omega)
  · intro n hn ho
    have hm := Nat.odd_iff.mp ho
    simpa only [hm, pow_one, show (X : ℚ[X]) * (X - 1) = X ^ 2 - X by ring] using
      assembled h1 h2 n hn (by omega)

end OMA.R_oeis_a342321_R1
