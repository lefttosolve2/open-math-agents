import OMAStatements.S_mo_362145

/-!
The proof splits common prime divisors at the box width. Below that width,
residue classes give a summable inverse-square estimate. Above it, each
nonzero row has only boundedly many prime divisors and each residue occurs
at most once. Dividing by a linear factor bounds the number of residue
classes that lift to roots modulo a high prime power.

For an exact positive gcd, a finite initial segment of primes gives a
periodic event. The Chinese remainder theorem factors its limiting
density, and the common-prime tail bounds the error when that segment grows.
-/

section

open Polynomial

namespace OMA.S_mo_362145

lemma specialize_coeff {r : ℕ} (c : Fin (r + 1) → ℤ) (a : ℤ) (i : Fin (r + 1)) :
    (specialize c a).coeff i = c i * a ^ (r - i.val) := by
  classical
  rw [specialize, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hji
    rw [coeff_C_mul_X_pow, if_neg (fun h => hji (Fin.ext h.symm))]
  · simp

lemma specialize_natDegree_le {r : ℕ} (c : Fin (r + 1) → ℤ) (a : ℤ) :
    (specialize c a).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [specialize, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by
    have hi : i.val < n := lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hn
    rw [coeff_C_mul_X_pow, if_neg (ne_of_gt hi)]

lemma specialize_natDegree {r : ℕ} (c : Fin (r + 1) → ℤ) (a : ℤ)
    (hc : c (Fin.last r) ≠ 0) : (specialize c a).natDegree = r := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (specialize_natDegree_le c a)
  have he : (specialize c a).coeff r = c (Fin.last r) := by
    simpa using specialize_coeff c a (Fin.last r)
  exact he.symm ▸ hc

lemma specialize_leadingCoeff {r : ℕ} (c : Fin (r + 1) → ℤ) (a : ℤ)
    (hc : c (Fin.last r) ≠ 0) : (specialize c a).leadingCoeff = c (Fin.last r) := by
  rw [Polynomial.leadingCoeff, specialize_natDegree c a hc]
  simpa using specialize_coeff c a (Fin.last r)

lemma abs_eval_specialize_le {r : ℕ} (c : Fin (r + 1) → ℤ) {X a x : ℤ}
    (ha : |a| ≤ X) (hx : |x| ≤ X) :
    |(specialize c a).eval x| ≤ (∑ i, |c i|) * X ^ r := by
  have hX : 0 ≤ X := (abs_nonneg a).trans ha
  calc
    |(specialize c a).eval x| = |∑ i : Fin (r + 1), (c i * a ^ (r - i.val)) * x ^ i.val| := by
      simp [specialize, eval_finsetSum, eval_mul]
    _ ≤ ∑ i : Fin (r + 1), |(c i * a ^ (r - i.val)) * x ^ i.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (r + 1), |c i| * X ^ r := by
      apply Finset.sum_le_sum
      intro i _
      have hpow : X ^ (r - i.val) * X ^ i.val = X ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
      rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc, ← hpow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) ha _) (pow_le_pow_left₀ (abs_nonneg x) hx _)
          (pow_nonneg (abs_nonneg x) _) (pow_nonneg hX _))
        (abs_nonneg _)
    _ = _ := Finset.sum_mul _ _ _ |>.symm

end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

lemma zmod_eval_eq_zero_iff {p : ℕ} (f : ℤ[X]) (a : ℤ) :
    (f.map (Int.castRingHom (ZMod p))).eval (a : ZMod p) = 0 ↔ (p : ℤ) ∣ f.eval a := by
  change (f.map (Int.castRingHom (ZMod p))).eval (Int.castRingHom (ZMod p) a) = 0 ↔ _
  rw [eval_map_apply]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) p

lemma map_zmod_ne_zero_of_not_dvd_leadingCoeff {p : ℕ} (f : ℤ[X])
    (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hf
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mp
  have hcoeff := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) h
  change (Int.castRingHom (ZMod p)) f.leadingCoeff = 0
  simpa only [coeff_map, leadingCoeff, coeff_zero] using hcoeff

lemma card_filter_dvd_eval_le_of_injOn {p : ℕ} (hp : p.Prime) (f : ℤ[X]) (s : Finset ℤ)
    (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) (hinj : Set.InjOn (fun a : ℤ => (a : ZMod p)) s) :
    (s.filter (fun a => (p : ℤ) ∣ f.eval a)).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  classical
  let t := s.filter (fun a => (p : ℤ) ∣ f.eval a)
  have hti : Set.InjOn (fun a : ℤ => (a : ZMod p)) t := by
    intro a ha b hb hab
    exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [show (s.filter (fun a => (p : ℤ) ∣ f.eval a)).card = t.card by rfl,
    ← Finset.card_image_of_injOn hti]
  refine (Polynomial.card_le_degree_of_subset_roots (p := f.map (Int.castRingHom (ZMod p))) ?_).trans
    Polynomial.natDegree_map_le
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
  apply (Polynomial.mem_roots (map_zmod_ne_zero_of_not_dvd_leadingCoeff f hf)).mpr
  exact (zmod_eval_eq_zero_iff f x).mpr (Finset.mem_filter.mp hx).2

lemma zmod_injOn_Icc_of_sub_lt {p : ℕ} {lo hi : ℤ} (hlen : hi - lo < (p : ℤ)) :
    Set.InjOn (fun a : ℤ => (a : ZMod p)) (Finset.Icc lo hi : Set ℤ) := by
  intro a ha b hb hab
  change a ∈ Finset.Icc lo hi at ha
  change b ∈ Finset.Icc lo hi at hb
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  by_contra hne
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hne))
  have hle' : (p : ℤ) ≤ |b - a| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  have habs : |b - a| ≤ hi - lo := abs_le.mpr ⟨by omega, by omega⟩
  exact (not_lt_of_ge (hle'.trans habs)) hlen

lemma card_Icc_filter_dvd_eval_le {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {lo hi : ℤ}
    (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) (hlen : hi - lo < (p : ℤ)) :
    ((Finset.Icc lo hi).filter (fun a => (p : ℤ) ∣ f.eval a)).card ≤ f.natDegree :=
  card_filter_dvd_eval_le_of_injOn hp f _ hf (zmod_injOn_Icc_of_sub_lt hlen)

end OMA.S_mo_362145

end

section

open Polynomial
open scoped Classical

namespace OMA.S_mo_362145

lemma card_large_primeFactors_le {n B k : ℕ} (hn : n ≠ 0) (hB : 1 < B)
    (hsize : n < B ^ (k + 1)) :
    (n.primeFactors.filter (B ≤ ·)).card ≤ k := by
  let s := n.primeFactors.filter (B ≤ ·)
  have hprod : B ^ s.card ≤ n := calc
    B ^ s.card = ∏ _p ∈ s, B := (Finset.prod_const B).symm
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hB).mp (hprod.trans_lt hsize))

lemma card_Icc_filter_exists_large_prime_dvd_eval_le
    (g : ℤ[X]) (n : ℤ) {lo hi : ℤ} {B k : ℕ} (hn : n ≠ 0) (hB : 1 < B)
    (hsize : n.natAbs < B ^ (k + 1))
    (hlen : hi - lo < (B : ℤ)) (hlc : g.leadingCoeff ≠ 0)
    (hcoeff : g.leadingCoeff.natAbs < B) :
    ((Finset.Icc lo hi).filter
      (fun y => ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ (p : ℤ) ∣ n ∧ (p : ℤ) ∣ g.eval y)).card ≤
      k * g.natDegree := by
  classical
  let s := n.natAbs.primeFactors.filter (B ≤ ·)
  let t (p : ℕ) := (Finset.Icc lo hi).filter (fun y => (p : ℤ) ∣ g.eval y)
  have hs : s.card ≤ k :=
    card_large_primeFactors_le (by omega) hB hsize
  have ht : ∀ p ∈ s, (t p).card ≤ g.natDegree := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply card_Icc_filter_dvd_eval_le (Nat.prime_of_mem_primeFactors hp'.1)
    · intro hdiv
      have h := Int.natAbs_le_of_dvd_ne_zero hdiv hlc
      simp only [Int.natAbs_natCast] at h
      exact (not_lt_of_ge (hp'.2.trans h)) hcoeff
    · exact hlen.trans_le (by exact_mod_cast hp'.2)
  calc
    _ ≤ (s.biUnion t).card := Finset.card_le_card fun y hy => by
      obtain ⟨hy', p, hp, hBp, hpn, hpy⟩ := Finset.mem_filter.mp hy
      have hpn' : p ∣ n.natAbs := by
        exact_mod_cast (Int.dvd_natAbs.mpr hpn)
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn', by omega⟩, hBp⟩,
        Finset.mem_filter.mpr ⟨hy', hpy⟩⟩
    _ ≤ ∑ p ∈ s, (t p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ s, g.natDegree := Finset.sum_le_sum ht
    _ = s.card * g.natDegree := by simp
    _ ≤ k * g.natDegree := Nat.mul_le_mul_right g.natDegree hs

end OMA.S_mo_362145

end

section

open Polynomial
open scoped Classical

namespace OMA.S_mo_362145

lemma card_large_common_prime_specialize_row {r X : ℕ} (c : Fin (r + 1) → ℤ)
    {a b x : ℤ} (hc : c (Fin.last r) ≠ 0) (hX : 0 < X)
    (hcoeffSum : ∑ i, |c i| ≤ (X : ℤ))
    (ha : |a| ≤ (X : ℤ)) (hx : |x| ≤ (X : ℤ)) (hn : (specialize c a).eval x ≠ 0) :
    ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter
      (fun y => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
        (p : ℤ) ∣ (specialize c a).eval x ∧ (p : ℤ) ∣ (specialize c b).eval y)).card ≤ r * r := by
  refine le_trans ?_ (le_of_eq (congrArg (r * ·) (specialize_natDegree c b hc)))
  apply card_Icc_filter_exists_large_prime_dvd_eval_le (specialize c b) ((specialize c a).eval x)
    hn (by omega)
  · have hval : |(specialize c a).eval x| ≤ (X : ℤ) ^ (r + 1) := calc
      _ ≤ (∑ i, |c i|) * (X : ℤ) ^ r := abs_eval_specialize_le c ha hx
      _ ≤ (X : ℤ) * (X : ℤ) ^ r :=
        mul_le_mul_of_nonneg_right hcoeffSum (pow_nonneg (Int.natCast_nonneg X) _)
      _ = _ := by rw [pow_succ, mul_comm]
    have hval' : ((specialize c a).eval x).natAbs ≤ X ^ (r + 1) := by
      rw [← Int.natCast_natAbs] at hval
      exact_mod_cast hval
    exact hval'.trans_lt (pow_lt_pow_left₀ (by omega) (Nat.zero_le _) (by omega))
  · push_cast
    omega
  · rwa [specialize_leadingCoeff c b hc]
  · rw [specialize_leadingCoeff c b hc]
    have hterm : |c (Fin.last r)| ≤ ∑ i, |c i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ _)
    have hterm' := hterm.trans hcoeffSum
    rw [← Int.natCast_natAbs] at hterm'
    have : (c (Fin.last r)).natAbs ≤ X := by exact_mod_cast hterm'
    omega

end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Classical Topology

namespace OMA.S_mo_362145

lemma card_filter_eval_eq_zero_le (f : ℤ[X]) (s : Finset ℤ) (hf : f ≠ 0) :
    (s.filter (fun x => f.eval x = 0)).card ≤ f.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hf).mpr (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2

lemma card_box_exists_large_common_prime_specialize_le {r X : ℕ} (c : Fin (r + 1) → ℤ)
    {a b : ℤ} (hc : c (Fin.last r) ≠ 0) (hX : 0 < X)
    (hcoeffSum : ∑ i, |c i| ≤ (X : ℤ)) (ha : |a| ≤ (X : ℤ)) :
    ((box X).filter (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
      (p : ℤ) ∣ (specialize c a).eval z.1 ∧ (p : ℤ) ∣ (specialize c b).eval z.2)).card ≤
      (2 * X + 1) * (r * r + r) := by
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let z := s.filter (fun x => (specialize c a).eval x = 0)
  let f (x : ℤ) := s.filter (fun y => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
    (p : ℤ) ∣ (specialize c a).eval x ∧ (p : ℤ) ∣ (specialize c b).eval y)
  let row (x : ℤ) := (f x).image (Prod.mk x)
  have hs : s.card = 2 * X + 1 := by
    dsimp [s]
    rw [Int.card_Icc]
    omega
  have hz : z.card ≤ r := by
    have hnonzero : specialize c a ≠ 0 := by
      intro h
      apply hc
      rw [← specialize_leadingCoeff c a hc, h, Polynomial.leadingCoeff_zero]
    exact (card_filter_eval_eq_zero_le (specialize c a) s hnonzero).trans_eq
      (specialize_natDegree c a hc)
  have hrow : ∀ x ∈ s \ z, (row x).card ≤ r * r := by
    intro x hx
    obtain ⟨hxs, hxz⟩ := Finset.mem_sdiff.mp hx
    have hxabs : |x| ≤ (X : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hxs)
    have hn : (specialize c a).eval x ≠ 0 :=
      fun he => hxz (Finset.mem_filter.mpr ⟨hxs, he⟩)
    exact Finset.card_image_le.trans
      (card_large_common_prime_specialize_row (b := b) c hc hX hcoeffSum ha hxabs hn)
  calc
    _ ≤ ((z.product s) ∪ (s \ z).biUnion row).card := Finset.card_le_card fun ⟨x, y⟩ hxy => by
      obtain ⟨hbox, hp⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hxs, hys⟩ := Finset.mem_product.mp hbox
      by_cases hxz : x ∈ z
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hxz, hys⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hxs, hxz⟩,
            Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hp⟩, rfl⟩⟩)
    _ ≤ (z.product s).card + ((s \ z).biUnion row).card := Finset.card_union_le _ _
    _ ≤ r * s.card + ∑ x ∈ s \ z, (row x).card := by
      have hprod : (z.product s).card = z.card * s.card := Finset.card_product _ _
      rw [hprod]
      exact Nat.add_le_add (Nat.mul_le_mul_right s.card hz) Finset.card_biUnion_le
    _ ≤ r * s.card + s.card * (r * r) := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ ∈ s \ z, r * r := Finset.sum_le_sum hrow
        _ = (s \ z).card * (r * r) := by simp
        _ ≤ s.card * (r * r) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    _ = _ := by rw [← hs]; ring

lemma frequency_exists_large_common_prime_specialize_le {r X : ℕ} (c : Fin (r + 1) → ℤ)
    {a b : ℤ} (hc : c (Fin.last r) ≠ 0) (hX : 0 < X)
    (hcoeffSum : ∑ i, |c i| ≤ (X : ℤ)) (ha : |a| ≤ (X : ℤ)) :
    frequency X (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
      (p : ℤ) ∣ (specialize c a).eval z.1 ∧ (p : ℤ) ∣ (specialize c b).eval z.2) ≤
      ((r : ℝ) ^ 2 + r) / (2 * (X : ℝ) + 1) := by
  unfold frequency
  have h := card_box_exists_large_common_prime_specialize_le (b := b) c hc hX hcoeffSum ha
  have hreal : ((↑((box X).filter (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
        (p : ℤ) ∣ (specialize c a).eval z.1 ∧ (p : ℤ) ∣ (specialize c b).eval z.2)).card : ℝ)) ≤
      (2 * (X : ℝ) + 1) * ((r : ℝ) ^ 2 + r) := by
    exact_mod_cast (by simpa only [pow_two] using h)
  have hpos : 0 < 2 * (X : ℝ) + 1 := by positivity
  calc
    _ ≤ ((2 * (X : ℝ) + 1) * ((r : ℝ) ^ 2 + r)) / (2 * (X : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_right hreal (sq_nonneg _)
    _ = _ := by field_simp


end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

lemma pow_dvd_right_of_pow_add_dvd_mul {p a b : ℤ} (hp : Prime p) (n k : ℕ)
    (ha : ¬ p ^ (k + 1) ∣ a) (h : p ^ (n + k) ∣ a * b) : p ^ n ∣ b := by
  induction k generalizing a with
  | zero =>
    exact hp.pow_dvd_of_dvd_mul_left n (by simpa using ha) (by simpa using h)
  | succ k ih =>
    by_cases hpa : p ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      have ha' : ¬ p ^ (k + 1) ∣ a' := by
        intro hd
        apply ha
        rw [pow_succ, mul_comm (p ^ (k + 1))]
        exact mul_dvd_mul_left p hd
      apply ih ha'
      apply (mul_dvd_mul_iff_left hp.ne_zero).mp
      simpa only [Nat.add_succ, pow_succ, mul_comm (p ^ (n + k)), mul_assoc] using h
    · exact hp.pow_dvd_of_dvd_mul_left n hpa
        (dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) h)

lemma card_le_natDegree_of_pow_dvd_eval_of_injOn {p : ℕ} (hp : p.Prime) (k v : ℕ)
    (f : ℤ[X]) (s : Finset ℤ)
    (hlead : ¬ (p : ℤ) ^ (v + 1) ∣ f.leadingCoeff)
    (hinj : Set.InjOn (fun a : ℤ => (a : ZMod (p ^ (k + 1)))) s)
    (hroot : ∀ a ∈ s, (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval a) :
    s.card ≤ f.natDegree := by
  generalize hd : f.natDegree = d at hroot ⊢
  induction d generalizing f s with
  | zero =>
    apply le_of_eq
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_)
    have hc := hroot a ha
    have he : f.eval a = f.leadingCoeff := by
      rw [leadingCoeff, hd]
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hd, eval_C]
    exact hlead (by simpa only [mul_zero, add_zero, he] using hc)
  | succ d ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      let g : ℤ[X] := f /ₘ (X - C a)
      have hg : g.natDegree = d := by
        change (f /ₘ (X - C a)).natDegree = d
        rw [natDegree_divByMonic f (monic_X_sub_C a), natDegree_X_sub_C, hd]
        exact Nat.add_sub_cancel d 1
      have hfg : g.leadingCoeff = f.leadingCoeff := by
        apply leadingCoeff_divByMonic_X_sub_C
        intro he
        have h0 : f.natDegree = 0 := natDegree_eq_of_degree_eq_some he
        omega
      have hsroot : ∀ b ∈ s.erase a, (p : ℤ) ^ (v + 1 + k * d) ∣ g.eval b := by
        intro b hb
        have hbs : b ∈ s := Finset.mem_of_mem_erase hb
        have hdiff : ¬ (p : ℤ) ^ (k + 1) ∣ b - a := by
          intro hdiv
          apply Finset.ne_of_mem_erase hb
          symm
          apply hinj ha hbs
          apply (ZMod.intCast_eq_intCast_iff_dvd_sub a b (p ^ (k + 1))).mpr
          exact_mod_cast hdiv
        have heval : (b - a) * g.eval b = f.eval b - f.eval a := by
          have he := congrArg (Polynomial.eval b) (modByMonic_add_div f (X - C a))
          rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_C] at he
          change f.eval a + (b - a) * g.eval b = f.eval b at he
          omega
        apply pow_dvd_right_of_pow_add_dvd_mul (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
          (v + 1 + k * d) k hdiff
        rw [heval, Nat.add_assoc, ← Nat.mul_succ]
        exact dvd_sub (hroot b hbs) (hroot a ha)
      have he := ih g (s.erase a) (hfg ▸ hlead)
        (hinj.mono (fun _ hx => Finset.mem_of_mem_erase hx)) hg hsroot
      rw [Finset.card_erase_of_mem ha] at he
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]


end OMA.S_mo_362145

end

section

open Polynomial
open scoped Classical

namespace OMA.S_mo_362145

lemma card_Icc_filter_cast_mem_le {q : ℕ} (hq : 0 < q) {lo hi : ℤ} (hlo : lo ≤ hi)
    (R : Finset (ZMod q)) :
    ((Finset.Icc lo hi).filter (fun a : ℤ => (a : ZMod q) ∈ R)).card ≤
      (((hi - lo) / (q : ℤ)).toNat + 1) * R.card := by
  let s := (Finset.Icc lo hi).filter (fun a : ℤ => (a : ZMod q) ∈ R)
  let u := Finset.Icc 0 ((hi - lo) / (q : ℤ))
  let f (a : ℤ) : ℤ × ZMod q := ((a - lo) / (q : ℤ), a)
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hmap : Set.MapsTo f (s : Set ℤ) (u.product R : Set (ℤ × ZMod q)) := by
    intro a ha
    obtain ⟨haI, har⟩ := Finset.mem_filter.mp ha
    obtain ⟨haLo, haHi⟩ := Finset.mem_Icc.mp haI
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (sub_nonneg.mpr haLo) hq'.le,
      Int.ediv_le_ediv (by omega) (by omega)⟩, har⟩
  have hinj : Set.InjOn f (s : Set ℤ) := by
    intro a _ b _ hab
    have hm : (a - lo) % (q : ℤ) = (b - lo) % (q : ℤ) :=
      ((ZMod.intCast_eq_intCast_iff a b q).mp (congrArg Prod.snd hab)).sub_right lo
    have hediv := congrArg Prod.fst hab
    change (a - lo) / (q : ℤ) = (b - lo) / (q : ℤ) at hediv
    have he := Int.emod_add_ediv_mul (a - lo) (q : ℤ)
    rw [hm, hediv, Int.emod_add_ediv_mul] at he
    omega
  have hu : u.card = (((hi - lo) / (q : ℤ)).toNat + 1) := by
    have hn := Int.ediv_nonneg (sub_nonneg.mpr hlo) hq'.le
    dsimp [u]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (u.product R).card := Finset.card_le_card_of_injOn f hmap hinj
    _ = _ := by
      have hprod : (u.product R).card = u.card * R.card := Finset.card_product _ _
      rw [hprod, hu]

lemma card_Icc_filter_prime_pow_dvd_eval_le {p : ℕ} (hp : p.Prime) (k v : ℕ)
    (f : ℤ[X]) {lo hi : ℤ} (hlo : lo ≤ hi)
    (hlead : ¬ (p : ℤ) ^ (v + 1) ∣ f.leadingCoeff) :
    ((Finset.Icc lo hi).filter (fun a => (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval a)).card ≤
      (((hi - lo) / ((p ^ (k + 1) : ℕ) : ℤ)).toNat + 1) * f.natDegree := by
  let q := p ^ (k + 1)
  let cast (a : ℤ) : ZMod q := a
  let s := (Finset.Icc lo hi).filter (fun a => (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval a)
  let R := s.image cast
  obtain ⟨u, hus, huinj, huimg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (s : Set ℤ) R
      (fun z hz => by
        obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hz
        exact ⟨a, ha, haz⟩)
  have hR : R.card ≤ f.natDegree := by
    rw [← huimg, Finset.card_image_of_injOn huinj]
    exact card_le_natDegree_of_pow_dvd_eval_of_injOn hp k v f u hlead huinj
      (fun a ha => (Finset.mem_filter.mp (hus ha)).2)
  calc
    s.card ≤ ((Finset.Icc lo hi).filter (fun a => cast a ∈ R)).card := by
      apply Finset.card_le_card
      intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, Finset.mem_image_of_mem cast ha⟩
    _ ≤ (((hi - lo) / (q : ℤ)).toNat + 1) * R.card :=
      card_Icc_filter_cast_mem_le (pow_pos hp.pos _) hlo R
    _ ≤ _ := Nat.mul_le_mul_left _ hR


end OMA.S_mo_362145

end

section

open Polynomial
open scoped Classical

namespace OMA.S_mo_362145

lemma card_box_prime_dvd_eval_le {p X : ℕ} (hp : p.Prime) (hpX : p ≤ 2 * X + 1)
    (f : ℤ[X]) (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    (((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun x => (p : ℤ) ∣ f.eval x)).card : ℝ) ≤
      (2 * (2 * (X : ℝ) + 1) / (p : ℝ)) * f.natDegree := by
  have h := card_Icc_filter_prime_pow_dvd_eval_le hp 0 0 f
    (lo := -(X : ℤ)) (hi := X) (by omega) (by simpa using hlead)
  simp only [zero_add, zero_mul, add_zero, pow_one] at h
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hqnonneg : 0 ≤ ((X : ℤ) - -(X : ℤ)) / (p : ℤ) :=
    Int.ediv_nonneg (by omega) hpz.le
  have hqmul := Int.ediv_mul_le ((X : ℤ) - -(X : ℤ)) hpz.ne'
  rw [← Int.toNat_of_nonneg hqnonneg] at hqmul
  have hqreal :
      ((((X : ℤ) - -(X : ℤ)) / (p : ℤ)).toNat : ℝ) * (p : ℝ) ≤ 2 * (X : ℝ) := by
    have hqmul' : (((((X : ℤ) - -(X : ℤ)) / (p : ℤ)).toNat : ℤ) * (p : ℤ)) ≤
        2 * (X : ℤ) := by omega
    exact_mod_cast hqmul'
  have hbound :
      ((((X : ℤ) - -(X : ℤ)) / (p : ℤ)).toNat : ℝ) + 1 ≤
        2 * (2 * (X : ℝ) + 1) / (p : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hp.pos)).mpr
    have hpX' : (p : ℝ) ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast hpX
    rw [add_mul, one_mul]
    linarith
  calc
    _ ≤ ((((X : ℤ) - -(X : ℤ)) / (p : ℤ)).toNat + 1 : ℝ) * f.natDegree := by
      exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by positivity)

lemma frequency_common_prime_divisor_le {p X : ℕ} (hp : p.Prime) (hpX : p ≤ 2 * X + 1)
    (f g : ℤ[X]) (hf : ¬ (p : ℤ) ∣ f.leadingCoeff) (hg : ¬ (p : ℤ) ∣ g.leadingCoeff) :
    frequency X (fun z => (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
      (4 * (f.natDegree : ℝ) * g.natDegree) / (p : ℝ) ^ 2 := by
  classical
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let h (f : ℤ[X]) := (s.filter (fun x => (p : ℤ) ∣ f.eval x)).card
  have hcard : ((box X).filter
      (fun z => (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2)).card = h f * h g := by
    change ((s ×ˢ s).filter (fun z => (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2)).card = _
    rw [Finset.filter_product (s := s) (t := s)
      (fun x : ℤ => (p : ℤ) ∣ f.eval x) (fun y : ℤ => (p : ℤ) ∣ g.eval y), Finset.card_product]
  have hfn : (h f : ℝ) ≤ (2 * (2 * (X : ℝ) + 1) / (p : ℝ)) * f.natDegree :=
    card_box_prime_dvd_eval_le hp hpX f hf
  have hgn : (h g : ℝ) ≤ (2 * (2 * (X : ℝ) + 1) / (p : ℝ)) * g.natDegree :=
    card_box_prime_dvd_eval_le hp hpX g hg
  let P (z : ℤ × ℤ) := (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  have hcardClassical : (@Finset.filter (ℤ × ℤ) P (Classical.decPred P) (box X)).card = h f * h g :=
    (congrArg Finset.card (Finset.filter_congr_decidable (box X) P (Classical.decPred P))).trans hcard
  change ((@Finset.filter (ℤ × ℤ) P (Classical.decPred P) (box X)).card : ℝ) /
    (2 * (X : ℝ) + 1) ^ 2 ≤ _
  rw [hcardClassical, Nat.cast_mul]
  calc
    _ ≤ ((2 * (2 * (X : ℝ) + 1) / (p : ℝ) * f.natDegree) *
        (2 * (2 * (X : ℝ) + 1) / (p : ℝ) * g.natDegree)) / (2 * (X : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hfn hgn (by positivity) (by positivity)
    _ = _ := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hX' : 2 * (X : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring


end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

noncomputable def boxEvent (X : ℕ) (P : ℤ × ℤ → Prop) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ) P (Classical.decPred P) (box X)

lemma frequency_eq_boxEvent (X : ℕ) (P : ℤ × ℤ → Prop) :
    frequency X P = ((boxEvent X P).card : ℝ) / (2 * (X : ℝ) + 1) ^ 2 := rfl

lemma mem_boxEvent {X : ℕ} {P : ℤ × ℤ → Prop} {z : ℤ × ℤ} :
    z ∈ boxEvent X P ↔ z ∈ box X ∧ P z :=
  @Finset.mem_filter _ P (Classical.decPred P) _ _

lemma frequency_nonneg (X : ℕ) (P : ℤ × ℤ → Prop) : 0 ≤ frequency X P := by
  rw [frequency_eq_boxEvent]
  positivity

lemma frequency_mono {X : ℕ} {P Q : ℤ × ℤ → Prop}
    (h : ∀ z ∈ box X, P z → Q z) : frequency X P ≤ frequency X Q := by
  have hcard : (boxEvent X P).card ≤ (boxEvent X Q).card :=
    Finset.card_le_card fun z hz => by
      obtain ⟨hzB, hzP⟩ := mem_boxEvent.mp hz
      exact mem_boxEvent.mpr ⟨hzB, h z hzB hzP⟩
  rw [frequency_eq_boxEvent, frequency_eq_boxEvent]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

lemma frequency_exists_finset_le_sum {ι : Type*} (X : ℕ) (s : Finset ι)
    (P : ι → ℤ × ℤ → Prop) :
    frequency X (fun z => ∃ i ∈ s, P i z) ≤ ∑ i ∈ s, frequency X (P i) := by
  classical
  let t i := boxEvent X (P i)
  have hcard : (boxEvent X (fun z => ∃ i ∈ s, P i z)).card ≤ ∑ i ∈ s, (t i).card := by
    refine (Finset.card_le_card (t := s.biUnion t) ?_).trans Finset.card_biUnion_le
    intro z hz
    obtain ⟨hzB, i, hi, hzP⟩ := mem_boxEvent.mp hz
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_boxEvent.mpr ⟨hzB, hzP⟩⟩
  simp only [frequency_eq_boxEvent, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

lemma frequency_or_le_add (X : ℕ) (P Q : ℤ × ℤ → Prop) :
    frequency X (fun z => P z ∨ Q z) ≤ frequency X P + frequency X Q := by
  classical
  have hset : boxEvent X (fun z => P z ∨ Q z) = boxEvent X P ∪ boxEvent X Q := by
    ext z
    simp only [mem_boxEvent, Finset.mem_union]
    tauto
  have hcard : (boxEvent X (fun z => P z ∨ Q z)).card ≤
      (boxEvent X P).card + (boxEvent X Q).card := by
    rw [hset]
    exact Finset.card_union_le _ _
  simp only [frequency_eq_boxEvent, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

lemma card_int_box_side (X : ℕ) : (Finset.Icc (-(X : ℤ)) (X : ℤ)).card = 2 * X + 1 := by
  rw [Int.card_Icc]
  omega

lemma frequency_first_coordinate (X : ℕ) (P : ℤ → Prop) :
    frequency X (fun z => P z.1) =
      ((@Finset.filter ℤ P (Classical.decPred P) (Finset.Icc (-(X : ℤ)) (X : ℤ))).card : ℝ) /
        (2 * (X : ℝ) + 1) := by
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let t := @Finset.filter ℤ P (Classical.decPred P) s
  have he : boxEvent X (fun z => P z.1) = t.product s := by
    ext z
    rw [mem_boxEvent]
    change (z ∈ s ×ˢ s ∧ P z.1) ↔ z ∈ t ×ˢ s
    have ht : z.1 ∈ t ↔ z.1 ∈ s ∧ P z.1 :=
      @Finset.mem_filter _ P (Classical.decPred P) _ _
    simp only [Finset.mem_product, ht]
    tauto
  have hprod : (t.product s).card = t.card * (2 * X + 1) := by
    exact (Finset.card_product t s).trans (congrArg (t.card * ·) (card_int_box_side X))
  rw [frequency_eq_boxEvent, he, hprod]
  change _ = (t.card : ℝ) / _
  push_cast
  have hX : 2 * (X : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

lemma sum_Ico_succ_reciprocal_sq_le {K N : ℕ} (hK : 0 < K) (hKN : K ≤ N) :
    ∑ n ∈ Finset.Ico K N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (K : ℝ) := by
  let h (n : ℕ) := 1 / (n : ℝ)
  calc
    _ ≤ ∑ n ∈ Finset.Ico K N, (h n - h (n + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : 0 < n := hK.trans_le (Finset.mem_Ico.mp hn).1
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hnN
      have hnR' : 0 < (n : ℝ) + 1 := by positivity
      calc
        _ ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (mul_pos hnR hnR')
          nlinarith only [hnR']
        _ = h n - h (n + 1) := by
          dsimp [h]
          push_cast
          field_simp
          ring
    _ = h K - h N := by
      calc
        _ = -(∑ n ∈ Finset.Ico K N, (h (n + 1) - h n)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro n _
          ring
        _ = _ := by
          rw [Finset.sum_Ico_eq_sub _ hKN, Finset.sum_range_sub, Finset.sum_range_sub]
          ring
    _ ≤ _ := sub_le_self _ (by dsimp [h]; positivity)

lemma not_prime_dvd_of_natAbs_lt {f : ℤ[X]} {p : ℕ} (hf : f ≠ 0)
    (h : f.leadingCoeff.natAbs < p) : ¬ (p : ℤ) ∣ f.leadingCoeff := by
  intro hd
  have hd' := Int.natAbs_le_of_dvd_ne_zero hd (Polynomial.leadingCoeff_ne_zero.mpr hf)
  simp only [Int.natAbs_natCast] at hd'
  exact (not_le_of_gt h) hd'

lemma frequency_exists_medium_common_prime_le {K X : ℕ} (hK : 0 < K) (hKX : K ≤ 2 * X)
    (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfK : f.leadingCoeff.natAbs ≤ K) (hgK : g.leadingCoeff.natAbs ≤ K) :
    frequency X (fun z => ∃ p : ℕ, p.Prime ∧ K < p ∧ p < 2 * X + 1 ∧
      (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
      (4 * (f.natDegree : ℝ) * g.natDegree) / K := by
  let s := (Finset.Ico K (2 * X)).filter (fun n => (n + 1).Prime)
  let P (n : ℕ) (z : ℤ × ℤ) := ((n + 1 : ℕ) : ℤ) ∣ f.eval z.1 ∧
    ((n + 1 : ℕ) : ℤ) ∣ g.eval z.2
  let M : ℝ := 4 * (f.natDegree : ℝ) * g.natDegree
  calc
    _ ≤ frequency X (fun z => ∃ n ∈ s, P n z) := by
      apply frequency_mono
      intro z _ ⟨p, hp, hKp, hpX, hpf, hpg⟩
      have hpEq : p - 1 + 1 = p := by omega
      refine ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · rwa [hpEq]
      · simpa only [P, hpEq] using And.intro hpf hpg
    _ ≤ ∑ n ∈ s, frequency X (P n) := frequency_exists_finset_le_sum X s P
    _ ≤ ∑ n ∈ s, M * (1 / ((n : ℝ) + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnIco, hnp⟩ := Finset.mem_filter.mp hn
      have hn' := Finset.mem_Ico.mp hnIco
      have hfn := not_prime_dvd_of_natAbs_lt hf (p := n + 1) (by omega)
      have hgn := not_prime_dvd_of_natAbs_lt hg (p := n + 1) (by omega)
      have hh := frequency_common_prime_divisor_le (X := X) hnp (by omega) f g hfn hgn
      simpa only [P, M, Nat.cast_add, Nat.cast_one, mul_one_div] using hh
    _ ≤ ∑ n ∈ Finset.Ico K (2 * X), M * (1 / ((n : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro n _ _
        dsimp [M]
        positivity)
    _ = M * ∑ n ∈ Finset.Ico K (2 * X), 1 / ((n : ℝ) + 1) ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ M / (K : ℝ) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_Ico_succ_reciprocal_sq_le hK hKX) (by dsimp [M]; positivity)


end OMA.S_mo_362145

end

section

open Polynomial
open scoped Classical

namespace OMA.S_mo_362145

lemma abs_eval_le_coeff_sum_mul_pow (f : ℤ[X]) {X x : ℤ} (hX : 1 ≤ X) (hx : |x| ≤ X) :
    |f.eval x| ≤ (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * X ^ f.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_pow]
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg x) hx i).trans (pow_le_pow_right₀ hX hi')) (abs_nonneg _)

lemma card_boxEvent_le_of_row_bound {X E R : ℕ} {P : ℤ × ℤ → Prop} (bad : Finset ℤ)
    (hbad : bad.card ≤ E)
    (hrow : ∀ x ∈ Finset.Icc (-(X : ℤ)) (X : ℤ), x ∉ bad →
      ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun y => P (x, y))).card ≤ R) :
    (boxEvent X P).card ≤ (2 * X + 1) * (R + E) := by
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let row (x : ℤ) := (s.filter (fun y => P (x, y))).image (Prod.mk x)
  have hr : ∀ x ∈ s \ bad, (row x).card ≤ R := by
    intro x hx
    obtain ⟨hxs, hxb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.card_image_le.trans (hrow x hxs hxb)
  calc
    _ ≤ ((bad.product s) ∪ (s \ bad).biUnion row).card := Finset.card_le_card fun ⟨x, y⟩ hxy => by
      obtain ⟨hbox, hP⟩ := mem_boxEvent.mp hxy
      obtain ⟨hxs, hys⟩ := Finset.mem_product.mp hbox
      by_cases hxb : x ∈ bad
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hxb, hys⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hxs, hxb⟩,
            Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hP⟩, rfl⟩⟩)
    _ ≤ (bad.product s).card + ((s \ bad).biUnion row).card := Finset.card_union_le _ _
    _ ≤ E * s.card + ∑ x ∈ s \ bad, (row x).card := by
      have hprod : (bad.product s).card = bad.card * s.card := Finset.card_product _ _
      rw [hprod]
      exact Nat.add_le_add (Nat.mul_le_mul_right s.card hbad) Finset.card_biUnion_le
    _ ≤ E * s.card + s.card * R := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ ∈ s \ bad, R := Finset.sum_le_sum hr
        _ = (s \ bad).card * R := by simp
        _ ≤ s.card * R := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    _ = _ := by rw [← card_int_box_side X]; ring

lemma frequency_exists_large_common_prime_fixed_le {X : ℕ} (hX : 0 < X)
    (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hcoeff : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ (X : ℤ))
    (hgX : g.leadingCoeff.natAbs < 2 * X + 1) :
    frequency X (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
      (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
      ((f.natDegree : ℝ) * g.natDegree + f.natDegree) / (2 * (X : ℝ) + 1) := by
  let bad := (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun x => f.eval x = 0)
  let P (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
    (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  have hbad : bad.card ≤ f.natDegree := card_filter_eval_eq_zero_le f _ hf
  have hrow : ∀ x ∈ Finset.Icc (-(X : ℤ)) (X : ℤ), x ∉ bad →
      ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun y => P (x, y))).card ≤
        f.natDegree * g.natDegree := by
    intro x hxs hxb
    have hn : f.eval x ≠ 0 := fun he => hxb (Finset.mem_filter.mpr ⟨hxs, he⟩)
    have hx := abs_le.mpr (Finset.mem_Icc.mp hxs)
    have hval : |f.eval x| ≤ (X : ℤ) ^ (f.natDegree + 1) := calc
      _ ≤ (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (X : ℤ) ^ f.natDegree :=
        abs_eval_le_coeff_sum_mul_pow f (by omega) hx
      _ ≤ (X : ℤ) * (X : ℤ) ^ f.natDegree :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Int.natCast_nonneg X) _)
      _ = _ := by rw [pow_succ, mul_comm]
    have hval' : (f.eval x).natAbs ≤ X ^ (f.natDegree + 1) := by
      rw [← Int.natCast_natAbs] at hval
      exact_mod_cast hval
    have hsize := hval'.trans_lt
      (show X ^ (f.natDegree + 1) < (2 * X + 1) ^ (f.natDegree + 1) from
        pow_lt_pow_left₀ (by omega) (Nat.zero_le _) (by omega))
    exact card_Icc_filter_exists_large_prime_dvd_eval_le g (f.eval x) hn (by omega) hsize
      (by push_cast; omega) (Polynomial.leadingCoeff_ne_zero.mpr hg) hgX
  have hcard := card_boxEvent_le_of_row_bound bad hbad hrow
  change frequency X P ≤ _
  rw [frequency_eq_boxEvent]
  have hreal :
      ((boxEvent X P).card : ℝ) ≤
        (2 * (X : ℝ) + 1) * ((f.natDegree : ℝ) * g.natDegree + f.natDegree) := by
    exact_mod_cast hcard
  calc
    _ ≤ (2 * (X : ℝ) + 1) * ((f.natDegree : ℝ) * g.natDegree + f.natDegree) /
        (2 * (X : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_right hreal (sq_nonneg _)
    _ = _ := by
      have hpos : (2 * (X : ℝ) + 1) ≠ 0 := by positivity
      field_simp


end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

lemma not_pow_dvd_leadingCoeff_of_natAbs_le {p v : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : f ≠ 0) (hv : f.leadingCoeff.natAbs ≤ v) :
    ¬ (p : ℤ) ^ (v + 1) ∣ f.leadingCoeff := by
  intro hd
  have h := Int.natAbs_le_of_dvd_ne_zero hd (Polynomial.leadingCoeff_ne_zero.mpr hf)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h
  have hpow : v + 1 < p ^ (v + 1) := Nat.lt_pow_self hp.one_lt
  omega

lemma frequency_large_prime_power_first_le {p X k v : ℕ} (hp : p.Prime)
    (f : ℤ[X]) (hlead : ¬ (p : ℤ) ^ (v + 1) ∣ f.leadingCoeff) :
    frequency X (fun z => (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval z.1) ≤
      (f.natDegree : ℝ) / (p : ℝ) ^ (k + 1) + (f.natDegree : ℝ) / (2 * (X : ℝ) + 1) := by
  let q := p ^ (k + 1)
  let P (x : ℤ) := (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval x
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let t := @Finset.filter ℤ P (Classical.decPred P) s
  let B := (((X : ℤ) - -(X : ℤ)) / (q : ℤ)).toNat
  have hq : 0 < q := pow_pos hp.pos _
  have hqx : 0 < (q : ℤ) := by exact_mod_cast hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB :
      (B : ℝ) * (q : ℝ) ≤ 2 * (X : ℝ) := by
    have hraw := Int.ediv_mul_le ((X : ℤ) - -(X : ℤ)) hqx.ne'
    have hn := Int.ediv_nonneg (show 0 ≤ (X : ℤ) - -(X : ℤ) by omega) hqx.le
    have hb : (B : ℤ) = ((X : ℤ) - -(X : ℤ)) / (q : ℤ) := Int.toNat_of_nonneg hn
    have hraw' : (B : ℤ) * (q : ℤ) ≤ 2 * (X : ℤ) := by
      rw [hb]
      omega
    exact_mod_cast hraw'
  have ht : t.card ≤ (B + 1) * f.natDegree := by
    have he := Finset.filter_congr_decidable s P (Classical.decPred P)
    change (@Finset.filter ℤ P (Classical.decPred P) s).card ≤ _
    rw [he]
    exact card_Icc_filter_prime_pow_dvd_eval_le hp k v f (by omega) hlead
  have htR : (t.card : ℝ) ≤ ((B : ℝ) + 1) * f.natDegree := by exact_mod_cast ht
  have hpos : 0 < 2 * (X : ℝ) + 1 := by positivity
  have hB' : (B : ℝ) ≤ (2 * (X : ℝ) + 1) / (q : ℝ) :=
    (le_div_iff₀ hqr).mpr (hB.trans (by linarith))
  change frequency X (fun z => P z.1) ≤ _
  rw [frequency_first_coordinate]
  change (t.card : ℝ) / (2 * (X : ℝ) + 1) ≤ _
  calc
    _ ≤ (((B : ℝ) + 1) * f.natDegree) / (2 * (X : ℝ) + 1) :=
      div_le_div_of_nonneg_right htR hpos.le
    _ ≤ (((2 * (X : ℝ) + 1) / (q : ℝ) + 1) * f.natDegree) / (2 * (X : ℝ) + 1) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hB' le_rfl) (by positivity)) hpos.le
    _ = _ := by
      have he : (q : ℝ) = (p : ℝ) ^ (k + 1) := by simp [q]
      rw [← he]
      field_simp

lemma frequency_exists_small_high_power_le {K X k v : ℕ} (f : ℤ[X])
    (hf : f ≠ 0) (hv : f.leadingCoeff.natAbs ≤ v) :
    frequency X (fun z => ∃ p : ℕ, p.Prime ∧ p ≤ K ∧
      (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval z.1) ≤
      (K + 1 : ℕ) * ((f.natDegree : ℝ) / (2 : ℝ) ^ (k + 1) +
        (f.natDegree : ℝ) / (2 * (X : ℝ) + 1)) := by
  let s := (Finset.range (K + 1)).filter Nat.Prime
  let P (p : ℕ) (z : ℤ × ℤ) := (p : ℤ) ^ (v + 1 + k * f.natDegree) ∣ f.eval z.1
  let M : ℝ := (f.natDegree : ℝ) / (2 : ℝ) ^ (k + 1) +
      (f.natDegree : ℝ) / (2 * (X : ℝ) + 1)
  calc
    _ ≤ frequency X (fun z => ∃ p ∈ s, P p z) := by
      apply frequency_mono
      intro z _ ⟨p, hp, hpK, hz⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpK), hp⟩, hz⟩
    _ ≤ ∑ p ∈ s, frequency X (P p) := frequency_exists_finset_le_sum X s P
    _ ≤ ∑ _ ∈ s, M := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine (frequency_large_prime_power_first_le hp' f
        (not_pow_dvd_leadingCoeff_of_natAbs_le hp' hf hv)).trans ?_
      apply add_le_add _ le_rfl
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp'.two_le) _
    _ = (s.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ ((K + 1 : ℕ) : ℝ) * M := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [M]; positivity)
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (K + 1)))


end OMA.S_mo_362145

end

section

open Polynomial

namespace OMA.S_mo_362145

lemma dvd_valueGcd_iff (f g : ℤ[X]) (z : ℤ × ℤ) (d : ℕ) :
    d ∣ valueGcd f g z ↔ (d : ℤ) ∣ f.eval z.1 ∧ (d : ℤ) ∣ g.eval z.2 := by
  change d ∣ Int.gcd (f.eval z.1) (g.eval z.2) ↔ _
  exact Int.dvd_gcd_iff

lemma gcd_le_factorial_pow_of_no_large_or_high_prime (f g : ℤ[X]) (z : ℤ × ℤ)
    {K e : ℕ} (hn : valueGcd f g z ≠ 0)
    (hlarge : ¬ ∃ p : ℕ, p.Prime ∧ K < p ∧ (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2)
    (hpower : ¬ ∃ p : ℕ, p.Prime ∧ p ≤ K ∧ (p : ℤ) ^ e ∣ f.eval z.1) :
    valueGcd f g z ≤ K.factorial ^ e := by
  have hfact : 0 < K.factorial ^ e := pow_pos (Nat.factorial_pos _) _
  apply Nat.le_of_dvd hfact
  apply (Nat.factorization_le_iff_dvd hn hfact.ne').mp
  intro p
  by_cases hp : p ∈ (valueGcd f g z).primeFactors
  · obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpK : p ≤ K := by
      by_contra! hK
      exact hlarge ⟨p, hpp, hK, (dvd_valueGcd_iff f g z p).mp hpd⟩
    have hpe : (valueGcd f g z).factorization p ≤ e := by
      by_contra! hlt
      have hdiv : p ^ e ∣ valueGcd f g z :=
        (hpp.pow_dvd_iff_le_factorization hn).mpr hlt.le
      have hleft := ((dvd_valueGcd_iff f g z (p ^ e)).mp hdiv).1
      push_cast at hleft
      exact hpower ⟨p, hpp, hpK, hleft⟩
    have hKdiv : p ^ e ∣ K.factorial ^ e :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial hpp.pos hpK) e
    exact hpe.trans ((hpp.pow_dvd_iff_le_factorization hfact.ne').mp hKdiv)
  · have hzero : (valueGcd f g z).factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
    simp [hzero]

lemma large_gcd_subset (f g : ℤ[X]) (z : ℤ × ℤ) {K e X : ℕ}
    (hX : K.factorial ^ e ≤ X ^ 2) (ht : X ^ 2 < valueGcd f g z) :
    (∃ p : ℕ, p.Prime ∧ K < p ∧ (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ∨
    (∃ p : ℕ, p.Prime ∧ p ≤ K ∧ (p : ℤ) ^ e ∣ f.eval z.1) := by
  by_contra h
  have hn : valueGcd f g z ≠ 0 := (Nat.zero_le _ |>.trans_lt ht).ne'
  exact (not_lt_of_ge ((gcd_le_factorial_pow_of_no_large_or_high_prime f g z hn (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))).trans hX)) ht


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

lemma frequency_common_prime_gt_le {K X : ℕ} (hK : 0 < K) (hKX : K ≤ 2 * X)
    (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfK : f.leadingCoeff.natAbs ≤ K) (hgK : g.leadingCoeff.natAbs ≤ K) :
    frequency X (fun z => ∃ p : ℕ, p.Prime ∧ K < p ∧
      (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
      (4 * (f.natDegree : ℝ) * g.natDegree) / K +
        frequency X (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
          (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) := by
  let P (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ K < p ∧ p < 2 * X + 1 ∧
    (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  let Q (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
    (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  calc
    _ ≤ frequency X (fun z => P z ∨ Q z) := by
      apply frequency_mono
      intro z _ ⟨p, hp, hpK, hfp, hgp⟩
      by_cases hpX : p < 2 * X + 1
      · exact Or.inl ⟨p, hp, hpK, hpX, hfp, hgp⟩
      · exact Or.inr ⟨p, hp, Nat.le_of_not_gt hpX, hfp, hgp⟩
    _ ≤ frequency X P + frequency X Q := frequency_or_le_add X P Q
    _ ≤ _ := add_le_add (frequency_exists_medium_common_prime_le hK hKX f g hf hg hfK hgK) le_rfl

lemma frequency_large_gcd_le {r K X k v : ℕ} (hK : 0 < K) (hKX : K ≤ 2 * X)
    (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hdf : f.natDegree = r) (hdg : g.natDegree = r)
    (hfK : f.leadingCoeff.natAbs ≤ K) (hgK : g.leadingCoeff.natAbs ≤ K)
    (hfv : f.leadingCoeff.natAbs ≤ v) (hsize : K.factorial ^ (v + 1 + k * r) ≤ X ^ 2)
    (hlarge : frequency X (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
      (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
        ((r : ℝ) ^ 2 + r) / (2 * (X : ℝ) + 1)) :
    frequency X (fun z => X ^ 2 < valueGcd f g z) ≤
      4 * (r : ℝ) * r / K + ((K + 1 : ℕ) : ℝ) * ((r : ℝ) / (2 : ℝ) ^ (k + 1)) +
        ((r : ℝ) ^ 2 + r + ((K + 1 : ℕ) : ℝ) * r) / (2 * (X : ℝ) + 1) := by
  let P (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ K < p ∧
    (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  let Q (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ p ≤ K ∧
    (p : ℤ) ^ (v + 1 + k * r) ∣ f.eval z.1
  have hP : frequency X P ≤ 4 * (r : ℝ) * r / K + ((r : ℝ) ^ 2 + r) / (2 * (X : ℝ) + 1) := by
    have he := frequency_common_prime_gt_le hK hKX f g hf hg hfK hgK
    rw [hdf, hdg] at he
    exact he.trans (add_le_add le_rfl hlarge)
  have hQ : frequency X Q ≤ ((K + 1 : ℕ) : ℝ) *
      ((r : ℝ) / (2 : ℝ) ^ (k + 1) + (r : ℝ) / (2 * (X : ℝ) + 1)) := by
    simpa only [hdf] using frequency_exists_small_high_power_le (K := K) (X := X) (k := k) f hf hfv
  calc
    _ ≤ frequency X (fun z => P z ∨ Q z) := frequency_mono
      (fun z _ hz => large_gcd_subset f g z hsize hz)
    _ ≤ frequency X P + frequency X Q := frequency_or_le_add X P Q
    _ ≤ _ := (add_le_add hP hQ).trans (le_of_eq (by ring))

lemma eventually_const_div_box_width_lt {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C / (2 * (X : ℝ) + 1) < ε := by
  let F (X : ℕ) := 2 * X + 1
  have hF : Tendsto F atTop atTop := tendsto_atTop_mono (fun X => show X ≤ F X by dsimp [F]; omega)
    tendsto_id
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp hF
  simpa only [Function.comp_apply, F, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    using h.eventually (gt_mem_nhds hε)

lemma eventually_high_power_term_lt (K r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((K + 1 : ℕ) : ℝ) * ((r : ℝ) / (2 : ℝ) ^ (k + 1)) < ε := by
  let F (k : ℕ) := (2 : ℕ) ^ (k + 1)
  have hF : Tendsto F atTop atTop := tendsto_atTop_mono
    (fun k => (k.lt_succ_self.trans ((Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1)))).le) tendsto_id
  have h := (tendsto_const_div_atTop_nhds_zero_nat (((K + 1 : ℕ) : ℝ) * r)).comp hF
  simpa only [Function.comp_apply, F, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc]
    using h.eventually (gt_mem_nhds hε)

lemma eventually_frequency_large_gcd_lt_of_large_prime
    (r c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f g : ℤ[X],
      f ≠ 0 → g ≠ 0 → f.natDegree = r → g.natDegree = r →
        f.leadingCoeff.natAbs ≤ c → g.leadingCoeff.natAbs ≤ c →
        frequency X (fun z => ∃ p : ℕ, p.Prime ∧ 2 * X + 1 ≤ p ∧
          (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) ≤
            ((r : ℝ) ^ 2 + r) / (2 * (X : ℝ) + 1) →
        frequency X (fun z => X ^ 2 < valueGcd f g z) < ε := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨K, hKc, hKm⟩ := ((eventually_ge_atTop (max 1 c)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (4 * (r : ℝ) * r)).eventually
      (gt_mem_nhds hε'))).exists
  obtain ⟨k, hk⟩ := (eventually_high_power_term_lt K r hε').exists
  let A := K.factorial ^ (c + 1 + k * r)
  filter_upwards [eventually_ge_atTop (max K (max A 1)),
    eventually_const_div_box_width_lt
      (C := (r : ℝ) ^ 2 + r + ((K + 1 : ℕ) : ℝ) * r) hε'] with X hX hB
  intro f g hf hg hdf hdg hfc hgc hl
  have hK : 0 < K := (by decide : 0 < 1).trans_le ((le_max_left 1 c).trans hKc)
  have hcK := (le_max_right 1 c).trans hKc
  have hKX : K ≤ 2 * X := by omega
  have hAX : A ≤ X := (le_max_left A 1).trans ((le_max_right K (max A 1)).trans hX)
  have hXpos : 1 ≤ X := (le_max_right A 1).trans ((le_max_right K (max A 1)).trans hX)
  have hsize : A ≤ X ^ 2 := hAX.trans (by simpa using pow_le_pow_right₀ hXpos (by decide : 1 ≤ 2))
  have hh := frequency_large_gcd_le hK hKX f g hf hg hdf hdg
    (hfc.trans hcK) (hgc.trans hcK) hfc hsize hl
  linarith


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

theorem fixed_gcd_tail_verified (f g : ℤ[X]) (r : ℕ) (hr : 3 ≤ r)
    (hdf : f.natDegree = r) (hdg : g.natDegree = r) :
    Tendsto (fun X : ℕ => frequency X (fun z => X ^ 2 < valueGcd f g z)) atTop (𝓝 0) := by
  have hf : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdf
    omega
  have hg : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdg
    omega
  let C := ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs
  let c := max f.leadingCoeff.natAbs g.leadingCoeff.natAbs
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun X =>
    ha.trans_le (frequency_nonneg X _)), fun ε hε => ?_⟩
  filter_upwards [eventually_frequency_large_gcd_lt_of_large_prime r c hε,
    eventually_ge_atTop (max 1 (max C c))] with X hX hC
  have hXpos : 0 < X := (by decide : 0 < 1).trans_le ((le_max_left 1 _).trans hC)
  have hCX : C ≤ X := (le_max_left C c).trans ((le_max_right 1 _).trans hC)
  have hcX : c ≤ X := (le_max_right C c).trans ((le_max_right 1 _).trans hC)
  have hcoeff : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ (X : ℤ) := by
    have h : (C : ℤ) ≤ (X : ℤ) := by exact_mod_cast hCX
    simpa only [C, Nat.cast_sum, Int.natCast_natAbs] using h
  have hgc : g.leadingCoeff.natAbs ≤ c := le_max_right _ _
  have hfc : f.leadingCoeff.natAbs ≤ c := le_max_left _ _
  have hgX : g.leadingCoeff.natAbs < 2 * X + 1 := by omega
  have hl := frequency_exists_large_common_prime_fixed_le hXpos f g hf hg hcoeff hgX
  rw [hdf, hdg, ← pow_two] at hl
  exact hX f g hf hg hdf hdg hfc hgc hl

theorem uniform_gcd_tail_verified (r : ℕ) (c : Fin (r + 1) → ℤ) (hr : 3 ≤ r)
    (hc : c (Fin.last r) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ∀ a b : ℤ, a ≠ b → |a| ≤ (X : ℤ) → |b| ≤ (X : ℤ) →
        frequency X (fun z => X ^ 2 < valueGcd (specialize c a) (specialize c b) z) < ε := by
  let C := ∑ i, (c i).natAbs
  filter_upwards [eventually_frequency_large_gcd_lt_of_large_prime r (c (Fin.last r)).natAbs hε,
    eventually_ge_atTop (max 1 C)] with X hX hC
  intro a b _ ha _
  have hXpos : 0 < X := (by decide : 0 < 1).trans_le ((le_max_left 1 C).trans hC)
  have hCX : C ≤ X := (le_max_right 1 C).trans hC
  have hcoeff : ∑ i, |c i| ≤ (X : ℤ) := by
    have h : (C : ℤ) ≤ (X : ℤ) := by exact_mod_cast hCX
    simpa only [C, Nat.cast_sum, Int.natCast_natAbs] using h
  have hn (a : ℤ) : specialize c a ≠ 0 := by
    intro h
    have hd := specialize_natDegree c a hc
    rw [h, Polynomial.natDegree_zero] at hd
    omega
  have hlead (a : ℤ) : (specialize c a).leadingCoeff.natAbs ≤ (c (Fin.last r)).natAbs := by
    rw [specialize_leadingCoeff c a hc]
  exact hX _ _ (hn a) (hn b) (specialize_natDegree c a hc) (specialize_natDegree c b hc)
    (hlead a) (hlead b) (frequency_exists_large_common_prime_specialize_le (b := b) c hc hXpos hcoeff ha)


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

def gcdPrimePrefix (f g : ℤ[X]) (d K : ℕ) (z : ℤ × ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ K →
    p ^ d.factorization p ∣ valueGcd f g z ∧
      ¬ p ^ (d.factorization p + 1) ∣ valueGcd f g z

lemma exact_gcd_implies_gcdPrimePrefix {f g : ℤ[X]} {d K : ℕ} {z : ℤ × ℤ}
    (hd : 0 < d) (h : valueGcd f g z = d) : gcdPrimePrefix f g d K z := by
  intro p hp _
  rw [h, hp.pow_dvd_iff_le_factorization hd.ne', hp.pow_dvd_iff_le_factorization hd.ne']
  exact ⟨le_rfl, by omega⟩

lemma gcd_eq_of_gcdPrimePrefix_of_no_large_common_prime
    {f g : ℤ[X]} {d K : ℕ} {z : ℤ × ℤ} (hd : 0 < d) (hK : 2 ≤ K) (hdK : d ≤ K)
    (hprefix : gcdPrimePrefix f g d K z)
    (hlarge : ¬ ∃ p : ℕ, p.Prime ∧ K < p ∧ (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) :
    valueGcd f g z = d := by
  have hn : valueGcd f g z ≠ 0 := by
    intro hz
    exact (hprefix 2 Nat.prime_two hK).2 (hz ▸ dvd_zero _)
  apply Nat.eq_of_factorization_eq hn hd.ne'
  intro p
  by_cases hp : p.Prime
  · by_cases hpK : p ≤ K
    · specialize hprefix p hp hpK
      rw [hp.pow_dvd_iff_le_factorization hn, hp.pow_dvd_iff_le_factorization hn] at hprefix
      omega
    · have hpd : ¬ p ∣ d := by
        intro hpd
        exact hpK ((Nat.le_of_dvd hd hpd).trans hdK)
      have hpn : ¬ p ∣ valueGcd f g z := fun h =>
        hlarge ⟨p, hp, Nat.lt_of_not_ge hpK, (dvd_valueGcd_iff f g z p).mp h⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hpn, Nat.factorization_eq_zero_of_not_dvd hpd]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

lemma frequency_exact_gcd_le_prefix {f g : ℤ[X]} {d K X : ℕ} (hd : 0 < d) :
    frequency X (fun z => valueGcd f g z = d) ≤ frequency X (gcdPrimePrefix f g d K) :=
  frequency_mono fun _ _ h => exact_gcd_implies_gcdPrimePrefix hd h

lemma frequency_gcdPrimePrefix_le_exact_add_large_common_prime {f g : ℤ[X]} {d K X : ℕ}
    (hd : 0 < d) (hK : 2 ≤ K) (hdK : d ≤ K) :
    frequency X (gcdPrimePrefix f g d K) ≤ frequency X (fun z => valueGcd f g z = d) +
      frequency X (fun z => ∃ p : ℕ, p.Prime ∧ K < p ∧
        (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2) := by
  let P (z : ℤ × ℤ) := valueGcd f g z = d
  let Q (z : ℤ × ℤ) := ∃ p : ℕ, p.Prime ∧ K < p ∧
    (p : ℤ) ∣ f.eval z.1 ∧ (p : ℤ) ∣ g.eval z.2
  calc
    _ ≤ frequency X (fun z => P z ∨ Q z) := by
      classical
      apply frequency_mono
      intro z _ hz
      by_cases h : Q z
      · exact Or.inr h
      · exact Or.inl (gcd_eq_of_gcdPrimePrefix_of_no_large_common_prime hd hK hdK hz h)
    _ ≤ _ := frequency_or_le_add X P Q

lemma eventually_frequency_common_prime_gt_le (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    {K : ℕ} (hK : 0 < K) (hfK : f.leadingCoeff.natAbs ≤ K) (hgK : g.leadingCoeff.natAbs ≤ K) :
    ∀ᶠ X : ℕ in atTop,
      frequency X (fun z => ∃ p : ℕ, p.Prime ∧ K < p ∧ (p : ℤ) ∣ f.eval z.1 ∧
        (p : ℤ) ∣ g.eval z.2) ≤
      4 * (f.natDegree : ℝ) * g.natDegree / K +
        ((f.natDegree : ℝ) * g.natDegree + f.natDegree) / (2 * (X : ℝ) + 1) := by
  let C := ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs
  filter_upwards [eventually_ge_atTop (max K C)] with X hX
  have hKX : K ≤ X := (le_max_left K C).trans hX
  have hCX : C ≤ X := (le_max_right K C).trans hX
  have hcoeff : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ (X : ℤ) := by
    have h : (C : ℤ) ≤ (X : ℤ) := by exact_mod_cast hCX
    simpa only [C, Nat.cast_sum, Int.natCast_natAbs] using h
  have hl := frequency_exists_large_common_prime_fixed_le (hK.trans_le hKX) f g hf hg hcoeff
    (show g.leadingCoeff.natAbs < 2 * X + 1 by omega)
  exact (frequency_common_prime_gt_le hK (show K ≤ 2 * X by omega) f g hf hg hfK hgK).trans
    (add_le_add le_rfl hl)


end OMA.S_mo_362145

end

section

open Filter
open scoped Topology

namespace OMA.S_mo_362145

noncomputable def residueFraction {q : ℕ} (X : ℕ) (R : Finset (ZMod q)) : ℝ :=
  (((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun a : ℤ => (a : ZMod q) ∈ R)).card : ℝ) /
    (2 * (X : ℝ) + 1)

lemma residueFraction_le {q : ℕ} (hq : 0 < q) (X : ℕ) (R : Finset (ZMod q)) :
    residueFraction X R ≤ (R.card : ℝ) / (q : ℝ) + (R.card : ℝ) / (2 * (X : ℝ) + 1) := by
  let B := (((X : ℤ) - -(X : ℤ)) / (q : ℤ)).toNat
  have hqx : 0 < (q : ℤ) := by exact_mod_cast hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB :
      (B : ℝ) * (q : ℝ) ≤ 2 * (X : ℝ) := by
    have hraw := Int.ediv_mul_le ((X : ℤ) - -(X : ℤ)) hqx.ne'
    have hn := Int.ediv_nonneg (show 0 ≤ (X : ℤ) - -(X : ℤ) by omega) hqx.le
    have hb : (B : ℤ) = ((X : ℤ) - -(X : ℤ)) / (q : ℤ) := Int.toNat_of_nonneg hn
    have hraw' : (B : ℤ) * (q : ℤ) ≤ 2 * (X : ℤ) := by rw [hb]; omega
    exact_mod_cast hraw'
  have ht := card_Icc_filter_cast_mem_le hq (lo := -(X : ℤ)) (hi := X) (by omega) R
  have htR :
      (((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun a : ℤ => (a : ZMod q) ∈ R)).card : ℝ) ≤
        ((B : ℝ) + 1) * R.card := by exact_mod_cast ht
  have hpos : 0 < 2 * (X : ℝ) + 1 := by positivity
  have hB' : (B : ℝ) ≤ (2 * (X : ℝ) + 1) / (q : ℝ) :=
    (le_div_iff₀ hqr).mpr (hB.trans (by linarith))
  unfold residueFraction
  calc
    _ ≤ (((B : ℝ) + 1) * R.card) / (2 * (X : ℝ) + 1) :=
      div_le_div_of_nonneg_right htR hpos.le
    _ ≤ (((2 * (X : ℝ) + 1) / (q : ℝ) + 1) * R.card) / (2 * (X : ℝ) + 1) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hB' le_rfl) (by positivity)) hpos.le
    _ = _ := by field_simp

lemma residueFraction_add_compl {q : ℕ} [NeZero q] (X : ℕ) (R : Finset (ZMod q)) :
    residueFraction X R + residueFraction X Rᶜ = 1 := by
  let s := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let P (a : ℤ) := (a : ZMod q) ∈ R
  have hcomp : s.filter (fun a : ℤ => (a : ZMod q) ∈ Rᶜ) = s.filter (fun a => ¬ P a) := by
    ext a
    simp [P]
  have hsum : (s.filter P).card + (s.filter fun a => ¬ P a).card = 2 * X + 1 :=
    (Finset.card_filter_add_card_filter_not (s := s) P).trans (card_int_box_side X)
  unfold residueFraction
  change ((s.filter P).card : ℝ) / _ +
    ((s.filter (fun a : ℤ => (a : ZMod q) ∈ Rᶜ)).card : ℝ) / _ = _
  rw [hcomp, ← add_div, ← Nat.cast_add, hsum]
  push_cast
  exact div_self (by positivity)

lemma residueFraction_lower {q : ℕ} (hq : 0 < q) (X : ℕ) (R : Finset (ZMod q)) :
    (R.card : ℝ) / (q : ℝ) - (q : ℝ) / (2 * (X : ℝ) + 1) ≤ residueFraction X R := by
  have : NeZero q := ⟨hq.ne'⟩
  have hcomp := residueFraction_le hq X Rᶜ
  have hsum := residueFraction_add_compl X R
  have hcard : Rᶜ.card + R.card = q := by
    change (Finset.univ \ R).card + R.card = q
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  have hcardR : (Rᶜ.card : ℝ) + R.card = q := by exact_mod_cast hcard
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsumOne : (Rᶜ.card : ℝ) / q + (R.card : ℝ) / q = 1 := by
    rw [← add_div, hcardR, div_self hqr.ne']
  have hterm : (Rᶜ.card : ℝ) / (2 * (X : ℝ) + 1) ≤ (q : ℝ) / (2 * (X : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [show 0 ≤ (R.card : ℝ) by positivity]) (by positivity)
  linarith

lemma tendsto_residueFraction {q : ℕ} (hq : 0 < q) (R : Finset (ZMod q)) :
    Tendsto (fun X : ℕ => residueFraction X R) atTop (𝓝 ((R.card : ℝ) / (q : ℝ))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_const_div_box_width_lt (C := (q : ℝ))
      (show 0 < (R.card : ℝ) / (q : ℝ) - a by linarith)] with X hX
    linarith [residueFraction_lower hq X R]
  · intro a ha
    filter_upwards [eventually_const_div_box_width_lt (C := (R.card : ℝ))
      (show 0 < a - (R.card : ℝ) / (q : ℝ) by linarith)] with X hX
    linarith [residueFraction_le hq X R]


end OMA.S_mo_362145

end

section

open Filter
open scoped Topology

namespace OMA.S_mo_362145

lemma frequency_residue_rectangle {q : ℕ} (X : ℕ) (R S : Finset (ZMod q)) :
    frequency X (fun z => (z.1 : ZMod q) ∈ R ∧ (z.2 : ZMod q) ∈ S) =
      residueFraction X R * residueFraction X S := by
  let t := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let u := t.filter (fun a : ℤ => (a : ZMod q) ∈ R)
  let v := t.filter (fun a : ℤ => (a : ZMod q) ∈ S)
  have he : boxEvent X (fun z => (z.1 : ZMod q) ∈ R ∧ (z.2 : ZMod q) ∈ S) =
      u.product v := by
    ext z
    rw [mem_boxEvent]
    change (z ∈ t ×ˢ t ∧ _) ↔ z ∈ u ×ˢ v
    simp only [Finset.mem_product, u, v, Finset.mem_filter]
    tauto
  have hprod : (u.product v).card = u.card * v.card := Finset.card_product _ _
  rw [frequency_eq_boxEvent, he, hprod, Nat.cast_mul]
  change (u.card : ℝ) * v.card / (2 * (X : ℝ) + 1) ^ 2 =
    ((u.card : ℝ) / (2 * (X : ℝ) + 1)) * ((v.card : ℝ) / (2 * (X : ℝ) + 1))
  rw [div_mul_div_comm, pow_two]

def reduceBoxPair (q : ℕ) (z : ℤ × ℤ) : ZMod q × ZMod q := (z.1, z.2)

lemma frequency_pair_residues_eq_sum {q : ℕ} (X : ℕ) (R : Finset (ZMod q × ZMod q)) :
    frequency X (fun z => reduceBoxPair q z ∈ R) =
      ∑ w ∈ R, residueFraction X {w.1} * residueFraction X {w.2} := by
  classical
  let s := boxEvent X (fun z => reduceBoxPair q z ∈ R)
  have hmaps : Set.MapsTo (reduceBoxPair q) (s : Set (ℤ × ℤ)) R :=
    fun _ hz => (mem_boxEvent.mp hz).2
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ w : ZMod q × ZMod q, w ∈ R →
      (s.filter (fun z => reduceBoxPair q z = w)) =
        boxEvent X (fun z => (z.1 : ZMod q) ∈ ({w.1} : Finset (ZMod q)) ∧ (z.2 : ZMod q) ∈ ({w.2} : Finset (ZMod q))) := by
    intro w hw
    ext z
    simp only [Finset.mem_filter, s, mem_boxEvent, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hz, _⟩, he⟩
      exact ⟨hz, congrArg Prod.fst he, congrArg Prod.snd he⟩
    · rintro ⟨hz, h1, h2⟩
      have he : reduceBoxPair q z = w := Prod.ext h1 h2
      exact ⟨⟨hz, he.symm ▸ hw⟩, he⟩
  have hcard : s.card = ∑ w ∈ R,
      (boxEvent X (fun z => (z.1 : ZMod q) ∈ ({w.1} : Finset (ZMod q)) ∧ (z.2 : ZMod q) ∈ ({w.2} : Finset (ZMod q)))).card := by
    refine hsum.trans (Finset.sum_congr rfl fun w hw => ?_)
    rw [hfiber w hw]
  simp only [← frequency_residue_rectangle, frequency_eq_boxEvent, ← Finset.sum_div, ← Nat.cast_sum]
  change (s.card : ℝ) / _ = _
  rw [hcard]

lemma tendsto_frequency_pair_residues {q : ℕ} (hq : 0 < q) (R : Finset (ZMod q × ZMod q)) :
    Tendsto (fun X : ℕ => frequency X (fun z => reduceBoxPair q z ∈ R)) atTop
      (𝓝 ((R.card : ℝ) / (q : ℝ) ^ 2)) := by
  simp_rw [frequency_pair_residues_eq_sum]
  have hsum := tendsto_finsetSum R (fun (w : ZMod q × ZMod q) _ =>
    (tendsto_residueFraction hq {w.1}).mul (tendsto_residueFraction hq {w.2}))
  simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_const, nsmul_eq_mul] at hsum
  convert hsum using 2
  rw [div_mul_div_comm, one_mul, mul_one_div, pow_two]


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

noncomputable def polynomialRootResidues (q : ℕ) [NeZero q] (f : ℤ[X]) : Finset (ZMod q) :=
  Finset.univ.filter (fun a => (f.map (Int.castRingHom (ZMod q))).eval a = 0)

lemma mem_polynomialRootResidues_cast {q : ℕ} [NeZero q] (f : ℤ[X]) (x : ℤ) :
    (x : ZMod q) ∈ polynomialRootResidues q f ↔ (q : ℤ) ∣ f.eval x := by
  simpa only [polynomialRootResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    using zmod_eval_eq_zero_iff (p := q) f x

lemma rootFrequency_eq_residue_card {q : ℕ} [NeZero q] (f : ℤ[X]) :
    rootFrequency f q = ((polynomialRootResidues q f).card : ℝ) / (q : ℝ) := by
  unfold rootFrequency
  congr 2
  apply Finset.card_bijective (fun i : Fin q => (i.val : ZMod q))
  · constructor
    · intro i j h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
        using congrArg (ZMod.val (n := q)) h
    · intro a
      exact ⟨⟨a.val, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [Int.cast_natCast] using (mem_polynomialRootResidues_cast f (i.val : ℤ)).symm

lemma tendsto_frequency_common_divisibility (q : ℕ) [NeZero q] (f g : ℤ[X]) :
    Tendsto (fun X : ℕ => frequency X (fun z => (q : ℤ) ∣ f.eval z.1 ∧ (q : ℤ) ∣ g.eval z.2))
      atTop (𝓝 (rootFrequency f q * rootFrequency g q)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [rootFrequency_eq_residue_card, rootFrequency_eq_residue_card]
  simp_rw [← mem_polynomialRootResidues_cast f, ← mem_polynomialRootResidues_cast g,
    frequency_residue_rectangle]
  exact (tendsto_residueFraction hq (polynomialRootResidues q f)).mul
    (tendsto_residueFraction hq (polynomialRootResidues q g))

lemma frequency_diff_of_imp (X : ℕ) (P Q : ℤ × ℤ → Prop) (h : ∀ z, Q z → P z) :
    frequency X (fun z => P z ∧ ¬ Q z) = frequency X P - frequency X Q := by
  classical
  have he : boxEvent X (fun z => P z ∧ ¬ Q z) = boxEvent X P \ boxEvent X Q := by
    ext z
    simp only [mem_boxEvent, Finset.mem_sdiff]
    tauto
  have hs : boxEvent X Q ⊆ boxEvent X P := fun z hz =>
    mem_boxEvent.mpr ⟨(mem_boxEvent.mp hz).1, h z (mem_boxEvent.mp hz).2⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hs
  have hreal : (((boxEvent X P \ boxEvent X Q).card : ℕ) : ℝ) =
      ((boxEvent X P).card : ℝ) - ((boxEvent X Q).card : ℝ) := by
    have he' : (((boxEvent X P \ boxEvent X Q).card : ℕ) : ℝ) + (boxEvent X Q).card =
      (boxEvent X P).card := by exact_mod_cast hcard
    linarith
  rw [frequency_eq_boxEvent, frequency_eq_boxEvent, frequency_eq_boxEvent, he, hreal, sub_div]

noncomputable def localGcdResidues (f g : ℤ[X]) (p e : ℕ) [NeZero (p ^ e)]
    [NeZero (p ^ (e + 1))] : Finset (ZMod (p ^ (e + 1)) × ZMod (p ^ (e + 1))) :=
  Finset.univ.filter fun z =>
    let φ := ZMod.castHom (pow_dvd_pow p e.le_succ) (ZMod (p ^ e))
    (φ z.1 ∈ polynomialRootResidues (p ^ e) f ∧ φ z.2 ∈ polynomialRootResidues (p ^ e) g) ∧
      ¬ (z.1 ∈ polynomialRootResidues (p ^ (e + 1)) f ∧ z.2 ∈ polynomialRootResidues (p ^ (e + 1)) g)

lemma mem_localGcdResidues_reduceBoxPair (f g : ℤ[X]) (p e : ℕ) [NeZero (p ^ e)]
    [NeZero (p ^ (e + 1))] (z : ℤ × ℤ) :
    reduceBoxPair (p ^ (e + 1)) z ∈ localGcdResidues f g p e ↔
      p ^ e ∣ valueGcd f g z ∧ ¬ p ^ (e + 1) ∣ valueGcd f g z := by
  simp only [localGcdResidues, Finset.mem_filter, Finset.mem_univ, true_and, reduceBoxPair,
    map_intCast, mem_polynomialRootResidues_cast, ← dvd_valueGcd_iff]

lemma card_localGcdResidues_div_eq (f g : ℤ[X]) (d p : ℕ) (hp : p.Prime) :
    let e := d.factorization p
    letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    letI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ((localGcdResidues f g p e).card : ℝ) / ((p ^ (e + 1) : ℕ) : ℝ) ^ 2 = localMass f g d p := by
  dsimp only
  let e := d.factorization p
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let P (z : ℤ × ℤ) := p ^ e ∣ valueGcd f g z
  let Q (z : ℤ × ℤ) := p ^ (e + 1) ∣ valueGcd f g z
  have hP : Tendsto (fun X : ℕ => frequency X P) atTop
      (𝓝 (rootFrequency f (p ^ e) * rootFrequency g (p ^ e))) := by
    simpa only [P, dvd_valueGcd_iff] using tendsto_frequency_common_divisibility (p ^ e) f g
  have hQ : Tendsto (fun X : ℕ => frequency X Q) atTop
      (𝓝 (rootFrequency f (p ^ (e + 1)) * rootFrequency g (p ^ (e + 1)))) := by
    simpa only [Q, dvd_valueGcd_iff] using tendsto_frequency_common_divisibility (p ^ (e + 1)) f g
  have he : ∀ X : ℕ, frequency X (fun z => P z ∧ ¬ Q z) = frequency X P - frequency X Q :=
    fun X => frequency_diff_of_imp X P Q (fun _ hz => dvd_trans (pow_dvd_pow p e.le_succ) hz)
  have hlocal : Tendsto (fun X : ℕ => frequency X (fun z => P z ∧ ¬ Q z)) atTop
      (𝓝 (localMass f g d p)) := by
    simp_rw [he]
    exact hP.sub hQ
  have hres := tendsto_frequency_pair_residues (pow_pos hp.pos _) (localGcdResidues f g p e)
  simp_rw [mem_localGcdResidues_reduceBoxPair] at hres
  exact tendsto_nhds_unique hres hlocal


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Function Topology

namespace OMA.S_mo_362145

def primesThrough (K : ℕ) : Finset {p : ℕ // p.Prime} :=
  (Finset.range (K + 1)).subtype Nat.Prime

lemma mem_primesThrough {K : ℕ} {p : {p : ℕ // p.Prime}} :
    p ∈ primesThrough K ↔ p.val ≤ K := by
  simp [primesThrough, Finset.mem_subtype]

theorem tendsto_frequency_gcdPrimePrefix (f g : ℤ[X]) (d K : ℕ) :
    Tendsto (fun X : ℕ => frequency X (gcdPrimePrefix f g d K)) atTop
      (𝓝 (∏ p ∈ primesThrough K, localMass f g d p.val)) := by
  classical
  let ι : Type := ↥(primesThrough K)
  let vp (i : ι) : ℕ := i.val.val
  have hp (i : ι) : (vp i).Prime := i.val.property
  let e (i : ι) := d.factorization (vp i)
  let q (i : ι) := vp i ^ (e i + 1)
  have hq (i : ι) : 0 < q i := pow_pos (hp i).pos _
  have hcop : Pairwise (Nat.Coprime on q) := by
    intro i j hij
    change Nat.Coprime (vp i ^ (e i + 1)) (vp j ^ (e j + 1))
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i) (hp j)).mpr ?_)
    exact fun h => hij (Subtype.ext (Subtype.ext h))
  let M := ∏ i, q i
  have hM : 0 < M := Finset.prod_pos fun i _ => hq i
  have : NeZero M := ⟨hM.ne'⟩
  let crt : ZMod M ≃+* ∀ i, ZMod (q i) := ZMod.prodEquivPi q hcop
  let E : ZMod M × ZMod M ≃ (∀ i, ZMod (q i) × ZMod (q i)) := by
    refine ⟨fun w i => (crt w.1 i, crt w.2 i),
      fun h => (crt.symm (fun i => (h i).1), crt.symm (fun i => (h i).2)), ?_, ?_⟩
    · intro w
      exact Prod.ext (crt.symm_apply_apply w.1) (crt.symm_apply_apply w.2)
    · intro h
      funext i
      exact Prod.ext (congrFun (crt.apply_symm_apply (fun j => (h j).1)) i)
        (congrFun (crt.apply_symm_apply (fun j => (h j).2)) i)
  let T (i : ι) : Finset (ZMod (q i) × ZMod (q i)) := by
    have : NeZero (vp i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : NeZero (vp i ^ (e i + 1)) := ⟨(hq i).ne'⟩
    exact localGcdResidues f g (vp i) (e i)
  let R : Finset (ZMod M × ZMod M) := Finset.univ.filter (fun w => E w ∈ Fintype.piFinset T)
  have hcard : R.card = ∏ i, (T i).card := by
    calc
      _ = (Fintype.piFinset T).card := Finset.card_equiv E fun w => by simp [R]
      _ = _ := Fintype.card_piFinset T
  have hcast (i : ι) (x : ℤ) : crt (x : ZMod M) i = (x : ZMod (q i)) := by
    simp [crt]
  have hcoord (z : ℤ × ℤ) (i : ι) :
      E (reduceBoxPair M z) i = reduceBoxPair (q i) z :=
    Prod.ext (hcast i z.1) (hcast i z.2)
  have hlocal (z : ℤ × ℤ) (i : ι) : reduceBoxPair (q i) z ∈ T i ↔
      vp i ^ e i ∣ valueGcd f g z ∧ ¬ vp i ^ (e i + 1) ∣ valueGcd f g z := by
    have : NeZero (vp i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : NeZero (vp i ^ (e i + 1)) := ⟨(hq i).ne'⟩
    exact mem_localGcdResidues_reduceBoxPair f g (vp i) (e i) z
  have hmem (z : ℤ × ℤ) : reduceBoxPair M z ∈ R ↔ gcdPrimePrefix f g d K z := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hcoord, hlocal]
    constructor
    · intro h p hpp hpK
      exact h ⟨⟨p, hpp⟩, mem_primesThrough.mpr hpK⟩
    · intro h i
      exact h (vp i) (hp i) (mem_primesThrough.mp i.property)
  have hratio : (R.card : ℝ) / (M : ℝ) ^ 2 = ∏ p ∈ primesThrough K, localMass f g d p.val := by
    have hden : (M : ℝ) ^ 2 = ∏ i, (q i : ℝ) ^ 2 := by
      change ((↑(∏ i : ι, q i) : ℝ) ^ 2) = _
      rw [Nat.cast_prod, Finset.prod_pow]
    rw [hcard, Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    calc
      _ = ∏ i : ι, localMass f g d (vp i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact card_localGcdResidues_div_eq f g d (vp i) (hp i)
      _ = _ := Finset.prod_coe_sort (primesThrough K) (fun p => localMass f g d p.val)
  have hlim := tendsto_frequency_pair_residues hM R
  simpa only [hmem, hratio] using hlim


end OMA.S_mo_362145

end

section

open Filter Polynomial
open scoped Topology

namespace OMA.S_mo_362145

lemma localMass_bounds (f g : ℤ[X]) (d p : ℕ) (hp : p.Prime) :
    0 ≤ localMass f g d p ∧ localMass f g d p ≤ 1 := by
  let e := d.factorization p
  let q := p ^ (e + 1)
  have hq : 0 < q := pow_pos hp.pos _
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne'⟩
  let T := localGcdResidues f g p e
  have hm : (T.card : ℝ) / (q : ℝ) ^ 2 = localMass f g d p :=
    card_localGcdResidues_div_eq f g d p hp
  have hc := T.card_le_univ
  have hc' : T.card ≤ q ^ 2 := by
    simpa only [Fintype.card_prod, ZMod.card, pow_two] using hc
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [← hm]
  exact ⟨by positivity, (div_le_one₀ (pow_pos hqR _)).mpr (by exact_mod_cast hc')⟩

lemma multipliable_localMass (f g : ℤ[X]) (d : ℕ) :
    Multipliable (fun p : {p : ℕ // p.Prime} => localMass f g d p.val) := by
  let A (p : {p : ℕ // p.Prime}) := localMass f g d p.val
  let F (s : Finset {p : ℕ // p.Prime}) := ∏ p ∈ s, A p
  have hmono : Antitone F := fun _ _ hst =>
    Finset.prod_le_prod_of_subset_of_le_one hst
      (fun p _ => (localMass_bounds f g d p.val p.property).1)
      (fun p _ _ => (localMass_bounds f g d p.val p.property).2)
  have he : (Set.range F).Nonempty := ⟨F ∅, ⟨∅, rfl⟩⟩
  have hbelow : BddBelow (Set.range F) := ⟨0, fun _ hx => by
    obtain ⟨s, rfl⟩ := hx
    exact Finset.prod_nonneg fun p _ => (localMass_bounds f g d p.val p.property).1⟩
  refine ⟨sInf (Set.range F), ?_⟩
  exact tendsto_atTop_isGLB hmono (isGLB_csInf he hbelow)

lemma tendsto_prime_prefix_product (f g : ℤ[X]) (d : ℕ) :
    Tendsto (fun K : ℕ => ∏ p ∈ primesThrough K, localMass f g d p.val) atTop
      (𝓝 (∏' p : {p : ℕ // p.Prime}, localMass f g d p.val)) := by
  have hcofinal : Tendsto primesThrough atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    filter_upwards [eventually_ge_atTop (s.sup (fun p => p.val))] with K hK
    intro p hp
    exact mem_primesThrough.mpr ((Finset.le_sup (f := fun p => p.val) hp).trans hK)
  exact (multipliable_localMass f g d).hasProd.comp hcofinal

theorem exact_gcd_distribution_verified (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    Tendsto (fun X : ℕ => frequency X (fun z => valueGcd f g z = d))
      atTop (𝓝 (∏' p : {p : ℕ // p.Prime}, localMass f g d p.val)) := by
  let L := ∏' p : {p : ℕ // p.Prime}, localMass f g d p.val
  let F (K : ℕ) := ∏ p ∈ primesThrough K, localMass f g d p.val
  let N := max 2 (max d (max f.leadingCoeff.natAbs g.leadingCoeff.natAbs))
  have hprod : Tendsto F atTop (𝓝 L) := tendsto_prime_prefix_product f g d
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let δ := (L - a) / 4
    let b := a + 2 * δ
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hb : b < L := by dsimp [b, δ]; linarith
    have hδ' : 0 < δ / 2 := by positivity
    obtain ⟨K, hKN, hKprod, hKsize⟩ := ((eventually_ge_atTop N).and
      ((hprod.eventually (lt_mem_nhds hb)).and
        ((tendsto_const_div_atTop_nhds_zero_nat (4 * (f.natDegree : ℝ) * g.natDegree)).eventually
          (gt_mem_nhds hδ')))).exists
    have hK2 : 2 ≤ K := (le_max_left 2 _).trans hKN
    have hKd : d ≤ K := (le_max_left d _).trans ((le_max_right 2 _).trans hKN)
    have hKf : f.leadingCoeff.natAbs ≤ K :=
      (le_max_left _ _).trans ((le_max_right d _).trans ((le_max_right 2 _).trans hKN))
    have hKg : g.leadingCoeff.natAbs ≤ K :=
      (le_max_right _ _).trans ((le_max_right d _).trans ((le_max_right 2 _).trans hKN))
    have hK : 0 < K := (by decide : 0 < 2).trans_le hK2
    have hlimK := tendsto_frequency_gcdPrimePrefix f g d K
    have hlower : ∀ᶠ X : ℕ in atTop, b < frequency X (gcdPrimePrefix f g d K) :=
      hlimK.eventually (lt_mem_nhds hKprod)
    filter_upwards [hlower, eventually_frequency_common_prime_gt_le f g hf hg hK hKf hKg,
      eventually_const_div_box_width_lt
        (C := (f.natDegree : ℝ) * g.natDegree + f.natDegree) hδ'] with X hX hT hB
    have hcomp := frequency_gcdPrimePrefix_le_exact_add_large_common_prime
      (f := f) (g := g) (X := X) hd hK2 hKd
    dsimp [b] at hX
    linarith
  · intro a ha
    obtain ⟨K, hKa⟩ := (hprod.eventually (gt_mem_nhds ha)).exists
    filter_upwards [(tendsto_frequency_gcdPrimePrefix f g d K).eventually
      (gt_mem_nhds hKa)] with X hX
    exact (frequency_exact_gcd_le_prefix hd).trans_lt hX


end OMA.S_mo_362145

end

open OMA.S_mo_362145

theorem OMA.solution : type_of% @OMA.S_mo_362145.main := by
  constructor
  · intro f g r hr hdf hdg _
    have hf : f ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hdf
      omega
    have hg : g ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hdg
      omega
    exact ⟨fun d hd => exact_gcd_distribution_verified f g hf hg d hd,
      fixed_gcd_tail_verified f g r hr hdf hdg⟩
  · exact uniform_gcd_tail_verified
