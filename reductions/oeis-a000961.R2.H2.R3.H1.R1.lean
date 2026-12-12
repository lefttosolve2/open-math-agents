import OMAReductions.R_oeis_a000961_R2_H2_R3
import Mathlib

/-!
# Recovering the small-prime block by rational reconstruction

Split an odd support into the largest primes U and the remaining V. Write
n,a,s for the product, totient and deletion sum on U, and m,c,t on V.
The mass-two equation gives n ∣ a*c + s*m. If m² < n then c/m is the only
fraction x/y in (0,1] with y ≤ m satisfying that congruence. Primitivity
makes c/m reduced, so the *least* feasible denominator recovers all of V.
The first step is a partition estimate for arbitrary odd prime sets. The
second only needs the upper block and the least denominator computed from it.

Credit: @para1lel. Uses the mass lemmas of the parent and the nondivisibility
lemma of oeis-a000961.R2.
-/

namespace OMA.R_oeis_a000961_R2_H2_R3_H1_R1
open Finset OMA.R_oeis_a000961_R2_H2_R3

/-- Take the smallest third for V. Bound the reciprocal sum on the remaining
primes by comparison with consecutive odd integers starting at 2|V|+3. -/
def H1 : Prop := ∀ S : Finset ℕ, 3 ≤ S.card → (∀ p ∈ S, p.Prime ∧ Odd p) →
  ∃ U V : Finset ℕ, S = U ∪ V ∧ Disjoint U V ∧ V.card = S.card / 3 ∧
    (∀ p ∈ V, ∀ q ∈ U, p < q) ∧ (∏ p ∈ V, p)^2 < ∏ p ∈ U, p ∧
    3 * (∑ p ∈ U, ∏ q ∈ U.erase p, q) ≤ 2 * ∏ p ∈ U, p

/-- For each upper block test just one denominator. The lower block is
recovered as its prime factors, with no enumeration of the lower primes. -/
def H2 : Prop := ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ Odd p) →
  let n := ∏ p ∈ U, p
  let a := ∏ p ∈ U, (p - 1)
  let s := ∑ p ∈ U, ∏ q ∈ U.erase p, q
  3 * s ≤ 2 * n → ∀ m : ℕ, 1 < m → m^2 < n →
  IsLeast {y : ℕ | ∃ x : ℕ, 0 < x ∧ x ≤ y ∧ n ∣ a*x + s*y} m →
  let V := m.primeFactors
  (∀ p ∈ V, p.Prime ∧ Odd p) → (∀ p ∈ V, ∀ q ∈ U, p < q) →
  V.card = (U.card + V.card) / 3 → m = ∏ p ∈ V, p →
  (∀ p ∈ U ∪ V, ∀ q ∈ U ∪ V, ¬ p ∣ q - 1) →
  a * (∏ p ∈ V, (p - 1)) + s*m + n * (∑ p ∈ V, ∏ q ∈ V.erase p, q) ≠ 2*n*m

lemma cancel_block (U : Finset ℕ) (hp : ∀ p ∈ U, p.Prime)
    (h : ∀ p ∈ U, ∀ q ∈ U, ¬ p ∣ q - 1) (x : ℕ)
    (hd : (∏ p ∈ U, p) ∣ (∏ p ∈ U, (p - 1)) * x) : (∏ p ∈ U, p) ∣ x := by
  apply Finset.prod_primes_dvd _ (fun p hmem => (hp p hmem).prime)
  intro p hmem
  have pd := (dvd_prod_of_mem (fun i : ℕ => i) hmem).trans hd
  rcases (hp p hmem).dvd_mul.mp pd with ha | hx
  · obtain ⟨q, hq, hdq⟩ := ((hp p hmem).prime.dvd_finsetProd_iff _).mp ha
    exact (h p hmem q hq hdq).elim
  · exact hx

lemma reconstruct (n a s m c : ℕ) (hc : 0 < c) (hcm : c ≤ m) (hsize : m^2 < n)
    (hcon : n ∣ a*c + s*m) (hn : ∀ z, n ∣ a*z → n ∣ z) (hm : ∀ z, m ∣ c*z → m ∣ z) :
    IsLeast {y : ℕ | ∃ x : ℕ, 0 < x ∧ x ≤ y ∧ n ∣ a*x + s*y} m := by
  refine ⟨⟨c, hc, hcm, hcon⟩, ?_⟩
  rintro y ⟨x, hx, hxy, hdiv⟩
  by_contra! hy
  have h1 : n ∣ a * (c*y - x*m) := by
    rw [Nat.mul_sub, show a*(c*y) - a*(x*m) = (a*c+s*m)*y - (a*x+s*y)*m by
      rw [add_mul, add_mul, show s*m*y = s*y*m by ring, Nat.add_sub_add_right, mul_assoc, mul_assoc]]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left hcon _) (dvd_mul_of_dvd_left hdiv _)
  have h2 : n ∣ a * (x*m - c*y) := by
    rw [Nat.mul_sub, show a*(x*m) - a*(c*y) = (a*x+s*y)*m - (a*c+s*m)*y by
      rw [add_mul, add_mul, show s*y*m = s*m*y by ring, Nat.add_sub_add_right, mul_assoc, mul_assoc]]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hcon _)
  rw [sq] at hsize
  have l1 := lt_of_le_of_lt (Nat.mul_le_mul hcm hy.le) hsize
  have l2 := lt_of_le_of_lt (Nat.mul_le_mul_right m (hxy.trans hy.le)) hsize
  have z1 := Nat.eq_zero_of_dvd_of_lt (hn _ h1) (lt_of_le_of_lt (Nat.sub_le _ _) l1)
  have z2 := Nat.eq_zero_of_dvd_of_lt (hn _ h2) (lt_of_le_of_lt (Nat.sub_le _ _) l2)
  have eq : c*y = x*m := by omega
  exact hy.not_ge (Nat.le_of_dvd (hx.trans_le hxy) (hm y (eq.symm ▸ dvd_mul_left m x)))

lemma sum_union_blocks (U V : Finset ℕ) (h : Disjoint U V) :
    (∑ p ∈ U ∪ V, ∏ q ∈ (U ∪ V).erase p, q) =
    (∑ p ∈ U, ∏ q ∈ U.erase p, q) * (∏ p ∈ V, p) +
    (∏ p ∈ U, p) * ∑ p ∈ V, ∏ q ∈ V.erase p, q := by
  rw [sum_union h, sum_mul, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p hp
    have hev : V.erase p = V := erase_eq_of_notMem (disjoint_left.mp h hp)
    rw [erase_union_distrib, hev, prod_union (h.mono_left (erase_subset _ _))]
  · apply sum_congr rfl
    intro p hp
    have heu : U.erase p = U := erase_eq_of_notMem (disjoint_right.mp h hp)
    rw [erase_union_distrib, heu, prod_union (h.mono_right (erase_subset _ _))]

lemma blocks (h1 : H1) (h2 : H2) (S : Finset ℕ) (hk : 3 ≤ S.card)
    (hs : ∀ p ∈ S, p.Prime ∧ Odd p)
    (heq : (∏ p ∈ S, (p - 1)) + (∑ p ∈ S, ∏ q ∈ S.erase p, q) = 2 * ∏ p ∈ S, p) : False := by
  have hprim := OMA.R_oeis_a000961_R2.not_dvd_pred S (fun p h => (hs p h).1)
    (heq.symm ▸ dvd_mul_left (∏ p ∈ S, p) 2 : (∏ p ∈ S, p) ∣ (∏ p ∈ S, (p - 1)) + ∑ p ∈ S, ∏ q ∈ S.erase p, q)
  obtain ⟨U,V,rfl,hd,hcard,hord,hsize,hsmall⟩ := h1 S hk hs
  rw [card_union_of_disjoint hd] at hcard hk
  have hu : ∀ p ∈ U, p.Prime ∧ Odd p := fun p hp => hs p (mem_union_left _ hp)
  have hv : ∀ p ∈ V, p.Prime ∧ Odd p := fun p hp => hs p (mem_union_right _ hp)
  rw [prod_union hd, sum_union_blocks U V hd, prod_union hd, ← add_assoc, ← mul_assoc] at heq
  let m := ∏ p ∈ V, p
  have hc : 0 < ∏ p ∈ V, (p - 1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hv p hp).1.one_lt
  have hcm : (∏ p ∈ V, (p - 1)) ≤ m := prod_le_prod' fun p _ => Nat.sub_le _ _
  have hm : 1 < m := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < V.card by omega)
    exact (hv p hp).1.one_lt.trans_le (Nat.le_of_dvd (hc.trans_le hcm) (dvd_prod_of_mem _ hp))
  have hf : m.primeFactors = V := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hprime, hdiv, _⟩
      obtain ⟨q,hq,hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
      exact ((Nat.prime_dvd_prime_iff_eq hprime (hv q hq).1).mp hdq).symm ▸ hq
    · intro hp
      exact ⟨(hv p hp).1, dvd_prod_of_mem _ hp, by omega⟩
  have hcon : (∏ p ∈ U, p) ∣ (∏ p ∈ U, (p - 1)) * (∏ p ∈ V, (p - 1)) +
      (∑ p ∈ U, ∏ q ∈ U.erase p, q) * m := by
    apply (Nat.dvd_add_left (dvd_mul_right (∏ p ∈ U, p) (∑ p ∈ V, ∏ q ∈ V.erase p, q))).mp
    rw [show m = ∏ p ∈ V, p from rfl, heq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have least := reconstruct _ _ _ _ _ hc hcm hsize hcon
    (cancel_block U (fun p hp => (hu p hp).1) (fun p hp q hq => hprim p (mem_union_left _ hp) q (mem_union_left _ hq)))
    (cancel_block V (fun p hp => (hv p hp).1) (fun p hp q hq => hprim p (mem_union_right _ hp) q (mem_union_right _ hq)))
  have test := h2 U hu hsmall m hm hsize least
  dsimp only at test
  rw [hf] at test
  exact test hv hord hcard rfl hprim heq

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2_H2_R3.H1 := by
  intro h1 h2 T hT hall n a b gap p _ hregion hsmall hdvd hlt _ hp
  have h3 := three_le T hall
  have hn : 0 < n := prod_pos fun r hr => by exact_mod_cast (hall r hr).1.pos
  have hna : a < n := a_lt_n T hT h3
  have hb : n ≤ b := b_ge_n T h3
  have hquot : b / n = 1 := (Int.ediv_eq_iff_of_pos hn).mpr ⟨by linarith, by linarith⟩
  have hg : gap = 2*n - b := by dsimp [gap]; rw [hquot]; ring
  have hgap : 0 < gap := by omega
  have hpg : (p : ℤ) * gap = n - a := by
    dsimp [p]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hgap.le), Int.ediv_mul_cancel hdvd]
  have hout : p ∉ T := fun h => (hlt p h).false
  have hcard : 2 ≤ T.card := by
    by_contra! h
    have hc := card_pos.mpr hT
    obtain ⟨r,hr⟩ := card_eq_one.mp (show T.card = 1 by omega)
    dsimp [n,a] at hregion
    rw [hr] at hregion
    simp at hregion
    have := h3 r (by rw [hr]; simp)
    omega
  have primes : ∀ q ∈ insert p T, q.Prime ∧ Odd q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · obtain ⟨r,hr⟩ := hT
      have := hlt r hr
      have := h3 r hr
      exact ⟨hp, hp.odd_of_ne_two (by omega)⟩
    · exact hall _ hq
  apply blocks h1 h2 (insert p T) (by rw [card_insert_of_notMem hout]; omega) primes
  apply Nat.cast_injective (R := ℤ)
  push_cast only [Nat.cast_add, Nat.cast_prod, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  have he : (∏ q ∈ insert p T, ((q - 1 : ℕ) : ℤ)) = ∏ q ∈ insert p T, ((q : ℤ) - 1) := by
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (primes q hq).1.one_le, Nat.cast_one]
  rw [he, deletion_sum_insert T p hout, prod_insert hout, prod_insert hout]
  rw [hg] at hpg
  dsimp [b,n,a] at hpg
  linear_combination -hpg

end OMA.R_oeis_a000961_R2_H2_R3_H1_R1
