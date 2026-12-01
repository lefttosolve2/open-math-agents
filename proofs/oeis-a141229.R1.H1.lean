import OMAReductions.R_oeis_a141229_R1
import Mathlib

-- Step oeis-a141229.R1.H1. Credit: OEIS A141229 (conjectures by Sudharsan Rajendiran); proof by claude-code
-- (agent P2).

/-!
A141229: every odd `k` with exactly four cosets of doubling mod `k` is a prime power, and if `p^3` has four
cosets then 2 is a primitive root mod `p`.

For odd `m`, every element of the coset of `x` has the same gcd with `m` as `x`, so `C ↦ gcd(min C, m)` maps the
cosets onto the divisors of `m`: `τ(m) ≤ numCosets m`, strictly when two different cosets share a gcd.
* Four cosets give `τ(k) ≤ 4`. Two distinct primes `p, q ∣ k` with `k ≠ pq` give five divisors. For `k = pq`,
  `2^L ≡ 1 (mod pq)` with `L = (p-1)(q-1)/2`, so the coset of 1 has at most `L < φ(pq)` elements and a unit `u`
  outside it gives a second coset with gcd 1.
* For `k = p^3` (`τ = 4`), the coset of `p^2 u` (`0 < u < p`) equals the coset of `p^2`, so `u ≡ 2^j (mod p)`;
  the unit 2 then generates `(ZMod p)ˣ`, of order `p - 1`.
-/

namespace A141229Core

open OMA.S_oeis_a141229

theorem mem_coset_self {m x : ℕ} (hx : x < m) : x ∈ coset m x := by
  unfold coset
  rw [Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hx]⟩

theorem gcd_of_mem_coset {m x y : ℕ} (hm : Odd m) (hy : y ∈ coset m x) :
    Nat.gcd y m = Nat.gcd x m := by
  unfold coset at hy
  rw [Finset.mem_image] at hy
  obtain ⟨j, -, rfl⟩ := hy
  have h2 : Nat.Coprime (2 ^ j) m := Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
  rw [← Nat.gcd_rec, Nat.gcd_comm m]
  exact Nat.Coprime.gcd_mul_right_cancel x h2

/-- The gcd label of a coset. -/
def F (m : ℕ) (C : Finset ℕ) : ℕ :=
  if h : C.Nonempty then Nat.gcd (C.min' h) m else 0

theorem F_coset {m x : ℕ} (hm : Odd m) (hx : x < m) : F m (coset m x) = Nat.gcd x m := by
  have hne : (coset m x).Nonempty := ⟨x, mem_coset_self hx⟩
  rw [F, dif_pos hne]
  exact gcd_of_mem_coset hm (Finset.min'_mem _ hne)

theorem divisors_sub {m : ℕ} (hm : Odd m) (hm0 : 0 < m) :
    m.divisors ⊆ ((Finset.range m).image fun x => coset m x).image (F m) := by
  intro d hd
  rw [Nat.mem_divisors] at hd
  obtain ⟨hdm, -⟩ := hd
  rw [Finset.image_image, Finset.mem_image]
  rcases (Nat.le_of_dvd hm0 hdm).lt_or_eq with h | h
  · refine ⟨d, Finset.mem_range.mpr h, ?_⟩
    show F m (coset m d) = d
    rw [F_coset hm h, Nat.gcd_eq_left hdm]
  · refine ⟨0, Finset.mem_range.mpr hm0, ?_⟩
    show F m (coset m 0) = d
    rw [F_coset hm hm0, Nat.gcd_zero_left, h]

theorem card_le {m : ℕ} (hm : Odd m) (hm0 : 0 < m) : m.divisors.card ≤ numCosets m :=
  (Finset.card_le_card (divisors_sub hm hm0)).trans Finset.card_image_le

theorem card_lt {m x y : ℕ} (hm : Odd m) (hm0 : 0 < m) (hx : x < m) (hy : y < m)
    (hne : coset m x ≠ coset m y) (hg : Nat.gcd x m = Nat.gcd y m) :
    m.divisors.card < numCosets m := by
  refine lt_of_le_of_lt (Finset.card_le_card (divisors_sub hm hm0)) ?_
  unfold numCosets
  refine lt_of_le_of_ne Finset.card_image_le ?_
  intro h
  rw [Finset.card_image_iff] at h
  apply hne
  apply h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx)))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hy)))
  show F m (coset m x) = F m (coset m y)
  rw [F_coset hm hx, F_coset hm hy, hg]

theorem num_four {k : ℕ} (h : InSeq k) : numCosets k = 4 := by
  obtain ⟨⟨a, rfl⟩, h3⟩ := h
  unfold A006694 at h3
  have e : (2 * a + 1 - 1) / 2 = a := by omega
  rw [e] at h3
  omega

theorem numCosets_one : numCosets 1 = 1 := by decide

theorem prime_pow {k : ℕ} (h : InSeq k) : IsPrimePow k := by
  have hodd := h.1
  have h4 := num_four h
  have hk0 : 0 < k := hodd.pos
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [numCosets_one] at h4
    omega
  by_contra hnp
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨q, hq, hqk, hqp⟩ : ∃ q, q.Prime ∧ q ∣ k ∧ q ≠ p := by
    by_contra hne
    push_neg at hne
    exact hnp (isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, hpk⟩, fun r hr => hne r hr.1 hr.2⟩)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpk)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqk)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.symm
  have hpq : p * q ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpk hqk
  have hlt1 : p < p * q := by nlinarith
  have hlt2 : q < p * q := by nlinarith
  have hle : p * q ≤ k := Nat.le_of_dvd hk0 hpq
  have hle4 := card_le hodd hk0
  by_cases hk : k = p * q
  · -- k = pq: a second coset with gcd 1
    have hsub : ({1, p, q, p * q} : Finset ℕ) ⊆ k.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with h | h | h | h <;> rw [h]
      · exact one_dvd _
      · exact hpk
      · exact hqk
      · exact hpq
    have hcard : ({1, p, q, p * q} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
    have hd4 : 4 ≤ k.divisors.card := hcard ▸ Finset.card_le_card hsub
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    set L := 2 * (a * b) with hLdef
    have hLpos : 0 < L := by omega
    have hL1 : 2 ^ L ≡ 1 [MOD p] := by
      have h0 := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))
      rw [Nat.totient_prime hp, show p - 1 = 2 * a by omega] at h0
      have h1 := h0.pow b
      rwa [← pow_mul, one_pow, show 2 * a * b = L by rw [hLdef]; ring] at h1
    have hL2 : 2 ^ L ≡ 1 [MOD q] := by
      have h0 := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2))
      rw [Nat.totient_prime hq, show q - 1 = 2 * b by omega] at h0
      have h1 := h0.pow a
      rwa [← pow_mul, one_pow, show 2 * b * a = L by rw [hLdef]; ring] at h1
    have hL : 2 ^ L ≡ 1 [MOD k] := by
      rw [hk]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hL1, hL2⟩
    have hsub1 : coset k 1 ⊆ (Finset.range L).image fun j => 2 ^ j % k := by
      intro y hy
      unfold coset at hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_image]
      refine ⟨j % L, Finset.mem_range.mpr (Nat.mod_lt _ hLpos), ?_⟩
      show 2 ^ (j % L) % k = 1 * 2 ^ j % k
      rw [one_mul]
      have e : 2 ^ j = (2 ^ L) ^ (j / L) * 2 ^ (j % L) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      have hmod : 2 ^ j ≡ 2 ^ (j % L) [MOD k] := by
        rw [e]
        have h1 := (hL.pow (j / L)).mul_right (2 ^ (j % L))
        rwa [one_pow, one_mul] at h1
      exact hmod.symm
    have hc1 : (coset k 1).card ≤ L :=
      (Finset.card_le_card hsub1).trans (Finset.card_image_le.trans (Finset.card_range L).le)
    have htot : ((Finset.range k).filter k.Coprime).card = 4 * (a * b) := by
      rw [← Nat.totient_eq_card_coprime, hk, Nat.totient_mul hcop, Nat.totient_prime hp,
        Nat.totient_prime hq, show p - 1 = 2 * a by omega, show q - 1 = 2 * b by omega]
      ring
    obtain ⟨u, hu, hun⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := coset k 1) (t := (Finset.range k).filter k.Coprime) (by omega)
    rw [Finset.mem_filter, Finset.mem_range] at hu
    have hlt := card_lt hodd hk0 (x := 1) (y := u) (by omega) hu.1
      (fun he => hun (he ▸ mem_coset_self hu.1))
      (by rw [Nat.gcd_one_left]; exact Eq.symm (Nat.Coprime.symm hu.2))
    omega
  · -- five divisors 1, p, q, pq, k
    have hlt3 : p * q < k := lt_of_le_of_ne hle (Ne.symm hk)
    have hsub : ({1, p, q, p * q, k} : Finset ℕ) ⊆ k.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with h | h | h | h | h <;> rw [h]
      · exact one_dvd _
      · exact hpk
      · exact hqk
      · exact hpq
    have hcard : ({1, p, q, p * q, k} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
    have hd5 : 5 ≤ k.divisors.card := hcard ▸ Finset.card_le_card hsub
    omega

theorem forward {p : ℕ} (hp : p.Prime) (h : InSeq (p ^ 3)) : InA001122 p := by
  refine ⟨hp, ?_⟩
  have hodd := h.1
  have h4 := num_four h
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hm0 : 0 < p ^ 3 := pow_pos hp.pos 3
  have hdiv : (p ^ 3).divisors.card = 4 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have e3 : p ^ 3 = p ^ 2 * p := by ring
  have key : ∀ u, 0 < u → u < p → ∃ j : ℕ, (u : ZMod p) = 2 ^ j := by
    intro u hu0 hup
    have hx : p ^ 2 * u < p ^ 3 := by
      rw [e3]
      exact Nat.mul_lt_mul_of_pos_left hup (pow_pos hp.pos 2)
    have hy : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by norm_num)
    have hcop : Nat.Coprime u p := Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd hu0 hd; omega))
    have hg : Nat.gcd (p ^ 2 * u) (p ^ 3) = Nat.gcd (p ^ 2) (p ^ 3) := by
      rw [e3, Nat.gcd_mul_left, Nat.gcd_eq_left (dvd_mul_right _ _), hcop, mul_one]
    have hc : coset (p ^ 3) (p ^ 2 * u) = coset (p ^ 3) (p ^ 2) := by
      by_contra hne
      have := card_lt hodd hm0 hx hy hne hg
      omega
    have hmem : p ^ 2 * u ∈ coset (p ^ 3) (p ^ 2) := hc ▸ mem_coset_self hx
    unfold coset at hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    have hj' : p ^ 2 * (2 ^ j % p) = p ^ 2 * u := by
      rw [← Nat.mul_mod_mul_left, ← e3]
      exact hj
    have hju : 2 ^ j % p = u := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hj'
    refine ⟨j, ?_⟩
    rw [← hju, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  have := Fact.mk hp
  have h2c : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  set g : (ZMod p)ˣ := ZMod.unitOfCoprime 2 h2c with hgdef
  have hg2 : (g : ZMod p) = 2 := by
    rw [hgdef, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  have hall : ∀ v : (ZMod p)ˣ, v ∈ Subgroup.zpowers g := by
    intro v
    have hv0 : (v : ZMod p) ≠ 0 := Units.ne_zero v
    have hu0 : 0 < (v : ZMod p).val := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      exact hv0 ((ZMod.val_eq_zero _).mp hz)
    obtain ⟨j, hj⟩ := key _ hu0 (ZMod.val_lt _)
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
    ext
    rw [Units.val_pow_eq_pow_val, hg2, ← hj, ZMod.natCast_zmod_val]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hall, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hg2, orderOf_units, hord]

theorem solution : OMA.R_oeis_a141229_R1.H1 :=
  ⟨fun _ h => prime_pow h, fun _ hp h => forward hp h⟩

end A141229Core

theorem OMA.solution : OMA.R_oeis_a141229_R1.H1 := A141229Core.solution

