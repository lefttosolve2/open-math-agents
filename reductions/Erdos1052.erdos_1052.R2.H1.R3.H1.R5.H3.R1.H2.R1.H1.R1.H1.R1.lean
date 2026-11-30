import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1

/-! Extract a primitive prime divisor using cyclotomic growth and exceptional divisibility. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R1

open Polynomial Finset

/-- Cyclotomic growth dominates every prime factor of the index. -/
def H1 : Prop :=
  ∀ n b : ℕ, 2 < n → 3 ≤ b →
    n.primeFactors.sup id < (eval (b : ℤ) (cyclotomic n ℤ)).natAbs

/-- If every cyclotomic prime divides the index, the whole value
divides its largest prime factor. -/
def H2 : Prop :=
  ∀ n b : ℕ, 2 < n → 3 ≤ b →
    (∀ r ∈ (eval (b : ℤ) (cyclotomic n ℤ)).natAbs.primeFactors, r ∣ n) →
    (eval (b : ℤ) (cyclotomic n ℤ)).natAbs ∣ n.primeFactors.sup id

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro growth exceptional p a hp odd ⟨q, hq, big⟩
  let n := 2 * a
  have ha := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
    (Nat.dvd_of_mem_primeFactors hq)
  have hn : 2 < n := by dsimp [n]; omega
  have hb : 3 ≤ p := by have := hp.two_le; omega
  have hq' : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2,
      by omega⟩
  have hsup : q ≤ n.primeFactors.sup id := le_sup (f := id) hq'
  obtain ⟨r, hr, hnd⟩ : ∃ r ∈ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs.primeFactors, ¬ r ∣ n := by
    by_contra! hall
    exact (growth n p hn hb).not_ge (Nat.le_of_dvd (by omega) (exceptional n p hn hb hall))
  have hprime : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  have hroot : IsRoot (cyclotomic n (ZMod r)) (Nat.castRingHom (ZMod r) p) := by
    have e : ((p : ℤ) : ZMod r) = ↑(Int.castRingHom (ZMod r) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod r), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, e, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact_mod_cast Nat.dvd_of_mem_primeFactors hr
  have : NeZero (n : ZMod r) := NeZero.of_not_dvd (ZMod r) hnd
  have ord : n = orderOf (p : ZMod r) := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
  have nz := hprime.1.coprime_iff_not_dvd.mp
    (coprime_of_root_cyclotomic (by omega : 0 < n) hroot).symm
  have hd : n ∣ r - 1 := ord ▸ ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ p).1 nz)
  have nr := Nat.le_of_dvd (by have := hprime.1.two_le; omega : 0 < r - 1) hd
  have sn : n.primeFactors.sup id ≤ n := Finset.sup_le fun t ht =>
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors ht)
  refine ⟨r, hr, sn.trans_lt (by omega), ord.symm, ?_⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [hk]
  simp [n, Nat.mul_assoc]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R1
