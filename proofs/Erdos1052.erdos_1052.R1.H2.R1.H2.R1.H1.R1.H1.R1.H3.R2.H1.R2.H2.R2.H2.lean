import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2

/-!
The four-repeat branch is impossible. Besides 7937, the large Fermat
factor and the companion assumed in the statement, two other distinct
prime powers have to repeat. The 35-digit prime divisor Q of 2^1984 + 1
cannot occur once because 11 divides Q+1. The remaining cofactor is 2
modulo 3, so it has another prime divisor of that residue. Its simple
contribution would duplicate the factor 3 supplied by 5+1.

The factor Q is listed in FactorDB (https://factordb.com/index.php?query=2%5E1984%2B1).
Its primality and all needed integer identities are verified below. The
mod-three seed counting in another contributor notes #234570 and #240249
motivates using a cofactor without factoring it.
-/

namespace FourRepeatSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (odd_mult prime_67280421310721)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem c1 : Nat.Prime 44008897 :=
  lc 15 [2, 2, 2, 2, 2, 2, 3, 229213]

private theorem c2 : Nat.Prime 6441307 :=
  lc 2 [2, 3, 29, 37019]

private theorem c3 : Nat.Prime 9383177 :=
  lc 5 [2, 2, 2, 11, 106627]

private theorem c4 : Nat.Prime 2533457791 :=
  lc 3 [2, 3, 3, 3, 5, 9383177] (by simp [c3] <;> norm_num)

private theorem c5 : Nat.Prime 10346106141738378659 :=
  lc 2 [2, 317, 6441307, 2533457791] (by simp [c2, c4] <;> norm_num)

private theorem c6 : Nat.Prime 20692212283476757319 :=
  lc 7 [2, 10346106141738378659] (by simp [c5] <;> norm_num)

private theorem c7 : Nat.Prime 12336233736216589035035405211169537 :=
  lc 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 569, 44008897, 20692212283476757319] (by simp [c1, c6] <;> norm_num)

private theorem c8 : Nat.Prime 274177 := by norm_num

private theorem c9 : Nat.Prime 137089 := by norm_num

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem has_charge (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    change m = p * k at hk
    by_cases hcharge : p % 3 = 2
    · exact ⟨p, hp, ⟨k, hk⟩, hcharge⟩
    have hmod : 2 = (p % 3 * (k % 3)) % 3 := by
      calc
        2 = m % 3 := hm.symm
        _ = (p % 3 * (k % 3)) % 3 := by rw [hk, Nat.mul_mod]
    have hpmod : p % 3 = 1 := by
      by_contra hne
      have hzero : p % 3 = 0 := by omega
      simp [hzero] at hmod
    have hkmod : k % 3 = 2 := by simpa [hpmod] using hmod.symm
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hlt : k < m := by nlinarith [hp.two_le]
    obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hkmod
    exact ⟨q, hq, hqk.trans ⟨p, hk.trans (mul_comm _ _)⟩, hq3⟩

/- If p and 5 were simple, their two contributions of 3 would force
3 itself into the repeated support. The support bound rules that out. -/
private theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))

/- The cofactor is only used as an integer congruent to 2 modulo 3.
Its prime factorization is not needed. -/
private def seedCofactor : ℕ := 969957499188798600717129978942623736188172070655950832162592549784719981235369758584952838974449532091384258019810063797480170406639759666032700981648527052479943140916967971710471338313256728238597749113733156483161435911027890970076252231021383793767227412047459740656846747842622071888391374509849750953482348320338755938103895649486525523767824470910367347328413967182178795314549517558949956939017685419500500363457779463964880541500831782702314786691670451485673529119258246953429911454971402038875199917791414040348170180182070947329

private theorem seed_identity : 2^1984 + 1 =
    (7937 * 274177 * 67280421310721 * 12336233736216589035035405211169537) * seedCofactor := by decide +kernel

private theorem count_five {S : Finset ℕ} {r s t b p : ℕ}
    (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S) (hb : b ∈ S) (hp : p ∈ S)
    (hrs : r < s) (hst : s < t) (hrb : r < b) (hbs : b < s)
    (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t) (hpb : p ≠ b) :
    5 ≤ S.card := by
  have hsout : s ∉ ({t} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hst.ne
  have hbout : b ∉ ({s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbs.ne, (hbs.trans hst).ne⟩
  have hrout : r ∉ ({b,s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hrb.ne, hrs.ne, (hrs.trans hst).ne⟩
  have hpout : p ∉ ({r,b,s,t} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpr,hpb,hps,hpt⟩
  have hsub : ({p,r,b,s,t} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.insert_subset hr (Finset.insert_subset hb
      (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht))))
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hpout, Finset.card_insert_of_notMem hrout,
    Finset.card_insert_of_notMem hbout, Finset.card_insert_of_notMem hsout,
    Finset.card_singleton] at hcard

private theorem fifth_repeat {n b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (hseed : 2^1984 + 1 ∣ 2^padicValNat 2 n + 1)
    (ha : 0 < padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (hr : 7937 ∈ S) (hlarge : 67280421310721 ∈ S)
    (hb : b ∈ S) (hbalt : b = 274177 ∨ b = 137089) : 5 ≤ S.card := by
  classical
  have h2 : 2 ∣ n := by
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha.ne'
  have seed_member {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ 2^1984 + 1) : q ∣ n := by
    apply component_dvd hn Nat.prime_two h2 hq hq2
    rw [Nat.factorization_def n Nat.prime_two]
    exact hd.trans hseed
  have hQprime : Nat.Prime 12336233736216589035035405211169537 := c7
  have hQn := seed_member hQprime (by decide)
    (by rw [seed_identity]; exact (dvd_mul_left 12336233736216589035035405211169537 _).trans (dvd_mul_right _ _))
  have hQ : 12336233736216589035035405211169537 ∈ S := by
    by_contra hQout
    have he := simple_factorization hn.2.ne' hS hQprime (by decide) hQn hQout
    have hsrc : 11 ∣ 12336233736216589035035405211169537 ^ n.factorization 12336233736216589035035405211169537 + 1 := by rw [he, pow_one]; decide
    have h11 := component_dvd hn hQprime hQn (q := 11) (by norm_num) (by decide) hsrc
    have hx := hsmall 11 (by norm_num) h11 (by decide)
    norm_num at hx
  obtain ⟨p, hp, hpd, hpmod⟩ := has_charge seedCofactor (by decide +kernel)
  have hp2 : p ≠ 2 := by
    intro h
    exact (by decide +kernel : ¬2 ∣ seedCofactor) (h ▸ hpd)
  have hp5 : p ≠ 5 := by
    intro h
    exact (by decide +kernel : ¬5 ∣ seedCofactor) (h ▸ hpd)
  have hpn := seed_member hp hp2 (by rw [seed_identity]; exact hpd.trans (dvd_mul_left _ _))
  have hpS := charge_repeats hn hS hmin h5 hp hp2 hp5 hpn hpmod
  have hpr : p ≠ 7937 := by
    intro h
    exact (by decide +kernel : ¬7937 ∣ seedCofactor) (h ▸ hpd)
  have hpl : p ≠ 67280421310721 := by
    intro h
    exact (by decide +kernel : ¬67280421310721 ∣ seedCofactor) (h ▸ hpd)
  have hpQ : p ≠ 12336233736216589035035405211169537 := by
    intro h
    exact (by decide : ¬ (12336233736216589035035405211169537 : ℕ) % 3 = 2) (h ▸ hpmod)
  have hbr : 7937 < b := hbalt.elim
    (fun h => h.symm ▸ (by decide : 7937 < (274177 : ℕ)))
    (fun h => h.symm ▸ (by decide : 7937 < (137089 : ℕ)))
  have hbl : b < 67280421310721 := hbalt.elim
    (fun h => h.symm ▸ (by decide : (274177 : ℕ) < 67280421310721))
    (fun h => h.symm ▸ (by decide : (137089 : ℕ) < 67280421310721))
  have hbmod : b % 3 = 1 := hbalt.elim
    (fun h => h.symm ▸ (by decide : (274177 : ℕ) % 3 = 1))
    (fun h => h.symm ▸ (by decide : (137089 : ℕ) % 3 = 1))
  have hpb : p ≠ b := by
    intro h
    have he : b % 3 = 2 := h ▸ hpmod
    exact (by decide : (1 : ℕ) ≠ 2) (hbmod.symm.trans he)
  exact count_five hr hlarge hQ hb hpS (by decide) (by decide) hbr hbl hpr hpl hpQ hpb

end FourRepeatSeed

open FourRepeatSeed in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n t S ha hn hS hcard hr hcomp hlarge hmin _ _ hsmall hfactors
  have haPos : 0 < padicValNat 2 n := by rw [ha]; positivity
  have hseed : 2^1984 + 1 ∣ 2^padicValNat 2 n + 1 := by
    rw [ha]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.odd_mult (c := 1984) (m := 2*t+1) ⟨t, rfl⟩
  have hL : 67280421310721 ∈ S :=
    (hS _).mpr ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.prime_67280421310721, by decide, hlarge⟩
  have h5 := hfactors.2.1
  have hfloor (q : ℕ) (hq : q ∈ S) := (hmin q hq).1
  obtain ⟨b, hB, hAlt⟩ : ∃ b ∈ S, b = 274177 ∨ b = 137089 := by
    rcases hcomp with h | h
    · exact ⟨274177, (hS _).mpr ⟨c8, by decide, h⟩, Or.inl rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨c9, by decide, h⟩, Or.inr rfl⟩
  have hc := fifth_repeat hn hS hfloor h5 hseed haPos hsmall hr hL hB hAlt
  exact False.elim ((by decide : ¬ (5 : ℕ) ≤ 4) (hcard ▸ hc))
