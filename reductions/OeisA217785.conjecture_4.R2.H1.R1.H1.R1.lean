import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1
import Mathlib

/-! Combine the two neighboring power congruences with a size obstruction.
For n+1 = m*p^s one of the coprime parts L divides m. Its order modulo p
divides gcd(m,p-1). If that gcd divides 2*d, then p divides L^d ± 1.
This rules out every partition when m^d+1 < p. In particular, when the
gcd is two, only a linear bound on p is needed. -/
namespace OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H1_R1
open Polynomial OeisA217785
open private series_coeff series_degree_le from OMAReductions.R_OeisA217785_conjecture_4_R2

/-- Prime degrees surviving the shifted Eisenstein and leading coefficient tests. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n.Prime → ¬ (n+2).Prime →
  (¬ ∃ m p s d : ℕ, 0 < m ∧ p.Prime ∧ 0 < s ∧ 0 < d ∧ n+1 = m*p^s ∧
    m.gcd (p-1) ∣ 2*d ∧ m^d+1 < p) →
  (∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
    ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
      (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e) →
  Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- Necessary arithmetic conditions on the leading coefficients in every
factorization into positive-degree integer polynomials. -/
def H2 : Prop := ∀ (n : ℕ) (a b : ℤ[X]), polyS n = a*b → 0 < a.natDegree → 0 < b.natDegree →
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
    ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
      (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e

/-- Translating by one gives the Eisenstein family. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → (n+2).Prime →
  Irreducible ((polyS n).map (Int.castRingHom ℚ))

section

private lemma noSmallPower {m p d L : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hg : m.gcd (p-1) ∣ 2*d) (hsize : m^d+1 < p)
    (hL : 3 ≤ L) (hle : L ≤ m) (hc : L.Coprime p) (he : (L : ZMod p)^m = 1) :
    False := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (L : ZMod p) ≠ 0 :=
    fun h => hp.coprime_iff_not_dvd.mp hc.symm ((ZMod.natCast_eq_zero_iff L p).mp h)
  have horder := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz))
  have hs := orderOf_dvd_iff_pow_eq_one.mp (horder.trans hg)
  rw [mul_comm, pow_mul] at hs
  have hbig : 1 < L^d := Nat.one_lt_pow hd.ne' (by omega)
  have hsmall : L^d+1 < p := lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.pow_le_pow_left hle d) 1) hsize
  have hf : ((L : ZMod p)^d-1)*((L : ZMod p)^d+1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hf with h | h
  · have heq : ((L^d : ℕ) : ZMod p) = (1 : ℕ) := by simpa using sub_eq_zero.mp h
    have hm := (ZMod.natCast_eq_natCast_iff' (L^d) 1 p).mp heq
    rw [Nat.mod_eq_of_lt (show L^d < p by omega), Nat.mod_eq_of_lt hp.one_lt] at hm
    omega
  · have hv : p ∣ L^d+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hsmall) hv

private lemma excludePartition {A B m p s d : ℕ} (hA : 3 ≤ A) (hB : 3 ≤ B)
    (hco : A.Coprime B) (hm : 0 < m) (hp : p.Prime) (hd : 0 < d)
    (hprod : A*B = m*p^s) (hg : m.gcd (p-1) ∣ 2*d) (hsize : m^d+1 < p)
    (hw : ∀ L : ℕ, (L=A ∨ L=B) → L.Coprime p → (L : ZMod p)^(m*p^s) = 1) :
    False := by
  letI : Fact p.Prime := ⟨hp⟩
  have impossible {L K : ℕ} (hL : 3 ≤ L) (hside : L=A ∨ L=B)
      (hprod' : L*K = m*p^s) (hnd : ¬p ∣ L) : False := by
    have hc := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hdiv : L ∣ m := (hc.pow_right s).dvd_of_dvd_mul_right (hprod' ▸ dvd_mul_right L K)
    have hpow := hw L hside hc
    rw [mul_comm m, pow_mul, ZMod.pow_card_pow] at hpow
    exact noSmallPower hp hd hg hsize hL (Nat.le_of_dvd hm hdiv) hc hpow
  by_cases h : p ∣ A
  · exact impossible hB (Or.inr rfl) ((mul_comm B A).trans hprod)
      (fun hb => hp.not_dvd_one (hco.gcd_eq_one ▸ Nat.dvd_gcd h hb))
  · exact impossible hA (Or.inl rfl) hprod h

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R2_H1_R1.H1 := by
  intro residual constraints shifted n hn hp
  by_cases hq : (n+2).Prime
  · exact shifted n hp.pos hq
  by_contra hir
  have hex : ¬ ∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
    rintro ⟨A, B, ha, hb, hab, hc, hw⟩
    refine hir (residual n hn hp hq ?_ ⟨A, B, ha, hb, hab, hc, hw⟩)
    rintro ⟨m, p, s, d, hm, hprime, hs, hd, he, hg, hsize⟩
    apply excludePartition ha hb hc hm hprime hd (hab.trans he) hg hsize
    intro L hL hcop
    have hdiv : p ∣ n+1 := he ▸ dvd_mul_of_dvd_right (dvd_pow_self p hs.ne') _
    have heven : Even (n+1) := (hp.odd_of_ne_two (by omega)).add_odd (by decide : Odd 1)
    rw [← he]
    exact (hw L _ p hL (Or.inl rfl) hdiv hcop).elim id (fun h => h.trans heven.neg_one_pow)
  apply hir
  let f := polyS n
  have hd : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [f] using series_degree_le ℤ n
    · have hc := series_coeff ℤ n n
      simp at hc
      rw [show f = polyS n by rfl, hc]
      positivity
  have hc : f.coeff 0 = 1 := by simpa [f] using series_coeff ℤ n 0
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => hp.pos.ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  exact hex ⟨_, _, constraints n a b hab ha hb⟩

end

end OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H1_R1
