import OMAReductions.R_Erdos687_erdos_687_parts_iii_R6

-- Proof of Erdos687.erdos_687.parts.iii.R6.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos687.erdos_687.parts.iii.R6.H1`

Establishes the exact Chinese Remainder Theorem equivalence between prime-residue interval
coverings (`Green46.IsCoveredByResidues x y`) and consecutive non-coprime runs modulo
`primorial x`:
`Green46.IsCoveredByResidues x y ↔ ∃ M < primorial x, ∀ m ∈ Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)`.
-/

namespace OMA.P_Erdos687_erdos_687_parts_iii_R6_H1

open Finset

lemma forward (x y : ℕ) (h : Green46.IsCoveredByResidues x y) :
    ∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x) := by
  obtain ⟨a, ha⟩ := h
  let t : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ p ∈ t, (fun p : ℕ ↦ p) p ≠ 0 :=
    fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq hpq =>
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  let M := Nat.chineseRemainderOfFinset (fun p ↦ p - a p % p) (fun p ↦ p) t hs pp
  have hM_lt : (M : ℕ) < primorial x := by
    simpa [primorial, t] using Nat.chineseRemainderOfFinset_lt_prod (fun p ↦ p - a p % p)
      (fun p ↦ p) hs pp
  refine ⟨(M : ℕ), hM_lt, fun m hm hcop => ?_⟩
  obtain ⟨p, hpx, hp, hpm⟩ := ha m hm
  have hpt : p ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpx), hp⟩
  have hMp : (M : ℕ) ≡ p - a p % p [MOD p] := M.2 p hpt
  have hsum : (M : ℕ) + m ≡ (p - a p % p) + a p % p [MOD p] :=
    hMp.add (hpm.trans (Nat.mod_modEq (a p) p).symm)
  have hmod_le : a p % p ≤ p := (Nat.mod_lt (a p) hp.pos).le
  rw [Nat.sub_add_cancel hmod_le] at hsum
  have hdvd_sum : p ∣ (M : ℕ) + m := by
    have h0 : (M : ℕ) + m ≡ 0 [MOD p] := hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact Nat.modEq_zero_iff_dvd.mp h0
  have hdvd_prim : p ∣ primorial x := hp.dvd_primorial_iff.mpr hpx
  have hdvd_gcd : p ∣ Nat.gcd ((M : ℕ) + m) (primorial x) := Nat.dvd_gcd hdvd_sum hdvd_prim
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact hp.not_dvd_one hdvd_gcd

lemma backward (x y : ℕ)
    (h : ∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)) :
    Green46.IsCoveredByResidues x y := by
  obtain ⟨M, _, hM⟩ := h
  refine ⟨fun p => p - M % p, fun m hm => ?_⟩
  have hnc : ¬ Nat.Coprime (M + m) (primorial x) := hM m hm
  set g := Nat.gcd (M + m) (primorial x)
  have hg_ne1 : g ≠ 1 := hnc
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (primorial_pos x)
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg_ne1
  have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
  have hp_dvd_sum : p ∣ M + m := hp_dvd_g.trans (Nat.gcd_dvd_left _ _)
  have hp_dvd_prim : p ∣ primorial x := hp_dvd_g.trans (Nat.gcd_dvd_right _ _)
  have hpx : p ≤ x := hp.dvd_primorial_iff.mp hp_dvd_prim
  refine ⟨p, hpx, hp, ?_⟩
  change m % p = (p - M % p) % p
  have hmod_sum : (M + m) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_sum
  have hMp : M % p < p := Nat.mod_lt M hp.pos
  have hmp : m % p < p := Nat.mod_lt m hp.pos
  have hadd : (M % p + m % p) % p = 0 := by
    rw [← Nat.add_mod]
    exact hmod_sum
  by_cases hM0 : M % p = 0
  · rw [hM0, Nat.sub_zero, Nat.mod_self]
    rw [hM0, zero_add, Nat.mod_eq_of_lt hmp] at hadd
    exact hadd
  · have hlt : p - M % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum_eq : M % p + m % p = p := by
      have hpos : 0 < M % p + m % p := by omega
      have hlt2 : M % p + m % p < 2 * p := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      exact hk
    omega

end OMA.P_Erdos687_erdos_687_parts_iii_R6_H1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R6.H1 := by
  intro x y
  exact ⟨OMA.P_Erdos687_erdos_687_parts_iii_R6_H1.forward x y,
    OMA.P_Erdos687_erdos_687_parts_iii_R6_H1.backward x y⟩
