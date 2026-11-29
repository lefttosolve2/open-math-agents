import OMAStatements.S_oeis_a275148
import Mathlib

namespace OMA.S_oeis_a275148

private lemma poly_natDegree (n : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.C (n : ℤ)).natDegree = 2 := by
  have h1 : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have h2 : (Polynomial.C (n : ℤ)).natDegree = 0 := Polynomial.natDegree_C _
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private lemma poly_leadingCoeff (n : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.C (n : ℤ)).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, poly_natDegree]
  simp [Polynomial.coeff_X_pow]

private lemma poly_irreducible (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (n : ℤ)) := by
  set f : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C (n : ℤ)
  have hf_deg : f.natDegree = 2 := poly_natDegree n
  have hf_lc : f.leadingCoeff = 1 := poly_leadingCoeff n
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0] at hf_lc
    simp at hf_lc
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      exact hf_ne hab
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      exact hf_ne hab
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hf_deg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hf_lc]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      have hu : IsUnit (a.coeff 0) := by
        have h1 : a.leadingCoeff = a.coeff 0 := by rw [Polynomial.leadingCoeff, ha0]
        rw [h1] at hlc
        exact isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
      exact hu.map Polynomial.C
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        have hu : IsUnit (b.coeff 0) := by
          have h1 : b.leadingCoeff = b.coeff 0 := by rw [Polynomial.leadingCoeff, hb0]
          rw [h1, mul_comm] at hlc
          exact isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
        exact hu.map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hsq : a.coeff 1 * a.coeff 1 = 1 := by
          have h1 : a.leadingCoeff = a.coeff 1 := by rw [Polynomial.leadingCoeff, ha1]
          rw [h1] at hlc
          have hpm : a.coeff 1 = 1 ∨ a.coeff 1 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc |>.imp And.left And.left
          rcases hpm with h | h <;> rw [h] <;> norm_num
        let r : ℤ := -(a.coeff 1 * a.coeff 0)
        have ha_eval : a.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, ha1]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, mul_one, pow_one]
          have : a.coeff 1 * r = -(a.coeff 1 * a.coeff 1) * a.coeff 0 := by
            dsimp [r]; ring
          rw [this, hsq]
          ring
        have hf_eval : f.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
        have hf_pos : 0 < f.eval r := by
          simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          nlinarith
        omega

private lemma exists_composite_block (K : ℕ) :
    ∃ n M : ℕ, 1 ≤ M ∧ ∀ k : ℕ, 1 ≤ k → k ≤ K → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ (n + k ^ 2) := by
  induction K with
  | zero =>
    exact ⟨0, 1, le_rfl, fun k hk1 hk0 => by omega⟩
  | succ K ih =>
    rcases ih with ⟨n, M, hM, hK⟩
    rcases Nat.exists_infinite_primes (M + 1) with ⟨q, hq_ge, hq_prime⟩
    have hcop : Nat.Coprime M q := by
      rw [Nat.coprime_comm]
      exact hq_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    haveI : Fact q.Prime := ⟨hq_prime⟩
    have hM_ne : (M : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ M := (ZMod.natCast_eq_zero_iff M q).mp h0
      exact hq_prime.coprime_iff_not_dvd.mp hcop.symm hdvd
    let t : ℕ := (-((n + (K + 1) ^ 2 : ℕ) : ZMod q) * (M : ZMod q)⁻¹).val
    refine ⟨n + t * M, M * q, ?_, ?_⟩
    · have := hq_prime.two_le; nlinarith
    · intro k hk1 hkK
      by_cases hlt : k ≤ K
      · rcases hK k hk1 hlt with ⟨p, hp, hpM, hpn⟩
        refine ⟨p, hp, dvd_mul_of_dvd_left hpM q, ?_⟩
        have hrew : n + t * M + k ^ 2 = (n + k ^ 2) + t * M := by ring
        rw [hrew]
        exact dvd_add hpn (dvd_mul_of_dvd_right hpM t)
      · have hkeq : k = K + 1 := by omega
        subst hkeq
        refine ⟨q, hq_prime, dvd_mul_left q M, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        have ht_cast : (t : ZMod q) = -((n : ZMod q) + ((K : ZMod q) + 1) ^ 2) * (M : ZMod q)⁻¹ := by
          dsimp [t]
          rw [ZMod.natCast_zmod_val]
          push_cast
          ring
        rw [ht_cast]
        have hinv : (M : ZMod q)⁻¹ * (M : ZMod q) = 1 := inv_mul_cancel₀ hM_ne
        calc
          (n : ZMod q) + -((n : ZMod q) + ((K : ZMod q) + 1) ^ 2) * (M : ZMod q)⁻¹ * (M : ZMod q) +
              ((K : ZMod q) + 1) ^ 2
            = (n : ZMod q) + -((n : ZMod q) + ((K : ZMod q) + 1) ^ 2) * ((M : ZMod q)⁻¹ * (M : ZMod q)) +
              ((K : ZMod q) + 1) ^ 2 := by ring
          _ = 0 := by rw [hinv]; ring

end OMA.S_oeis_a275148

theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := by
  intro hB
  have hEx : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime := by
    intro n hn
    set f : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C (n : ℤ)
    have hInf : Set.Infinite {x : ℕ | Prime (f.eval (x : ℤ))} := by
      refine hB f (OMA.S_oeis_a275148.poly_irreducible n hn) ?_ ?_
      · rw [OMA.S_oeis_a275148.poly_leadingCoeff]; norm_num
      · intro p hp
        by_cases hpn : (p : ℤ) ∣ (n : ℤ)
        · refine ⟨1, ?_⟩
          simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, one_pow]
          intro hdvd
          have h1 : (p : ℤ) ∣ 1 := by
            have := dvd_sub hdvd hpn
            simpa using this
          have h1n : p ∣ 1 := Int.ofNat_dvd.mp h1
          exact hp.not_dvd_one h1n
        · refine ⟨0, ?_⟩
          simpa [f] using hpn
    rcases hInf.exists_gt 0 with ⟨k, hk_mem, hk_pos⟩
    refine ⟨k, hk_pos, ?_⟩
    have hev : f.eval (k : ℤ) = ((n + k ^ 2 : ℕ) : ℤ) := by
      simp [f]
      ring
    have hprimeZ : Prime ((n + k ^ 2 : ℕ) : ℤ) := by
      simpa [hev] using hk_mem
    exact Int.prime_iff_natAbs_prime.mp hprimeZ
  refine ⟨hEx, ?_⟩
  have hUnb : ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧ K < OMA.S_oeis_a275148.A085099 n := by
    intro K
    rcases OMA.S_oeis_a275148.exists_composite_block K with ⟨n0, M, hM, hK⟩
    refine ⟨n0 + M, by omega, ?_⟩
    have hne : {k : ℕ | 1 ≤ k ∧ (n0 + M + k ^ 2).Prime}.Nonempty := hEx (n0 + M) (by omega)
    have hmem : OMA.S_oeis_a275148.A085099 (n0 + M) ∈ {k : ℕ | 1 ≤ k ∧ (n0 + M + k ^ 2).Prime} :=
      Nat.sInf_mem hne
    rcases hmem with ⟨hk1, hk_prime⟩
    by_contra hle
    push_neg at hle
    rcases hK (OMA.S_oeis_a275148.A085099 (n0 + M)) hk1 hle with ⟨p, hp, hpM, hpn⟩
    have hp_dvd : p ∣ n0 + M + (OMA.S_oeis_a275148.A085099 (n0 + M)) ^ 2 := by
      have hrew : n0 + M + (OMA.S_oeis_a275148.A085099 (n0 + M)) ^ 2 =
          (n0 + (OMA.S_oeis_a275148.A085099 (n0 + M)) ^ 2) + M := by ring
      rw [hrew]
      exact dvd_add hpn hpM
    have hp_le_M : p ≤ M := Nat.le_of_dvd (by omega) hpM
    have hp_lt : p < n0 + M + (OMA.S_oeis_a275148.A085099 (n0 + M)) ^ 2 := by nlinarith
    rcases hk_prime.eq_one_or_self_of_dvd p hp_dvd with h1 | hself
    · exact hp.ne_one h1
    · omega
  rw [Set.infinite_iff_exists_gt]
  intro B
  classical
  let M0 : ℕ := (Finset.Icc 1 B).sup OMA.S_oeis_a275148.A085099
  have hex : ∃ m : ℕ, 1 ≤ m ∧ M0 < OMA.S_oeis_a275148.A085099 m := hUnb M0
  let m : ℕ := Nat.find hex
  have hm_spec : 1 ≤ m ∧ M0 < OMA.S_oeis_a275148.A085099 m := Nat.find_spec hex
  refine ⟨m, ⟨hm_spec.1, ?_⟩, ?_⟩
  · intro j hj1 hjm
    have hnot : ¬ (1 ≤ j ∧ M0 < OMA.S_oeis_a275148.A085099 j) := Nat.find_min hex hjm
    have hj_le : OMA.S_oeis_a275148.A085099 j ≤ M0 := by
      by_contra hgt
      push_neg at hgt
      exact hnot ⟨hj1, hgt⟩
    exact lt_of_le_of_lt hj_le hm_spec.2
  · by_contra hm_le
    push_neg at hm_le
    have hmem : m ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hm_spec.1, hm_le⟩
    have hle : OMA.S_oeis_a275148.A085099 m ≤ M0 :=
      Finset.le_sup (f := OMA.S_oeis_a275148.A085099) hmem
    omega
