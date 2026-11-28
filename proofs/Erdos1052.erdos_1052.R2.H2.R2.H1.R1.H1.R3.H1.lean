import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3
import Mathlib

namespace Dickson43447

private theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

end Dickson43447

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3.H1 := by
  classical
  intro c hc _hpow K
  let v : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let r : ℝ := (2 * c : ℝ) / (v : ℝ)
  let ℱ : Set (Finset ℕ) :=
    ⋃ k ∈ Set.Iio (K + 2),
      {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}
  have hℱ_fin : ℱ.Finite :=
    Set.Finite.biUnion (Set.finite_lt_nat (K + 2)) fun k _ =>
      Dickson43447.finite_finsets_prod_one_add_inv k r
  have hU_fin : (⋃ T ∈ ℱ, (T : Set ℕ)).Finite :=
    hℱ_fin.biUnion fun T _ => T.finite_toSet
  obtain ⟨A, hA⟩ := hU_fin.bddAbove
  refine ⟨A, ?_⟩
  intro a S b u ha _hcard4 hcardK _hsub hS heq
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2notc : 2 ∉ c.primeFactors := by
    intro h2c
    exact Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2c))
  have hcop : Nat.Coprime (2 ^ a) c := hc.coprime_two_left.pow_left a
  have h2a_pf : (2 ^ a).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp [b]
    rw [hcop.primeFactors_mul, h2a_pf, Finset.singleton_union]
  have hb_f2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => h2notc (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hc0⟩)),
      add_zero]
  have hb_fc : ∀ p ∈ c.primeFactors, b.factorization p = c.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2notc (h ▸ hp)
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
  have hu_eq : u = (1 + 2 ^ a) * v := by
    dsimp [u, v]
    rw [hb_pf, Finset.prod_insert h2notc, hb_f2]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hb_fc p hp]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have hv1 : 0 < v := Finset.prod_pos fun p _ => by positivity
    exact_mod_cast hv1
  have h2a_not_S : 2 ^ a ∉ S := fun hmem => (hS _ hmem).2 (dvd_mul_right _ _)
  let T : Finset ℕ := insert (2 ^ a) S
  have hT_mem : T ∈ ℱ := by
    simp only [ℱ, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq]
    refine ⟨S.card + 1, by omega, Finset.card_insert_of_notMem h2a_not_S, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · positivity
      · exact (hS q hqS).1.pos
    · rw [Finset.prod_insert h2a_not_S]
      have hprodS_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
        Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).1.pos
      have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      have hfacS : ∏ p ∈ S, (1 + (p : ℝ)⁻¹) = (∏ p ∈ S, (1 + (p : ℝ))) / (∏ p ∈ S, (p : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
        field_simp [hp0]
        ring
      have hfac2 : (1 : ℝ) + ((2 ^ a : ℕ) : ℝ)⁻¹ = (1 + ((2 ^ a : ℕ) : ℝ)) / ((2 ^ a : ℕ) : ℝ) := by
        field_simp [h2a_pos.ne']
        ring
      rw [hfac2, hfacS]
      have hcast : (((1 + 2 ^ a) * v * ∏ p ∈ S, (1 + p) : ℕ) : ℝ) =
          ((2 * (2 ^ a * c) * ∏ p ∈ S, p : ℕ) : ℝ) := by
        have hnat : (1 + 2 ^ a) * v * ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
          rw [← hu_eq]; exact heq
        exact_mod_cast hnat
      push_cast at hcast
      dsimp [r]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2a_pos.ne' hprodS_pos.ne') hv_pos.ne']
      push_cast
      linear_combination hcast
  have h2a_le : 2 ^ a ≤ A := hA (Set.mem_biUnion hT_mem (Finset.mem_insert_self _ _))
  exact le_trans (Nat.lt_two_pow_self.le) h2a_le
