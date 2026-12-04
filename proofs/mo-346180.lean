import OMAStatements.S_mo_346180

namespace OMA.P_mo_346180

open OMA.S_mo_346180 Set MvPolynomial
open scoped Pointwise

theorem solution : type_of% @OMA.S_mo_346180.main := by
  constructor
  · intro R _ I Q f hQ hprim g
    constructor
    · rintro ⟨n, hn⟩ J hJ hfJ
      have hmem : f ^ n * g ∈ J := by
        have hle : I ≤ J := hQ ▸ Finset.inf_le hJ
        exact hle hn
      have hpr := (hprim J hJ).2 hmem
      rcases hpr with hgJ | hfn_rad
      · exact hgJ
      · exfalso
        apply hfJ
        obtain ⟨k, hk⟩ := hfn_rad
        rw [← pow_mul] at hk
        refine Ideal.mem_radical_iff.mpr ⟨n * k, ?_⟩
        have hmem1 : f ^ (n * k) ∈ (f ^ (n * k)) • (⊤ : Ideal R) := by
          simpa using Submodule.smul_mem_pointwise_smul (1 : R) (f ^ (n * k)) (⊤ : Ideal R) trivial
        exact hk hmem1
    · intro hforall
      classical
      let Qrad : Finset (Ideal R) := Q.filter (fun J => f ∈ J.radical)
      have hex : ∀ J : Ideal R, ∃ m : ℕ, J ∈ Qrad → f ^ m ∈ J := by
        intro J
        by_cases hJ : J ∈ Qrad
        · obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (Finset.mem_filter.mp hJ).2
          exact ⟨m, fun _ => hm⟩
        · exact ⟨0, fun h => absurd h hJ⟩
      choose deg hdeg using hex
      let n : ℕ := Qrad.sup deg
      refine ⟨n, ?_⟩
      rw [← hQ]
      have hmem_inf : ∀ (S : Finset (Ideal R)) (x : R),
          (∀ J ∈ S, x ∈ J) → x ∈ S.inf id := by
        intro S x
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hS
          rw [Finset.inf_insert]
          exact ⟨hS a (Finset.mem_insert_self a S), ih fun J hJ => hS J (Finset.mem_insert_of_mem hJ)⟩
      refine hmem_inf Q (f ^ n * g) fun J hJ => ?_
      by_cases hf : f ∈ J.radical
      · have hJrad : J ∈ Qrad := Finset.mem_filter.mpr ⟨hJ, hf⟩
        have hle : deg J ≤ n := Finset.le_sup hJrad
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        rw [hk, pow_add, mul_assoc]
        exact J.mul_mem_right _ (hdeg J hJrad)
      · exact J.mul_mem_left (f ^ n) (hforall J hJ hf)
  · intro k σ _ _ _ I f
    let S : Set (σ → k) := zeroLocus k I \ {x | aeval x f = 0}
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx g ⟨n, hn⟩
      have hg_van : g ∈ vanishingIdeal k S := by
        intro y ⟨hyI, hyf⟩
        have h0 : aeval y (f ^ n * g) = 0 := hyI _ hn
        rw [map_mul, map_pow] at h0
        have hfne : aeval y f ≠ 0 := hyf
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hfne)
      exact hx g hg_van
    · intro hx h hh
      have hfh_van : f * h ∈ vanishingIdeal k (zeroLocus k I) := by
        intro y hyI
        rw [map_mul]
        by_cases hyf : aeval y f = 0
        · rw [hyf, zero_mul]
        · have hyS : y ∈ S := ⟨hyI, hyf⟩
          rw [hh y hyS, mul_zero]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hfh_van
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hfh_van
      rw [mul_pow] at hn
      have h0 : aeval x (h ^ n) = 0 := hx (h ^ n) ⟨n, hn⟩
      rw [map_pow] at h0
      exact eq_zero_of_pow_eq_zero h0

end OMA.P_mo_346180

theorem OMA.solution : type_of% @OMA.S_mo_346180.main :=
  OMA.P_mo_346180.solution
