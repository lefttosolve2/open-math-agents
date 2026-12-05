import OMAStatements.S_mo_245086

/-!
# Integral basis of a module-finite integral closure over a PID (proof of OMA.S_mo_245086.main)
-/

namespace OMA.Proof_mo_245086

open scoped BigOperators
open Polynomial

private lemma exists_common_denom {A K ι : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (s : Finset ι) (f : ι → K) :
    ∃ (D : A) (B : ι → A), D ≠ 0 ∧
      (∀ i ∈ s, algebraMap A K D * f i = algebraMap A K (B i)) ∧
      (∀ i ∈ s, f i = 0 ↔ B i = 0) := by
  classical
  have hrep : ∀ i : ι, ∃ a : A, ∃ b : nonZeroDivisors A, f i = IsLocalization.mk' K a b :=
    fun i => by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (f i)
      exact ⟨a, b, h.symm⟩
  choose num den hcoeff using hrep
  let D : A := ∏ i ∈ s, (den i : A)
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (den i).2
  let B : ι → A := fun i => num i * ∏ j ∈ s.erase i, (den j : A)
  refine ⟨D, B, hD_ne, ?_, ?_⟩
  · intro i hi
    rw [hcoeff i, IsFractionRing.mk'_eq_div]
    have hD_fac : D = (den i : A) * ∏ j ∈ s.erase i, (den j : A) :=
      (Finset.mul_prod_erase s (fun j => (den j : A)) hi).symm
    have hnz : algebraMap A K (den i : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den i).2
    rw [hD_fac]
    simp only [map_mul, B]
    field_simp [hnz]
  · intro i hi
    have hnz : (∏ j ∈ s.erase i, (den j : A)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => nonZeroDivisors.ne_zero (den j).2
    have h0 : f i = 0 ↔ num i = 0 := by
      rw [hcoeff i, IsFractionRing.mk'_eq_div, div_eq_zero_iff]
      have hden_ne : algebraMap A K (den i : A) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den i).2
      simp [hden_ne, map_eq_zero_iff _ (IsFractionRing.injective A K)]
    rw [h0]
    simp [B, mul_eq_zero, hnz]

private lemma exists_smul_mem_integralClosure
    {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] (x : L) :
    ∃ d : A, d ≠ 0 ∧ algebraMap A L d * x ∈ integralClosure A L := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  let n : ℕ := p.natDegree
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hn0
    rw [hp1] at hp_eval
    simp at hp_eval
  obtain ⟨D, B, hD_ne, hBk, _⟩ :=
    exists_common_denom (A := A) (K := K) (Finset.range n) p.coeff
  let tail : Polynomial A := ∑ k ∈ Finset.range n, C (B k * D ^ (n - 1 - k)) * X ^ k
  let q : Polynomial A := X ^ n + tail
  have htail_deg : tail.degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [tail, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.1 hk
    simp [show m ≠ k by omega]
  have hq_monic : q.Monic := Polynomial.monic_X_pow_add htail_deg
  have hq_eval : Polynomial.aeval (algebraMap A L D * x) q = 0 := by
    have hp_sum : Polynomial.eval₂ (algebraMap K L) x p =
        (∑ k ∈ Finset.range n, algebraMap K L (p.coeff k) * x ^ k) + x ^ n := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
      have hlc : p.coeff n = 1 := hp_monic.leadingCoeff
      simp [n, hlc]
    have hD_pow : algebraMap A L D ^ n * Polynomial.eval₂ (algebraMap K L) x p = 0 := by
      rw [hp_eval, mul_zero]
    rw [hp_sum, mul_add, Finset.mul_sum] at hD_pow
    have hsum_eq : ∑ k ∈ Finset.range n, algebraMap A L D ^ n * (algebraMap K L (p.coeff k) * x ^ k) =
        ∑ k ∈ Finset.range n, algebraMap A L (B k * D ^ (n - 1 - k)) * (algebraMap A L D * x) ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.1 hk
      have hsplit : n = 1 + (n - 1 - k) + k := by omega
      have hpow : algebraMap A L D ^ n =
          algebraMap A L D * algebraMap A L D ^ (n - 1 - k) * algebraMap A L D ^ k := by
        conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
      have hBkL : algebraMap A L D * algebraMap K L (p.coeff k) = algebraMap A L (B k) := by
        rw [IsScalarTower.algebraMap_apply A K L D, ← map_mul, hBk k hk,
          ← IsScalarTower.algebraMap_apply A K L (B k)]
      rw [hpow, mul_pow]
      calc
        algebraMap A L D * algebraMap A L D ^ (n - 1 - k) * algebraMap A L D ^ k *
            (algebraMap K L (p.coeff k) * x ^ k)
          = (algebraMap A L D * algebraMap K L (p.coeff k)) * algebraMap A L D ^ (n - 1 - k) *
              (algebraMap A L D ^ k * x ^ k) := by ring
        _ = algebraMap A L (B k) * algebraMap A L D ^ (n - 1 - k) *
              (algebraMap A L D ^ k * x ^ k) := by rw [hBkL]
        _ = algebraMap A L (B k * D ^ (n - 1 - k)) * (algebraMap A L D ^ k * x ^ k) := by
              simp [map_mul, map_pow]
    rw [hsum_eq, ← mul_pow] at hD_pow
    dsimp [q, tail]
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    simpa [map_mul, map_pow, add_comm] using hD_pow
  exact ⟨D, hD_ne, q, hq_monic, hq_eval⟩

lemma main_proof : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  let R := integralClosure A L
  have h_injAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have h_injAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (RingHom.injective (algebraMap K L)).comp h_injAK
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 h_injAL
  have : Module.IsTorsionFree A R :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)
  have : Module.Free A R := inferInstance
  let ι := Module.Free.ChooseBasisIndex A R
  let b : Module.Basis ι A R := Module.Free.chooseBasis A R
  let v : ι → L := fun i => (b i : L)
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨D, B, _, hBi, hzero⟩ :=
      exists_common_denom (A := A) (K := K) Finset.univ c
    have hsumL : (∑ i : ι, algebraMap A K (B i) • v i) = 0 := by
      have h0 : algebraMap A K D • (∑ i : ι, c i • v i) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, hBi i (Finset.mem_univ i)]
    have hsumR : (∑ i : ι, B i • b i) = 0 := by
      apply Subtype.ext
      change R.val (∑ i : ι, B i • b i) = 0
      rw [map_sum]
      simpa [v, map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply A K L] using hsumL
    have hB0 : ∀ i, B i = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent B hsumR
    intro i
    exact (hzero i (Finset.mem_univ i)).2 (hB0 i)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    obtain ⟨d, hd_ne, hmem⟩ := exists_smul_mem_integralClosure (A := A) (K := K) (L := L) x
    let y : R := ⟨algebraMap A L d * x, hmem⟩
    have hy : ∑ i : ι, b.repr y i • b i = y := b.sum_repr y
    have hyL : ∑ i : ι, algebraMap A L (b.repr y i) * v i = algebraMap A L d * x := by
      have := congrArg R.val hy
      rw [map_sum] at this
      simpa [y, v, map_smul, Algebra.smul_def] using this
    have hdK : algebraMap A K d ≠ 0 := fun h => hd_ne (h_injAK (by simpa using h))
    have hdL : algebraMap K L (algebraMap A K d) ≠ 0 :=
      fun h => hdK ((RingHom.injective (algebraMap K L)) (by simpa using h))
    have hdL' : algebraMap A L d ≠ 0 := by
      simpa [IsScalarTower.algebraMap_apply A K L d] using hdL
    have hx_eq : x = ∑ i : ι, (algebraMap A K (b.repr y i) / algebraMap A K d) • v i := by
      apply mul_left_cancel₀ hdL
      rw [← IsScalarTower.algebraMap_apply A K L d, ← hyL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_div₀, ← IsScalarTower.algebraMap_apply A K L (b.repr y i),
        ← IsScalarTower.algebraMap_apply A K L d]
      field_simp [hdL']
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bL : Module.Basis ι K L := Module.Basis.mk hv_li hv_span
  have hcard : Fintype.card ι = Module.finrank K L := (Module.finrank_eq_card_basis bL).symm
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩

end OMA.Proof_mo_245086

theorem OMA.solution : type_of% @OMA.S_mo_245086.main :=
  OMA.Proof_mo_245086.main_proof
