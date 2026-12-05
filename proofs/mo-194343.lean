import OMAStatements.S_mo_194343
import Mathlib

/-!
# Proof of `OMA.S_mo_194343.main`

We prove both parts of `OMA.S_mo_194343.main`:
1. For any prime `l`, `Occurs z l ↔ l ∣ normProduct z`:
   * Forward (`→`): If a nonzero subset sum `α = rootSum z I` lies in a prime `P` over `l`,
     then `α` divides `Algebra.norm ℤ α` in `𝓞 K` (via `M * M.adjugate = M.det • 1` on a
     `ℤ`-basis of `𝓞 K`), so `l ∣ Algebra.norm ℤ α`, and hence `l ∣ normProduct z`.
   * Backward (`←`): If `l ∣ normProduct z`, then `l ∣ (Algebra.norm ℤ (rootSum z I)).natAbs`
     for some nonzero `α = rootSum z I`. Any relation `1 = u * α + l * v` would force
     `Algebra.norm ℤ (u * α) ≡ Algebra.norm ℤ (1 - l * v) ≡ 1 (mod l)`, impossible. Thus
     `Ideal.span {α, (l : 𝓞 K)} ≠ ⊤`, which extends to a maximal (hence prime) ideal `P`
     over `(l : ℤ)` containing `α`.
2. `¬ Occurs z p`: If `α = rootSum z I ≠ 0` lies in a prime `P` over `(p : ℤ)`, then in
   `𝓞 K ⧸ P` (where `p = 0`), `(z - 1) ^ p = z ^ p - 1 = 0`, so `z ≡ 1 (mod P)` and
   `rootSum z I ≡ I.card (mod P)`. Thus `p ∣ I.card`, contradicting `1 ≤ I.card ≤ p - 1`.
-/

namespace OMA.P_mo_194343

open scoped NumberField

private lemma leftMulMatrix_mulVec_equivFun {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ (𝓞 K))
    (α : 𝓞 K) (v : ι → ℤ) :
    (Algebra.leftMulMatrix b α).mulVec v = b.equivFun (α * b.equivFun.symm v) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsum : α * b.equivFun.symm v = ∑ j : ι, v j • (α * b j) := by
    rw [Module.Basis.equivFun_symm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]
  rw [hsum, map_sum]
  simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
    Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (b.repr (α * b j)) i * v j = v j * (b.repr (α * b j)) i
  ring

private lemma matrix_mul_adjugate_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) :
    M.mulVec (M.adjugate.mulVec v) = M.det • v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma dvd_norm_with_basis {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ (𝓞 K))
    (α : 𝓞 K) : ∃ y : 𝓞 K, α * y = (Algebra.norm ℤ α : 𝓞 K) := by
  have hdet : Algebra.norm ℤ α = (Algebra.leftMulMatrix b α).det :=
    Algebra.norm_eq_matrix_det b α
  refine ⟨b.equivFun.symm ((Algebra.leftMulMatrix b α).adjugate.mulVec (b.equivFun (1 : 𝓞 K))), ?_⟩
  apply b.equivFun.injective
  rw [← leftMulMatrix_mulVec_equivFun, matrix_mul_adjugate_mulVec,
    ← hdet, ← map_zsmul, zsmul_eq_mul, mul_one]

private lemma dvd_norm_in_ringOfIntegers {K : Type} [Field K] [NumberField K] (α : 𝓞 K) :
    ∃ y : 𝓞 K, α * y = (Algebra.norm ℤ α : 𝓞 K) := by
  classical
  exact dvd_norm_with_basis (Module.Free.chooseBasis ℤ (𝓞 K)) α

private lemma norm_one_sub_nat_mul_mod_with_basis {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ (𝓞 K))
    (l : ℕ) (v : 𝓞 K) :
    ((Algebra.norm ℤ (1 - (l : 𝓞 K) * v) : ℤ) : ZMod l) = 1 := by
  rw [Algebra.norm_eq_matrix_det b (1 - (l : 𝓞 K) * v)]
  let q : ℤ →+* ZMod l := Int.castRingHom (ZMod l)
  change q (Algebra.leftMulMatrix b (1 - (l : 𝓞 K) * v)).det = 1
  rw [RingHom.map_det]
  have hmat : q.mapMatrix (Algebra.leftMulMatrix b (1 - (l : 𝓞 K) * v)) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    change q (b.repr ((1 - (l : 𝓞 K) * v) * b j) i) = (1 : Matrix _ _ (ZMod l)) i j
    have hmul : (1 - (l : 𝓞 K) * v) * b j = b j - (l : ℤ) • (v * b j) := by
      rw [sub_mul, one_mul, mul_assoc, zsmul_eq_mul, Int.cast_natCast]
    rw [hmul, map_sub, map_zsmul]
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self]
    rw [map_sub, map_mul]
    have hl0 : q (l : ℤ) = 0 := by simp [q]
    rw [hl0, zero_mul, sub_zero]
    by_cases hij : i = j
    · subst hij
      simp [q, Finsupp.single_eq_same]
    · simp [q, hij, Finsupp.single_eq_of_ne]
  rw [hmat, Matrix.det_one]

private lemma norm_one_sub_nat_mul_mod {K : Type} [Field K] [NumberField K]
    (l : ℕ) (v : 𝓞 K) :
    ((Algebra.norm ℤ (1 - (l : 𝓞 K) * v) : ℤ) : ZMod l) = 1 := by
  classical
  exact norm_one_sub_nat_mul_mod_with_basis (Module.Free.chooseBasis ℤ (𝓞 K)) l v

private lemma not_occurs_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (K : Type) [Field K] [NumberField K] (z : 𝓞 K) (hz : IsPrimitiveRoot z p) :
    ¬ OMA.S_mo_194343.Occurs (p := p) z p := by
  rintro ⟨I, hI_ne, P, hP_prime, hP_under, hI_mem⟩
  let q : 𝓞 K →+* (𝓞 K ⧸ P) := Ideal.Quotient.mk P
  have hp_mem_P : ((p : ℤ) : 𝓞 K) ∈ P := by
    have hmem : (p : ℤ) ∈ P.under ℤ := by
      rw [hP_under]
      exact Ideal.subset_span (Set.mem_singleton (p : ℤ))
    simpa [Ideal.mem_comap] using hmem
  have hp_quot : (p : 𝓞 K ⧸ P) = 0 := by
    have h0 : q ((p : ℤ) : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem_P
    simpa [q] using h0
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hpow_sub : (q (z - 1)) ^ p = 0 := by
    rw [map_sub, map_one, sub_eq_add_neg, add_pow]
    have hsplit :
        (∑ m ∈ Finset.range (p + 1), (q z) ^ m * (-1 : 𝓞 K ⧸ P) ^ (p - m) * ↑(p.choose m)) =
          ((q z) ^ 0 * (-1 : 𝓞 K ⧸ P) ^ (p - 0) * ↑(p.choose 0) +
            ∑ m ∈ Finset.Ico 1 p, (q z) ^ m * (-1 : 𝓞 K ⧸ P) ^ (p - m) * ↑(p.choose m)) +
            (q z) ^ p * (-1 : 𝓞 K ⧸ P) ^ (p - p) * ↑(p.choose p) := by
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    rw [hsplit]
    have hmid :
        (∑ m ∈ Finset.Ico 1 p, (q z) ^ m * (-1 : 𝓞 K ⧸ P) ^ (p - m) * ↑(p.choose m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      obtain ⟨k, hk⟩ := hp.dvd_choose_self (by omega) hm.2
      rw [hk, Nat.cast_mul, hp_quot, zero_mul, mul_zero]
    rw [hmid, add_zero]
    have hqz : (q z) ^ p = 1 := by
      rw [← map_pow, hz.pow_eq_one, map_one]
    have hneg1 : (-1 : 𝓞 K ⧸ P) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp_odd)
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, one_mul, hqz, hneg1]
    ring
  let : IsDomain (𝓞 K ⧸ P) := Ideal.Quotient.isDomain P
  have hqz_sub : q (z - 1) = 0 := by
    have hpow_nil : ∀ n : ℕ, (q (z - 1)) ^ n = 0 → q (z - 1) = 0 := by
      intro n hn
      induction n with
      | zero => simp at hn
      | succ n ih =>
        rw [pow_succ, mul_eq_zero] at hn
        exact hn.elim ih id
    exact hpow_nil p hpow_sub
  have hqz : q z = 1 := sub_eq_zero.mp (by simpa [map_sub, map_one] using hqz_sub)
  have hq_sum : q (OMA.S_mo_194343.rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
    dsimp [OMA.S_mo_194343.rootSum]
    rw [map_sum]
    simp only [map_pow, hqz, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hzero : q (OMA.S_mo_194343.rootSum z I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
  have hcard_mem_P : ((I.card : ℤ) : 𝓞 K) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hcard_q : q ((I.card : ℤ) : 𝓞 K) = (I.card : 𝓞 K ⧸ P) := by simp [q]
    rw [hcard_q, ← hq_sum, hzero]
  have hcard_dvd : p ∣ I.card := by
    have hmem_Z : (I.card : ℤ) ∈ P.under ℤ := by
      simpa [Ideal.mem_comap] using hcard_mem_P
    rw [hP_under, Ideal.mem_span_singleton] at hmem_Z
    exact Int.natCast_dvd_natCast.mp hmem_Z
  have hI_nonempty : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hI_ne
    simp [OMA.S_mo_194343.rootSum, h0]
  have hI_pos : 0 < I.card := hI_nonempty.card_pos
  have hI_le : I.card ≤ p - 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  exact Nat.not_dvd_of_pos_of_lt hI_pos (by omega) hcard_dvd

private lemma solution_aux : type_of% @OMA.S_mo_194343.main := by
  classical
  intro p hp hp3 K _ _ _ z hz
  refine ⟨?_, not_occurs_p p hp hp3 K z hz⟩
  intro l hl
  constructor
  · rintro ⟨I, hI_ne, P, hP_prime, hP_under, hI_mem⟩
    obtain ⟨y, hy⟩ := dvd_norm_in_ringOfIntegers (OMA.S_mo_194343.rootSum z I)
    have hnorm_mem_P : (Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I) : 𝓞 K) ∈ P := by
      rw [← hy]
      exact P.mul_mem_right y hI_mem
    have hnorm_mem_Z : Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I) ∈ P.under ℤ := by
      simpa [Ideal.mem_comap] using hnorm_mem_P
    rw [hP_under, Ideal.mem_span_singleton] at hnorm_mem_Z
    have hdvd_I : l ∣ (Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I)).natAbs := by
      exact Int.natCast_dvd.mp hnorm_mem_Z
    dsimp [OMA.S_mo_194343.normProduct]
    refine dvd_trans hdvd_I (Finset.dvd_prod_of_mem _ ?_)
    simp [hI_ne]
  · intro hl_prod
    dsimp [OMA.S_mo_194343.normProduct] at hl_prod
    obtain ⟨I, hI_filter, hl_I⟩ := (hl.prime.dvd_finsetProd_iff _).mp hl_prod
    rw [Finset.mem_filter] at hI_filter
    have hI_ne : OMA.S_mo_194343.rootSum z I ≠ 0 := hI_filter.2
    let α : 𝓞 K := OMA.S_mo_194343.rootSum z I
    have hl_Z : (l : ℤ) ∣ Algebra.norm ℤ α := Int.natCast_dvd.mpr hl_I
    let J : Ideal (𝓞 K) := Ideal.span ({α, (l : 𝓞 K)} : Set (𝓞 K))
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : 𝓞 K) ∈ J := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_pair] at h1
      rcases h1 with ⟨u, v, huv⟩
      have h_eq : u * α = 1 - (l : 𝓞 K) * v := by
        calc
          u * α = 1 - v * (l : 𝓞 K) := eq_sub_of_add_eq huv
          _ = 1 - (l : 𝓞 K) * v := by rw [mul_comm v (l : 𝓞 K)]
      have hnorm_eq :
          Algebra.norm ℤ u * Algebra.norm ℤ α = Algebra.norm ℤ (1 - (l : 𝓞 K) * v) := by
        rw [← map_mul, h_eq]
      have hmod := congrArg (Int.cast : ℤ → ZMod l) hnorm_eq
      rw [Int.cast_mul, norm_one_sub_nat_mul_mod l v] at hmod
      have hl0 : ((Algebra.norm ℤ α : ℤ) : ZMod l) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hl_Z
      rw [hl0, mul_zero] at hmod
      let : Fact l.Prime := ⟨hl⟩
      exact zero_ne_one hmod
    obtain ⟨P, hP_max, hJP⟩ := Ideal.exists_le_maximal J hJ_ne_top
    have hP_prime : P.IsPrime := hP_max.isPrime
    have hα_mem : α ∈ P := hJP (Ideal.subset_span (Set.mem_insert α _))
    have hl_mem_P : (l : 𝓞 K) ∈ P := hJP (Ideal.subset_span (Set.mem_insert_of_mem α (Set.mem_singleton _)))
    have hspan_le : Ideal.span ({(l : ℤ)} : Set ℤ) ≤ P.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [Ideal.mem_comap] using hl_mem_P
    have hmax_l : (Ideal.span ({(l : ℤ)} : Set ℤ)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hl).irreducible
    have hunder_ne_top : P.under ℤ ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      intro h1
      have h1P : (1 : 𝓞 K) ∈ P := by simpa [Ideal.mem_comap] using h1
      exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
    have hunder_eq : P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) :=
      (hmax_l.eq_of_le hunder_ne_top hspan_le).symm
    exact ⟨I, hI_ne, P, hP_prime, hunder_eq, hα_mem⟩

end OMA.P_mo_194343

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := OMA.P_mo_194343.solution_aux
