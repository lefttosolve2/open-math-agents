import OMAStatements.S_mo_245086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  classical
  have hinjAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (RingHom.injective (algebraMap K L)).comp (IsFractionRing.injective A K)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinjAL
  have : Module.Free A (integralClosure A L) := inferInstance
  let b := Module.Free.chooseBasis A (integralClosure A L)
  have hli : LinearIndependent K (fun i => (b i : L)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨d, hmem⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) (s.image g)
    choose a ha using fun j (hj : j ∈ s) => hmem (g j) (Finset.mem_image_of_mem g hj)
    have hsum : ∑ j ∈ s, (if hj : j ∈ s then a j hj else 0) • b j = 0 := by
      apply Subtype.ext
      simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      have h1 : algebraMap A L (d : A) * (∑ j ∈ s, g j • (b j : L)) = 0 := by
        rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      convert h1 using 2 with j hj
      rw [dif_pos hj, Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A K L,
        IsScalarTower.algebraMap_apply A K L, ha j hj, Algebra.smul_def, map_mul, mul_assoc]
    have hzero :=
      (linearIndependent_iff'.mp b.linearIndependent) s
        (fun j => if hj : j ∈ s then a j hj else 0) hsum i hi
    rw [dif_pos hi] at hzero
    have ha' := ha i hi
    rw [hzero, map_zero, Algebra.smul_def] at ha'
    have hd0 : algebraMap A K (d : A) ≠ 0 := by
      rw [Ne, map_eq_zero_iff (algebraMap A K) (IsFractionRing.injective A K)]
      exact nonZeroDivisors.ne_zero d.2
    exact (mul_eq_zero.mp ha'.symm).resolve_left hd0
  have hsp : ⊤ ≤ Submodule.span K (Set.range (fun i => (b i : L))) := by
    intro x _
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    obtain ⟨d, hmem⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) (p.support.image p.coeff)
    choose a ha using
      fun k (hk : k ∈ p.support) => hmem (p.coeff k) (Finset.mem_image_of_mem p.coeff hk)
    let aa : ℕ → A := fun k => if hk : k ∈ p.support then a k hk else 0
    have haa : ∀ k, algebraMap A K (aa k) = algebraMap A K (d : A) * p.coeff k := by
      intro k
      by_cases hk : k ∈ p.support
      · simp only [aa, dif_pos hk]
        simpa [Algebra.smul_def] using ha k hk
      · simp only [aa, dif_neg hk, Polynomial.notMem_support_iff.mp hk, map_zero, mul_zero]
    let n := p.natDegree
    have hn_mem : n ∈ p.support := Polynomial.natDegree_mem_support_of_nonzero hp0
    have hsumL : ∑ k ∈ Finset.range (n + 1), algebraMap A L (aa k) * x ^ k = 0 := by
      have hp_eval : ∑ k ∈ Finset.range (n + 1), algebraMap K L (p.coeff k) * x ^ k = 0 := by
        rw [← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        symm
        refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)))
        · simp [Polynomial.notMem_support_iff.mp hk]
      have h1 : algebraMap A L (d : A) * ∑ k ∈ Finset.range (n + 1), algebraMap K L (p.coeff k) * x ^ k = 0 := by
        rw [hp_eval, mul_zero]
      rw [Finset.mul_sum] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L,
        haa k, map_mul, mul_assoc]
    have hcn0 : aa n ≠ 0 := by
      intro h0
      have := haa n
      rw [h0, map_zero] at this
      have hd0 : algebraMap A K (d : A) ≠ 0 := by
        rw [Ne, map_eq_zero_iff (algebraMap A K) (IsFractionRing.injective A K)]
        exact nonZeroDivisors.ne_zero d.2
      have hlc : p.coeff n = 0 := (mul_eq_zero.mp this.symm).resolve_left hd0
      exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hn_pos : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      rw [hn0, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hsumL
      exact hcn0 (hinjAL (by simpa [hn0] using hsumL))
    let c := aa n
    let q : Polynomial A :=
      Polynomial.X ^ n +
        ∑ k ∈ Finset.range n, Polynomial.C (aa k * c ^ (n - 1 - k)) * Polynomial.X ^ k
    have hq_monic : q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_le fun k hk => ?_).trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt hn_pos Nat.one_pos))
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
    have hq_eval : Polynomial.aeval (algebraMap A L c * x) q = 0 := by
      simp only [q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      have hpow : ∀ k ∈ Finset.range n,
          algebraMap A L (aa k) * algebraMap A L c ^ (n - 1 - k) * (algebraMap A L c * x) ^ k =
            algebraMap A L c ^ (n - 1) * (algebraMap A L (aa k) * x ^ k) := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        rw [mul_pow]
        have hexp : n - 1 - k + k = n - 1 := by omega
        calc algebraMap A L (aa k) * algebraMap A L c ^ (n - 1 - k) * (algebraMap A L c ^ k * x ^ k)
            = algebraMap A L (aa k) * (algebraMap A L c ^ (n - 1 - k) * algebraMap A L c ^ k) * x ^ k := by ring
          _ = algebraMap A L (aa k) * algebraMap A L c ^ (n - 1) * x ^ k := by
              rw [← pow_add, hexp]
          _ = algebraMap A L c ^ (n - 1) * (algebraMap A L (aa k) * x ^ k) := by ring
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
      have hlead : (algebraMap A L c * x) ^ n =
          algebraMap A L c ^ (n - 1) * (algebraMap A L c * x ^ n) := by
        rw [mul_pow]
        have hexp : n - 1 + 1 = n := by omega
        calc algebraMap A L c ^ n * x ^ n
            = algebraMap A L c ^ (n - 1 + 1) * x ^ n := by rw [hexp]
          _ = algebraMap A L c ^ (n - 1) * algebraMap A L c * x ^ n := by rw [pow_succ]
          _ = algebraMap A L c ^ (n - 1) * (algebraMap A L c * x ^ n) := by ring
      rw [hlead, ← mul_add, add_comm]
      rw [show (∑ k ∈ Finset.range n, algebraMap A L (aa k) * x ^ k) + algebraMap A L c * x ^ n =
          ∑ k ∈ Finset.range (n + 1), algebraMap A L (aa k) * x ^ k from
        (Finset.sum_range_succ (fun k => algebraMap A L (aa k) * x ^ k) n).symm]
      rw [hsumL, mul_zero]
    have hint : IsIntegral A (algebraMap A L c * x) := ⟨q, hq_monic, hq_eval⟩
    let y : integralClosure A L := ⟨algebraMap A L c * x, hint⟩
    have hy_L : algebraMap A L c * x = ∑ i, (b.repr y i) • (b i : L) := by
      have h := congrArg Subtype.val (b.sum_repr y)
      simp only [y, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
      exact h.symm
    have hcK : algebraMap A K c ≠ 0 := by
      rw [Ne, map_eq_zero_iff (algebraMap A K) (IsFractionRing.injective A K)]
      exact hcn0
    have hcL : algebraMap K L (algebraMap A K c) ≠ 0 := by
      rw [← IsScalarTower.algebraMap_apply A K L, Ne, map_eq_zero_iff (algebraMap A L) hinjAL]
      exact hcn0
    have hx : x = ∑ i, (algebraMap A K (b.repr y i) / algebraMap A K c) • (b i : L) := by
      apply mul_left_cancel₀ hcL
      rw [Finset.mul_sum]
      rw [IsScalarTower.algebraMap_apply A K L] at hy_L
      rw [hy_L]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A K L (b.repr y i),
        ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcK]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis _ K L := Module.Basis.mk hli hsp
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A (integralClosure A L)) = Module.finrank K L :=
    (Module.finrank_eq_card_basis bK).symm
  exact ⟨b.reindex ((Fintype.equivFin _).trans (finCongr hcard))⟩
