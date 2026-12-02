import OMAStatements.S_mo_400701
import Mathlib

namespace OMA.S_mo_400701

theorem w_main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (d : ℕ), 0 < d →
    IsGreatest
      (Set.range fun b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F =>
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i => b i ^ d)))
      (Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun x : F => x ^ d))) := by
  intro p _ F _ _ _ d hd
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  constructor
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    let ζ : F := (g : F)
    have hpow : ∀ x : F, x = 0 ∨ ∃ k : ℕ, x = ζ ^ k := by
      intro x
      by_cases hx : x = 0
      · left; exact hx
      · right
        obtain ⟨m, hm⟩ := hg (Units.mk0 x hx)
        have hord : 0 < orderOf g := orderOf_pos g
        have hmod_nn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by positivity)
        refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
        have hz : g ^ ((m % (orderOf g : ℤ)).toNat : ℕ) = Units.mk0 x hx := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, zpow_mod_orderOf]
          exact hm
        have := congrArg (fun u : Fˣ => (u : F)) hz
        simpa [ζ] using this.symm
    have hbasis : ∃ b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F,
        ∀ i : Fin (Module.finrank (ZMod p) F), b i = ζ ^ (i : ℕ) := by
      let E : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) {ζ}
      have hEtop : E = ⊤ := by
        rw [eq_top_iff]
        intro x _
        rcases hpow x with rfl | ⟨k, rfl⟩
        · exact E.zero_mem
        · exact pow_mem (IntermediateField.subset_adjoin (ZMod p) {ζ} (Set.mem_singleton ζ)) k
      let pbE : PowerBasis (ZMod p) E :=
        IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral ζ)
      let eEF : E ≃ₐ[ZMod p] F :=
        (IntermediateField.equivOfEq hEtop).trans IntermediateField.topEquiv
      let pbF : PowerBasis (ZMod p) F := pbE.map eEF
      have hgen : pbF.gen = ζ := by
        simp [pbF, pbE, eEF, IntermediateField.adjoin.powerBasis_gen]
      refine ⟨pbF.basis.reindex (finCongr pbF.finrank.symm), ?_⟩
      intro i
      simp [hgen]
    obtain ⟨b, hb_apply⟩ := hbasis
    refine ⟨b, ?_⟩
    have hspan : Submodule.span (ZMod p) (Set.range fun i => b i ^ d) =
        Submodule.span (ZMod p) (Set.range fun x : F => x ^ d) := by
      apply le_antisymm
      · apply Submodule.span_mono
        rintro y ⟨i, rfl⟩
        exact ⟨b i, rfl⟩
      · rw [Submodule.span_le]
        rintro y ⟨x, rfl⟩
        dsimp only
        rcases hpow x with rfl | ⟨k, rfl⟩
        · rw [zero_pow hd.ne']
          exact Submodule.zero_mem _
        · let γ : F := ζ ^ d
          have hxd : (ζ ^ k) ^ d = γ ^ k := by
            dsimp [γ]
            rw [← pow_mul, mul_comm, pow_mul]
          rw [hxd]
          let q : Polynomial (ZMod p) := minpoly (ZMod p) γ
          have hint : IsIntegral (ZMod p) γ := Algebra.IsIntegral.isIntegral γ
          have hmon : q.Monic := minpoly.monic hint
          have hdeg_pos : 0 < q.natDegree := minpoly.natDegree_pos hint
          have hdeg_le : q.natDegree ≤ Module.finrank (ZMod p) F := by
            have h1 : q.natDegree = Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {γ}) :=
              (IntermediateField.adjoin.finrank hint).symm
            rw [h1]
            exact Submodule.finrank_le (IntermediateField.adjoin (ZMod p) {γ}).toSubmodule
          let r : Polynomial (ZMod p) := (Polynomial.X ^ k) %ₘ q
          have hrem : Polynomial.aeval γ r = γ ^ k := by
            have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k) q
            have hev := congrArg (Polynomial.aeval γ) hdiv
            simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, minpoly.aeval, zero_mul,
              add_zero, q, r] at hev
            exact hev
          rw [← hrem, Polynomial.aeval_eq_sum_range]
          apply Submodule.sum_mem
          intro j hj
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hjlt : j < Module.finrank (ZMod p) F := by
              have h1 : j ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h2 : r.natDegree < q.natDegree :=
                Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hmon (by
                  intro hq1
                  have : q.natDegree = 0 := by rw [hq1]; simp
                  omega)
              omega
            apply Submodule.smul_mem
            apply Submodule.subset_span
            refine ⟨⟨j, hjlt⟩, ?_⟩
            dsimp only
            rw [hb_apply]
            dsimp [γ]
            rw [← pow_mul, mul_comm, pow_mul]
    exact congrArg (fun S : Submodule (ZMod p) F => Module.finrank (ZMod p) S) hspan
  · rintro _ ⟨b, rfl⟩
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro y ⟨i, rfl⟩
    exact ⟨b i, rfl⟩

end OMA.S_mo_400701

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := OMA.S_mo_400701.w_main
