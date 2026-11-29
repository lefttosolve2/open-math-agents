import OMAStatements.S_mo_400701

open Module

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := by
  classical
  intro p k d _ F _ _ _ hk hd
  subst k
  let K := ZMod p
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpowers (x : Fˣ) : x ∈ Submonoid.powers g :=
    mem_powers_iff_mem_zpowers.mpr (hg x)
  have hpow (x : F) (hx : x ≠ 0) : ∃ n : ℕ, (g : F) ^ n = x := by
    obtain ⟨n, hn⟩ := hpowers (Units.mk0 x hx)
    exact ⟨n, by simpa using congrArg (fun u : Fˣ => (u : F)) hn⟩
  have htop : Algebra.adjoin K ({(g : F)} : Set F) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨n, rfl⟩ := hpow x hx
    exact pow_mem (Algebra.subset_adjoin (by simp)) n
  let P := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K (g : F)) htop
  let Q := Algebra.adjoin.powerBasis (IsIntegral.of_finite K ((g : F) ^ d))
  let A := Algebra.adjoin K ({(g : F) ^ d} : Set F)
  have hle : Q.dim ≤ finrank K F := by
    rw [← Q.finrank]
    exact A.toSubmodule.finrank_le
  have hQ (i : Fin Q.dim) : (Q.basis i : F) = ((g : F) ^ d) ^ (i : ℕ) := by
    rw [Q.basis_eq_pow]
    rfl
  let b : Basis (Fin (finrank K F)) K F := P.basis.reindex (finCongr P.finrank.symm)
  have hb (i : Fin (finrank K F)) : b i = (g : F) ^ (i : ℕ) := by
    change (P.basis.reindex (finCongr P.finrank.symm)) i = _
    rw [Basis.reindex_apply, P.basis_eq_pow]
    rfl
  have hmem (x : F) : x ^ d ∈ A := by
    by_cases hx : x = 0
    · simp [hx, Nat.ne_of_gt hd, A]
    obtain ⟨n, rfl⟩ := hpow x hx
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_mem (Algebra.subset_adjoin (by simp)) _
  have heq : Submodule.span K (Set.range fun i => b i ^ d) = A.toSubmodule := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem (b i))
    · let f : A →ₗ[K] F := A.val.toLinearMap
      have e : Submodule.span K (Set.range (fun i => f (Q.basis i))) = A.toSubmodule := by
        rw [Set.range_comp', ← Submodule.map_span, Q.basis.span_eq,
          Submodule.map_top]
        ext x
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [← e]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨Fin.castLE hle i, ?_⟩
      change b (Fin.castLE hle i) ^ d = (Q.basis i : F)
      rw [hb, hQ, ← pow_mul, ← pow_mul]
      congr 1
      exact Nat.mul_comm _ _
  have hfin : finrank K A.toSubmodule = (minpoly K ((g : F) ^ d)).natDegree :=
    Q.finrank
  refine ⟨g, hpowers, ⟨⟨b, by
    change finrank K (Submodule.span K (Set.range fun i => b i ^ d)) = _
    rw [heq, hfin]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨b', rfl⟩
    change finrank K (Submodule.span K (Set.range fun i => b' i ^ d)) ≤ _
    rw [← hfin]
    apply Submodule.finrank_mono
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem (b' i))
  · intro hd₂
    have ht : A = ⊤ := by
      apply top_unique
      intro x _
      by_cases htwo : (2 : F) = 0
      · have hinj : Function.Injective (fun y : F => y ^ 2) := by
          intro y z h
          have hzero : (y - z) ^ 2 = 0 := by linear_combination h - (y * z - z ^ 2) * htwo
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
        obtain ⟨y, rfl⟩ := (Finite.surjective_of_injective hinj) x
        exact hd₂ ▸ hmem y
      · have h₁ : (x + 1) ^ 2 ∈ A := hd₂ ▸ hmem (x + 1)
        have h₂ : x ^ 2 ∈ A := hd₂ ▸ hmem x
        have h₃ : (2 : F) * x ∈ A := by
          rw [show (2 : F) * x = (x + 1) ^ 2 - x ^ 2 - 1 by ring]
          exact A.sub_mem (A.sub_mem h₁ h₂) A.one_mem
        have hfour : (algebraMap K F (2⁻¹ : K)) * ((2 : F) * x) = x := by
          rw [map_inv₀, map_ofNat, ← mul_assoc, inv_mul_cancel₀ htwo, one_mul]
        exact hfour ▸ A.mul_mem (A.algebraMap_mem _) h₃
    rw [← hfin, ht, Algebra.top_toSubmodule, finrank_top]
