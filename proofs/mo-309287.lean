import OMAStatements.S_mo_309287

open OMA.S_mo_309287
open scoped TensorProduct

private theorem of_surjective (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hs : Function.Surjective (algebraMap R S)) : ScalarCompatible R S M N := by
  intro s u v
  obtain ⟨r, rfl⟩ := hs s
  rw [Algebra.algebraMap_eq_smul_one, map_smul, TensorProduct.smul_tmul]

private theorem iff_surjective (K S M N : Type) [Field K] [CommRing S] [Algebra K S]
    [AddCommGroup M] [Module K M] [Nontrivial M]
    [AddCommGroup N] [Module K N] [Nontrivial N] :
    ScalarCompatible K S M N ↔ Function.Surjective (algebraMap K S) := by
  refine ⟨?_, of_surjective K S M N⟩
  intro hh s
  by_contra hs
  let W := Submodule.span K ({1} : Set S)
  have hsW : s ∉ W := by
    intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    exact hs ⟨r, (Algebra.algebraMap_eq_smul_one r).trans hr⟩
  have hsQ : W.mkQ s ≠ 0 := by
    intro h
    exact hsW ((Submodule.Quotient.mk_eq_zero W).mp h)
  have h1 : (1 : S) ≠ 0 := by
    intro he
    apply hs
    refine ⟨0, ?_⟩
    have hz := congrArg (fun x => x * s) he
    simpa using hz.symm
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hsQ
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hm
  obtain ⟨χ, hχ⟩ := Module.Projective.exists_dual_eq_one K h1
  let v := (φ.comp W.mkQ).smulRight m
  let u := (TensorProduct.lid K N).toLinearMap.comp (TensorProduct.map χ (ψ.smulRight n))
  have hv1 : v 1 = 0 := by
    have hw : W.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero W |>.mpr
      (Submodule.mem_span_singleton_self _)
    simp [v, hw]
  have hvs : v s = m := by
    change φ (W.mkQ s) • m = m
    rw [hφ, one_smul]
  have hu : u (1 ⊗ₜ[K] m) = n := by simp [u, hχ, hψ]
  have hbad := hh s u v
  rw [hv1, TensorProduct.tmul_zero, map_zero, hvs, hu] at hbad
  exact hn hbad.symm

theorem OMA.solution : type_of% @OMA.S_mo_309287.main := by
  refine ⟨of_surjective, iff_surjective, ?_⟩
  intro h
  obtain ⟨r, hr⟩ := (iff_surjective ℚ (ℚ × ℚ) ℚ ℚ).mp h (1, 0)
  change (r, r) = ((1, 0) : ℚ × ℚ) at hr
  have h1 : r = 1 := congrArg Prod.fst hr
  have h0 : r = 0 := congrArg Prod.snd hr
  exact one_ne_zero (h1.symm.trans h0)
