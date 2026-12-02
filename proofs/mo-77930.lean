import OMAStatements.S_mo_77930
import Mathlib

open NumberField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_77930.main := by
  intro K _ _ p hp hp0
  have hp1 : p ≠ ⊤ := hp.ne_top
  obtain ⟨α, hαp, hαp2⟩ : ∃ α ∈ p, α ∉ p ^ 2 := by
    have h : p ^ 2 < p ^ 1 := Ideal.pow_right_strictAnti p hp0 hp1 (show 1 < 2 by norm_num)
    rw [pow_one] at h
    obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt h
    exact ⟨x, hx1, hx2⟩
  obtain ⟨J, hJ⟩ : p ∣ Ideal.span {α} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem p).mpr hαp)
  have hJp : ¬ J ≤ p := by
    intro h
    apply hαp2
    have : Ideal.span {α} ≤ p ^ 2 := by
      rw [hJ, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  have hsq : ∀ b : K, b ^ 2 ≠ (α : K) := by
    intro b hb
    have hbi : IsIntegral ℤ b := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hb]; exact α.2
    let b' : 𝓞 K := ⟨b, hbi⟩
    have hb' : b' ^ 2 = α := by
      apply RingOfIntegers.ext
      change (b ^ 2 : K) = (α : K)
      exact hb
    have hbp : b' ∈ p := hp.mem_of_pow_mem 2 (hb' ▸ hαp)
    exact hαp2 (hb' ▸ Ideal.pow_mem_pow hbp 2)
  set f : K[X] := X ^ 2 - C (α : K) with hf
  have hirr : Irreducible f := X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hf0 : f ≠ 0 := hirr.ne_zero
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : NumberField (AdjoinRoot f) := NumberField.of_module_finite K (AdjoinRoot f)
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hf, natDegree_X_pow_sub_C]
  set L := AdjoinRoot f
  have hroot : (AdjoinRoot.root f) ^ 2 = algebraMap K L (α : K) := by
    have h := AdjoinRoot.eval₂_root f
    rw [hf, eval₂_sub, eval₂_X_pow, eval₂_C] at h
    exact sub_eq_zero.mp h
  have hβi : IsIntegral ℤ (AdjoinRoot.root f) := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hroot]; exact α.2.map (IsScalarTower.toAlgHom ℤ K L)
  let β : 𝓞 L := ⟨AdjoinRoot.root f, hβi⟩
  have hβ : β ^ 2 = algebraMap (𝓞 K) (𝓞 L) α := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact hroot
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
    intro x y hxy
    have h2 := congrArg (algebraMap (𝓞 L) L) hxy
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, IsScalarTower.algebraMap_apply (𝓞 K) K L] at h2
    exact RingOfIntegers.ext ((algebraMap K L).injective h2)
  obtain ⟨P, -, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (𝓞 L)) (by
    intro x hx
    have : algebraMap (𝓞 K) (𝓞 L) x = 0 := hx
    rw [hinj (this.trans (map_zero _).symm)]; exact p.zero_mem)
  refine ⟨P, hP, hPc, ?_⟩
  have hP0 : P ≠ ⊥ := by
    intro h
    apply hp0
    rw [← hPc, h, eq_bot_iff]
    intro x hx
    have : algebraMap (𝓞 K) (𝓞 L) x = 0 := hx
    rw [hinj (this.trans (map_zero _).symm)]; exact Submodule.zero_mem _
  have hPp : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hmap : p.map (algebraMap (𝓞 K) (𝓞 L)) * J.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {β} ^ 2 := by
    rw [← Ideal.map_mul, ← hJ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hβ]
  have hJn : ¬ P ∣ J.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hPc]; exact hJp
  have hpd : P ∣ p.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hPc]
  have hE := congrArg (emultiplicity P) hmap
  rw [emultiplicity_mul hPp, emultiplicity_pow hPp, emultiplicity_eq_zero.mpr hJn, add_zero] at hE
  have h1 : (1 : ℕ∞) ≤ emultiplicity P (p.map (algebraMap (𝓞 K) (𝓞 L))) :=
    le_emultiplicity_of_pow_dvd (by rw [pow_one]; exact hpd)
  rw [← Ideal.dvd_iff_le]
  apply pow_dvd_of_le_emultiplicity
  rw [hE] at h1 ⊢
  have hm : (1 : ℕ∞) ≤ emultiplicity P (Ideal.span {β}) := by
    rw [Order.one_le_iff_ne_zero]
    intro h0; rw [h0, mul_zero] at h1; exact absurd h1 (by norm_num)
  calc ((2 : ℕ) : ℕ∞) = 2 * 1 := by norm_num
    _ ≤ _ := by push_cast; gcongr
