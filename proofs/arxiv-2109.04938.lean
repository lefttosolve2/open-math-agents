import OMAStatements.S_arxiv_2109_04938

namespace OMA.P_arxiv_2109_04938

open OMA.S_arxiv_2109_04938

private lemma star_eq_neg_one_aut (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    star (e x) = e (residueAut n K (-1) x) := by
  -- Show the set of x satisfying the identity is a ℚ-subalgebra containing all (n+1)-th roots of unity
  let S : Subalgebra ℚ K :=
    { carrier := {x | star (e x) = e (residueAut n K (-1) x)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, star_mul'] at ha hb ⊢
        rw [ha, hb, mul_comm]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, star_add] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes, AlgEquiv.commutes]
        rw [eq_ratCast (algebraMap ℚ ℂ) r, ← Complex.ofReal_ratCast,
          Complex.star_def, Complex.conj_ofReal] }
  have hζ_prim : IsPrimitiveRoot (IsCyclotomicExtension.zeta n.succ ℚ K) n.succ :=
    IsCyclotomicExtension.zeta_spec n.succ ℚ K
  have hζ_mem : IsCyclotomicExtension.zeta n.succ ℚ K ∈ S := by
    set ζ := IsCyclotomicExtension.zeta n.succ ℚ K
    have hirr : Irreducible (Polynomial.cyclotomic n.succ ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n)
    have haut_pow : IsCyclotomicExtension.autEquivPow K hirr (residueAut n K (-1)) = -1 :=
      (IsCyclotomicExtension.autEquivPow K hirr).apply_symm_apply (-1)
    have hspec : ζ ^ ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ).val = residueAut n K (-1) ζ := by
      have h1 := IsPrimitiveRoot.autToPow_spec ℚ hζ_prim (residueAut n K (-1))
      have h2 : (IsPrimitiveRoot.autToPow ℚ hζ_prim) (residueAut n K (-1)) = -1 := by
        simpa [IsCyclotomicExtension.autEquivPow_apply] using haut_pow
      simpa [h2] using h1
    have hval : ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ).val = n := by
      cases n with
      | zero => simp
      | succ k => simp [ZMod.val_neg_one]
    have hpow : ζ ^ n.succ = 1 := hζ_prim.pow_eq_one
    have hpow_n : ζ ^ n = ζ⁻¹ := by
      have hmul : ζ ^ n * ζ = 1 := by rwa [← pow_succ]
      exact eq_inv_of_mul_eq_one_left hmul
    have haut : residueAut n K (-1) ζ = ζ⁻¹ := by
      rw [← hspec, hval, hpow_n]
    change star (e ζ) = e (residueAut n K (-1) ζ)
    rw [haut, map_inv₀]
    have hepow : (e ζ) ^ n.succ = 1 := by rw [← map_pow, hpow, map_one]
    have hnorm : ‖e ζ‖ = 1 := by
      have h1 : ‖e ζ‖ ^ n.succ = 1 := by rw [← norm_pow, hepow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp h1
    have hmul : e ζ * star (e ζ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hle : Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta n.succ ℚ K} : Set K) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rwa [hy]
  have htop : Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta n.succ ℚ K} : Set K) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ_prim
  exact hle (htop.symm ▸ Algebra.mem_top)

theorem solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  constructor
  · constructor
    · intro him g
      have hstar : star (e (χ g)) = e (χ g) := by
        rw [hχ g]
        exact Complex.conj_eq_iff_im.mpr (him g)
      rw [star_eq_neg_one_aut n K e (χ g)] at hstar
      exact e.injective hstar
    · intro hneg g
      have h1 : residueAut n K (-1) (χ g) = χ g := hneg g
      have hstar : star (e (χ g)) = e (χ g) := by
        rw [star_eq_neg_one_aut n K e (χ g), h1]
      rw [hχ g] at hstar
      exact Complex.conj_eq_iff_im.mp hstar
  · constructor
    · intro hneg u hu g
      have hmul : -u = (-1 : (ZMod n.succ)ˣ) * u := by simp
      rw [hmul, map_mul, AlgEquiv.mul_apply, hu g, hneg g]
    · intro hcl
      have h1 : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := fun g => by
        simp
      exact hcl 1 h1

end OMA.P_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main :=
  OMA.P_arxiv_2109_04938.solution
