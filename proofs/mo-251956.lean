import OMAStatements.S_mo_251956
import Mathlib

/-!
A finite commutative fixed-point-free subgroup `G` of `GLₙ(ℂ)` is cyclic.

The elements of `G` are commuting endomorphisms of `ℂⁿ`, each triangularizable, so some joint
generalised eigenspace is not zero. Every element has finite order, hence is semisimple (it is a
root of the squarefree polynomial `X ^ m - 1`), so a nonzero vector `v` of that space is a common
eigenvector: `g v = χ g • v`. The eigenvalue `χ` is multiplicative, and it is injective: if
`χ g = 1` then `(g - 1) v = 0`, so `g - 1` is not invertible and `g = 1`. A finite group that
embeds in the multiplicative monoid of a field is cyclic.
-/

namespace MO251956

theorem cyclic (n : ℕ) (hn : 0 < n) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hfin : Finite G)
    (hcomm : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a)
    (hfree : ∀ A ∈ G, A ≠ 1 → IsUnit ((A : Matrix (Fin n) (Fin n) ℂ) - 1)) :
    IsCyclic G := by
  classical
  have hne0 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the group acts on `Fin n → ℂ` by commuting endomorphisms
  let F : G →* Module.End ℂ (Fin n → ℂ) :=
    ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom.toRingHom.toMonoidHom).comp
      ((Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp G.subtype)
  have hF : ∀ (g : G) (v : Fin n → ℂ),
      F g v = ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v := by
    intro g v
    simp [F]
  have hcom : Pairwise fun i j : G => Commute (F i) (F j) := by
    intro g h _
    show F g * F h = F h * F g
    rw [← map_mul, ← map_mul, show g * h = h * g from Subtype.ext (hcomm g g.2 h h.2)]
  have htop : ∀ g : G, ⨆ μ, (F g).maxGenEigenspace μ = ⊤ := fun g =>
    Module.End.iSup_maxGenEigenspace_eq_top (F g)
  have hjoint :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      F hcom htop
  -- some joint generalised eigenspace is not zero
  obtain ⟨χ, hχ⟩ : ∃ χ : G → ℂ, (⨅ g, (F g).maxGenEigenspace (χ g)) ≠ ⊥ := by
    by_contra hall
    have h0 : ∀ χ : G → ℂ, (⨅ g, (F g).maxGenEigenspace (χ g)) = ⊥ := fun χ =>
      by_contra fun h => hall ⟨χ, h⟩
    rw [iSup_congr h0, iSup_bot] at hjoint
    exact bot_ne_top hjoint
  obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  -- every `F g` has finite order, hence is semisimple
  have hss : ∀ g : G, (F g).IsSemisimple := by
    intro g
    obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
    have hpow : F g ^ m = 1 := by rw [← map_pow, hgm, map_one]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ m - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr
        (Nat.cast_ne_zero.mpr hm.ne')).squarefree
    · simp [hpow]
  -- so `v` is a common eigenvector
  have heig : ∀ g : G, F g v = χ g • v := by
    intro g
    have h1 : v ∈ (F g).maxGenEigenspace (χ g) := (Submodule.mem_iInf _).mp hvmem g
    rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr
      (hss g)).maxGenEigenspace_eq_eigenspace] at h1
    exact Module.End.mem_eigenspace_iff.mp h1
  -- the eigenvalue is a character
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := by
    intro g h
    have h1 : χ (g * h) • v = (χ g * χ h) • v := by
      rw [← heig, map_mul, Module.End.mul_apply, heig, map_smul, heig, smul_smul, mul_comm]
    exact smul_left_injective ℂ hv0 h1
  have hχ_one : χ 1 = 1 := by
    have h1 : χ 1 • v = (1 : ℂ) • v := by
      rw [← heig, map_one, one_smul, Module.End.one_apply]
    exact smul_left_injective ℂ hv0 h1
  let φ : G →* ℂ := { toFun := χ, map_one' := hχ_one, map_mul' := hχ_mul }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    have hne' : (g : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
    obtain ⟨u, hu⟩ := hfree g g.2 hne'
    have hg' : χ g = 1 := hg
    have hker : (u : Matrix (Fin n) (Fin n) ℂ).mulVec v = 0 := by
      rw [hu, Matrix.sub_mulVec, Matrix.one_mulVec, ← hF, heig, hg', one_smul, sub_self]
    have h2 : (((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (u : Matrix (Fin n) (Fin n) ℂ)).mulVec v = v := by
      rw [Units.inv_mul, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero] at h2
    exact hv0 h2.symm
  exact isCyclic_of_injective_ringHom φ hinj

end MO251956

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  exact MO251956.cyclic n hn G hfin hcomm hfree
