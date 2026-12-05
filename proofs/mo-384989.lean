import OMAStatements.S_mo_384989
import Mathlib

/-!
The nontrivial automorphism `τ` is an involution (the Galois group has at most two elements) whose
fixed field is `k₀`. The matrix `h` defines a Hermitian form `H` on `k ^ 3`; an orthogonal basis is
built by induction on the dimension (pick `v` with `H v v ≠ 0`, recurse on its orthogonal
complement). The rows of `g` are this basis; the diagonal entries `H (b i) (b i)` are fixed by `τ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384989.main := by
  classical
  intro k₀ k _ _ _ _ hdim τ hτ h hh
  have hfd : FiniteDimensional k₀ k := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hcz : CharZero k := charZero_of_injective_algebraMap (algebraMap k₀ k).injective
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  -- τ is an involution
  have hinv : ∀ x, τ (τ x) = x := by
    have hcard : Fintype.card (k ≃ₐ[k₀] k) = 2 := by
      have h1 := AlgEquiv.card_le (F := k₀) (K := k)
      rw [hdim] at h1
      have h3 : 1 < Fintype.card (k ≃ₐ[k₀] k) :=
        Fintype.one_lt_card_iff.mpr ⟨τ, AlgEquiv.refl, hτ⟩
      omega
    have hp : τ ^ 2 = 1 := by rw [← hcard]; exact pow_card_eq_one
    intro x
    have := DFunLike.congr_fun hp x
    rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] at this
    exact this
  -- fixed field
  have hfix : ∀ x, τ x = x → ∃ m : k₀, algebraMap k₀ k m = x := by
    intro x hx
    by_contra hne
    have hli : LinearIndependent k₀ ![(1 : k), x] := by
      rw [LinearIndependent.pair_iff' one_ne_zero]
      intro a ha
      exact hne ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hdim])
    have heq : τ.toLinearMap = LinearMap.id := by
      apply LinearMap.ext_on_range hsp
      intro i
      fin_cases i
      · simp
      · simpa using hx
    apply hτ
    ext y
    have := LinearMap.congr_fun heq y
    simpa using this
  -- the form
  obtain ⟨H, hH⟩ : ∃ H : (Fin 3 → k) → (Fin 3 → k) → k,
      ∀ u w, H u w = ∑ c, ∑ a, u a * h a c * τ (w c) := ⟨_, fun _ _ => rfl⟩
  have Hadd_l : ∀ u u' w, H (u + u') w = H u w + H u' w := by
    intro u u' w
    simp only [hH, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have Hsmul_l : ∀ (c : k) u w, H (c • u) w = c * H u w := by
    intro c u w
    simp only [hH, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have Hadd_r : ∀ u w w', H u (w + w') = H u w + H u w' := by
    intro u w w'
    simp only [hH, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  have Hsmul_r : ∀ (c : k) u w, H u (c • w) = τ c * H u w := by
    intro c u w
    simp only [hH, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hhe : ∀ a c, τ (h a c) = h c a := by
    intro a c
    have := congrFun (congrFun hh c) a
    simpa using this
  have B3 : ∀ u w, τ (H u w) = H w u := by
    intro u w
    rw [hH, hH, Finset.sum_comm]
    simp only [map_sum, map_mul, hinv, hhe]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- orthogonal bases
  have S : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (f : V →ₗ[k] (Fin 3 → k)), Module.finrank k V = n →
      ∃ b : Module.Basis (Fin n) k V, ∀ i j, i ≠ j → H (f (b i)) (f (b j)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro V _ _ _ f hfin
      exact ⟨Module.finBasisOfFinrankEq k V hfin, fun i => i.elim0⟩
    | succ n ih =>
      intro V _ _ _ f hfin
      by_cases hall : ∀ w w' : V, H (f w) (f w') = 0
      · exact ⟨Module.finBasisOfFinrankEq k V hfin, fun i j _ => hall _ _⟩
      have hex : ∃ v : V, H (f v) (f v) ≠ 0 := by
        rw [not_forall] at hall
        obtain ⟨w, hw⟩ := hall
        rw [not_forall] at hw
        obtain ⟨w', hz⟩ := hw
        by_cases h1 : H (f w) (f w) = 0
        · by_cases h2' : H (f w') (f w') = 0
          · obtain ⟨z, hzdef⟩ : ∃ z, H (f w) (f w') = z := ⟨_, rfl⟩
            rw [hzdef] at hz
            have hz' : H (f w') (f w) = τ z := by rw [← B3, hzdef]
            have hτz : τ z ≠ 0 := (map_ne_zero τ).mpr hz
            refine ⟨w + z • w', ?_⟩
            simp only [map_add, map_smul, Hadd_l, Hadd_r, Hsmul_l, Hsmul_r, h1, h2', hz', hzdef]
            intro habs
            apply mul_ne_zero (mul_ne_zero h2 hz) hτz
            linear_combination habs
          · exact ⟨w', h2'⟩
        · exact ⟨w, h1⟩
      obtain ⟨v, hv⟩ := hex
      let φ : V →ₗ[k] k :=
        { toFun := fun u => H (f u) (f v)
          map_add' := fun a b => by simp only [map_add, Hadd_l]
          map_smul' := fun c a => by
            simp only [map_smul, Hsmul_l, RingHom.id_apply, smul_eq_mul] }
      have hφ : ∀ u, φ u = H (f u) (f v) := fun _ => rfl
      have hφv : φ v ≠ 0 := hv
      have hrange : LinearMap.range φ = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro c
        refine ⟨(c / φ v) • v, ?_⟩
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hφv]
      have hker : Module.finrank k (LinearMap.ker φ) = n := by
        have := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrange, finrank_top, Module.finrank_self, hfin] at this
        omega
      obtain ⟨b', hb'⟩ := ih (LinearMap.ker φ) (f.comp (LinearMap.ker φ).subtype) hker
      have hli : ∀ (c : k), ∀ x ∈ LinearMap.ker φ, c • v + x = 0 → c = 0 := by
        intro c x hx hcx
        have h0 := congrArg φ hcx
        rw [map_add, map_smul, LinearMap.mem_ker.mp hx, map_zero, smul_eq_mul, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hφv
      have hsp : ∀ z : V, ∃ c : k, z + c • v ∈ LinearMap.ker φ := by
        intro z
        refine ⟨-(φ z / φ v), ?_⟩
        rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hφv,
          add_neg_cancel]
      have hmem : ∀ i, φ (b' i) = 0 := fun i => LinearMap.mem_ker.mp (b' i).2
      refine ⟨Module.Basis.mkFinCons v b' hli hsp, ?_⟩
      rw [Module.Basis.coe_mkFinCons]
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro hij; exact absurd rfl hij
        | succ j =>
          intro _
          simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
          rw [← B3, ← hφ, hmem, map_zero]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          intro _
          simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
          rw [← hφ, hmem]
        | succ j =>
          intro hij
          simp only [Fin.cons_succ, Function.comp_apply]
          have := hb' i j (fun e => hij (by rw [e]))
          simpa using this
  -- assembly
  obtain ⟨b, hb⟩ := S 3 (Fin 3 → k) LinearMap.id (by simp)
  simp only [LinearMap.id_apply] at hb
  have hdiag : ∀ i, ∃ m : k₀, algebraMap k₀ k m = H (b i) (b i) := fun i => hfix _ (B3 _ _)
  choose μ hμ using hdiag
  refine ⟨Matrix.of fun i a => b i a, ?_, μ, ?_⟩
  · have hg : (Matrix.of fun i a => b i a) = ((Pi.basisFun k (Fin 3)).toMatrix b).transpose := by
      ext i a
      simp [Module.Basis.toMatrix_apply]
    rw [hg, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Module.Basis.det_apply]
    exact Module.Basis.isUnit_det _ _
  · ext i j
    have he : ((Matrix.of fun i a => b i a) * h * ((Matrix.of fun i a => b i a).map τ).transpose) i j
        = H (b i) (b j) := by
      rw [hH]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
        Finset.sum_mul]
    rw [he]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, hμ]
    · rw [Matrix.diagonal_apply_ne _ hij, hb i j hij]
