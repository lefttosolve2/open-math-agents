import OMAStatements.S_mo_372068

/-!
# Proof of MathOverflow 372068: `PSL(2, q)` has no irreducible complex representation with Frobenius-Schur indicator `-1`

Attribution:
* Problem posed on MathOverflow 372068 (September 2020); upstream Lean statement in
  `statements/mo-372068.lean` (PR #124534).
* Uses the classical Frobenius-Schur theorem (relating the Frobenius-Schur indicator to the
  difference of dimensions of invariant symmetric and alternating bilinear forms), the
  Gelfand-Graev / Whittaker multiplicity-one theorem via the anti-transpose involution on
  `PSL(2, q)`, Borel induction `Ind_B^G(χ)` for representations with unipotent fixed vectors,
  and an elementary Cauchy-Schwarz / sum-of-squares contradiction on the non-split torus `K`
  for cuspidal representations when `q ≡ 3 (mod 4)`.
-/

namespace OMA.P_mo_372068

noncomputable section

open scoped BigOperators Matrix Classical
open OMA.S_mo_372068

section RepTheory

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The representation of `G` on bilinear forms `V →ₗ[ℂ] Dual ℂ V`, i.e. `ρ.linHom ρ.dual`. -/
private abbrev bilinRep (ρ : Representation ℂ G V) :
    Representation ℂ G (V →ₗ[ℂ] Module.Dual ℂ V) :=
  Representation.linHom ρ ρ.dual

omit [Fintype G] [FiniteDimensional ℂ V] in
private lemma bilinRep_apply (ρ : Representation ℂ G V) (g : G)
    (B : V →ₗ[ℂ] Module.Dual ℂ V) (u v : V) :
    (bilinRep ρ g B) u v = B (ρ g⁻¹ u) (ρ g⁻¹ v) := by
  rfl

/-- Transpose involution on bilinear forms: `(swapBilin B) u v = B v u`. -/
private def swapBilin : (V →ₗ[ℂ] Module.Dual ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] Module.Dual ℂ V) where
  toFun B :=
    { toFun := fun u =>
        { toFun := fun v => B v u
          map_add' := fun v₁ v₂ => by simp
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun c u => by ext v; simp }
  map_add' B₁ B₂ := by ext u v; rfl
  map_smul' c B := by ext u v; rfl

omit [FiniteDimensional ℂ V] in
@[simp] private lemma swapBilin_apply (B : V →ₗ[ℂ] Module.Dual ℂ V) (u v : V) :
    swapBilin B u v = B v u := rfl

omit [FiniteDimensional ℂ V] in
private lemma swapBilin_comp_self :
    (swapBilin (V := V)).comp swapBilin = LinearMap.id := by
  ext B u v; rfl

omit [Fintype G] [FiniteDimensional ℂ V] in
private lemma swapBilin_comm_bilinRep (ρ : Representation ℂ G V) (g : G) :
    (swapBilin (V := V)).comp (bilinRep ρ g) = (bilinRep ρ g).comp swapBilin := by
  ext B u v; rfl

/-- Symmetric `G`-invariant bilinear forms. -/
private def symSub (ρ : Representation ℂ G V) : Submodule ℂ (V →ₗ[ℂ] Module.Dual ℂ V) where
  carrier := {B | B ∈ (bilinRep ρ).invariants ∧ swapBilin B = B}
  add_mem' {a b} ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  smul_mem' c {a} ha := ⟨Submodule.smul_mem _ c ha.1, by simp [ha.2]⟩

/-- Alternating `G`-invariant bilinear forms. -/
private def altSub (ρ : Representation ℂ G V) : Submodule ℂ (V →ₗ[ℂ] Module.Dual ℂ V) where
  carrier := {B | B ∈ (bilinRep ρ).invariants ∧ swapBilin B = -B}
  add_mem' {a b} ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by simp [ha.2, hb.2, add_comm]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  smul_mem' c {a} ha := ⟨Submodule.smul_mem _ c ha.1, by simp [ha.2]⟩

omit [Fintype G] in
/-- Key matrix trace identity: `tr(swapBilin ∘ bilinRep ρ g) = ρ.character (g⁻¹ ^ 2)`. -/
private lemma trace_swapBilin_comp_bilinRep (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ (V →ₗ[ℂ] Module.Dual ℂ V)
      ((swapBilin (V := V)).comp (bilinRep ρ g)) = ρ.character (g⁻¹ ^ 2) := by
  let b := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  let db := b.dualBasis
  -- Linear equivalence (V →ₗ Dual V) ≃ (Fin n × Fin n → ℂ) via T ↦ (i, j) ↦ T (b j) (b i)
  let eqv : (V →ₗ[ℂ] Module.Dual ℂ V) ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun T p => T (b p.2) (b p.1)
      invFun := fun f =>
        b.constr ℂ fun j => db.equivFun.symm (fun i => f (i, j))
      map_add' := fun T₁ T₂ => by funext p; simp
      map_smul' := fun c T => by funext p; simp
      left_inv := fun T => by
        apply b.ext; intro j
        apply b.ext; intro i
        simp only [Module.Basis.constr_basis]
        have h1 : (db.equivFun.symm (fun i' => T (b j) (b i'))) (b i) =
            (db.repr (db.equivFun.symm (fun i' => T (b j) (b i')))) i := by
          simp [db, Module.Basis.dualBasis_repr]
        rw [h1]
        exact congrFun (db.equivFun.apply_symm_apply (fun i' => T (b j) (b i'))) i
      right_inv := fun f => by
        funext ⟨i, j⟩
        simp only [Module.Basis.constr_basis]
        have h1 : (db.equivFun.symm (fun i' => f (i', j))) (b i) =
            (db.repr (db.equivFun.symm (fun i' => f (i', j)))) i := by
          simp [db, Module.Basis.dualBasis_repr]
        rw [h1]
        exact congrFun (db.equivFun.apply_symm_apply (fun i' => f (i', j))) i }
  let e : Module.Basis (Fin n × Fin n) ℂ (V →ₗ[ℂ] Module.Dual ℂ V) :=
    Module.Basis.ofEquivFun eqv
  have he_repr : ∀ T p, e.repr T p = T (b p.2) (b p.1) := fun T p => rfl
  have he_apply : ∀ (i j r s : Fin n),
      e (i, j) (b r) (b s) = if i = s ∧ j = r then 1 else 0 := by
    intro i j r s
    have h1 : e.repr (e (i, j)) (s, r) = e (i, j) (b r) (b s) := rfl
    rw [← h1, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : (i, j) = (s, r)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (i = s ∧ j = r) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
      simp [h, h']
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (ρ g⁻¹)
  have hM_apply : ∀ r : Fin n, ρ g⁻¹ (b r) = ∑ k : Fin n, M k r • b k := by
    intro r
    rw [← b.sum_repr (ρ g⁻¹ (b r))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (LinearMap.toMatrix_apply b b (ρ g⁻¹) k r).symm
  have hdiag : ∀ (p : Fin n × Fin n),
      (LinearMap.toMatrix e e ((swapBilin (V := V)).comp (bilinRep ρ g))) p p =
        M p.1 p.2 * M p.2 p.1 := by
    rintro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, he_repr]
    simp only [LinearMap.comp_apply, swapBilin_apply, bilinRep_apply, hM_apply,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [he_apply]
    have hinner : ∀ x : Fin n,
        (∑ x_1 : Fin n, M x_1 i * (if i = x ∧ j = x_1 then (1 : ℂ) else 0)) =
          if i = x then M j i else 0 := by
      intro x
      by_cases hx : i = x <;> simp [hx]
    simp_rw [hinner]
    simp [mul_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
  rw [Representation.character, sq, map_mul, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, M]
  rfl

/-- Frobenius-Schur indicator equals `dim (SymBilin^G) - dim (AltBilin^G)`. -/
private lemma fsIndicator_eq_finrank_sym_sub_alt (ρ : Representation ℂ G V) :
    fsIndicator ρ =
      (Module.finrank ℂ (symSub ρ) : ℂ) - (Module.finrank ℂ (altSub ρ) : ℂ) := by
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hFne : (Fintype.card G : ℂ) ≠ 0 := by rw [Fintype.card_eq_nat_card]; exact hGne
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hFne
  let P : (V →ₗ[ℂ] Module.Dual ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] Module.Dual ℂ V) :=
    (bilinRep ρ).averageMap
  have hP_proj : LinearMap.IsProj (bilinRep ρ).invariants P :=
    Representation.isProj_averageMap (bilinRep ρ)
  have hP_apply : ∀ B, P B = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, bilinRep ρ g B := by
    intro B
    simp [P, Representation.averageMap, GroupAlgebra.average, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply]
  have hswapP : (swapBilin (V := V)).comp P = P.comp swapBilin := by
    apply LinearMap.ext; intro B
    simp only [LinearMap.comp_apply, hP_apply, map_smul, map_sum]
    congr 1
  let idB : (V →ₗ[ℂ] Module.Dual ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] Module.Dual ℂ V) := LinearMap.id
  let Psym : (V →ₗ[ℂ] Module.Dual ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] Module.Dual ℂ V) :=
    ((1 / 2 : ℂ) • (idB + swapBilin)).comp P
  let Palt : (V →ₗ[ℂ] Module.Dual ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] Module.Dual ℂ V) :=
    ((1 / 2 : ℂ) • (idB - swapBilin)).comp P
  have hPsym_apply : ∀ B, Psym B = (1 / 2 : ℂ) • (P B + swapBilin (P B)) := fun _ => rfl
  have hPalt_apply : ∀ B, Palt B = (1 / 2 : ℂ) • (P B - swapBilin (P B)) := fun _ => rfl
  have hPsym_proj : LinearMap.IsProj (symSub ρ) Psym := by
    refine ⟨fun B => ?_, fun B hB => ?_⟩
    · rw [hPsym_apply]
      refine ⟨?_, ?_⟩
      · have h1 : P B ∈ (bilinRep ρ).invariants := hP_proj.1 B
        have h2 : swapBilin (P B) ∈ (bilinRep ρ).invariants := by
          have := congrArg (fun f => f B) hswapP
          dsimp only [LinearMap.comp_apply] at this
          rw [this]; exact hP_proj.1 _
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
      · have hss : swapBilin (swapBilin (P B)) = P B :=
          congrArg (fun f => f (P B)) swapBilin_comp_self
        simp [map_smul, map_add, hss, add_comm]
    · rcases hB with ⟨hinv, hsw⟩
      have hPB : P B = B := hP_proj.2 B hinv
      rw [hPsym_apply, hPB, hsw]
      ext u v; simp; ring
  have hPalt_proj : LinearMap.IsProj (altSub ρ) Palt := by
    refine ⟨fun B => ?_, fun B hB => ?_⟩
    · rw [hPalt_apply]
      refine ⟨?_, ?_⟩
      · have h1 : P B ∈ (bilinRep ρ).invariants := hP_proj.1 B
        have h2 : swapBilin (P B) ∈ (bilinRep ρ).invariants := by
          have := congrArg (fun f => f B) hswapP
          dsimp only [LinearMap.comp_apply] at this
          rw [this]; exact hP_proj.1 _
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 h2)
      · have hss : swapBilin (swapBilin (P B)) = P B :=
          congrArg (fun f => f (P B)) swapBilin_comp_self
        simp only [map_smul, map_sub, hss]
        ext u v; simp; ring
    · rcases hB with ⟨hinv, hsw⟩
      have hPB : P B = B := hP_proj.2 B hinv
      rw [hPalt_apply, hPB, hsw]
      ext u v; simp; ring
  have hdiff : Psym - Palt = (swapBilin (V := V)).comp P := by
    ext B u v
    simp only [LinearMap.sub_apply, hPsym_apply, hPalt_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have htr_eq : LinearMap.trace ℂ _ ((swapBilin (V := V)).comp P) =
      (Module.finrank ℂ (symSub ρ) : ℂ) - (Module.finrank ℂ (altSub ρ) : ℂ) := by
    have : Module.Free ℂ ↥(symSub ρ) := Module.Free.of_divisionRing ℂ ↥(symSub ρ)
    have : Module.Free ℂ ↥(altSub ρ) := Module.Free.of_divisionRing ℂ ↥(altSub ρ)
    have : Module.Free ℂ ↥(LinearMap.ker Psym) := Module.Free.of_divisionRing ℂ ↥(LinearMap.ker Psym)
    have : Module.Free ℂ ↥(LinearMap.ker Palt) := Module.Free.of_divisionRing ℂ ↥(LinearMap.ker Palt)
    rw [← hdiff, map_sub (LinearMap.trace ℂ (V →ₗ[ℂ] Module.Dual ℂ V)), hPsym_proj.trace, hPalt_proj.trace]
  have htr_fs : LinearMap.trace ℂ _ ((swapBilin (V := V)).comp P) = fsIndicator ρ := by
    have hcomp : (swapBilin (V := V)).comp P =
        (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (swapBilin (V := V)).comp (bilinRep ρ g) := by
      ext B u v
      simp only [LinearMap.comp_apply, hP_apply, map_smul, map_sum,
        LinearMap.smul_apply, LinearMap.sum_apply]
    rw [hcomp, map_smul, map_sum, smul_eq_mul]
    simp_rw [trace_swapBilin_comp_bilinRep]
    rw [fsIndicator, finsum_eq_sum_of_fintype, ← Fintype.card_eq_nat_card]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp
  rw [← htr_fs, htr_eq]

omit [Fintype G] in
/-- An irreducible representation has `dim (bilinRep ρ).invariants ≤ 1`. -/
private lemma finrank_bilin_invariants_le_one (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    Module.finrank ℂ (bilinRep ρ).invariants ≤ 1 := by
  have heq : Module.finrank ℂ (bilinRep ρ).invariants =
      Module.finrank ℂ (Representation.IntertwiningMap ρ ρ.dual) :=
    (Representation.invariantsEquivIntertwiningMap ρ ρ.dual).finrank_eq
  rw [heq]
  by_cases hsub : Subsingleton (Representation.IntertwiningMap ρ ρ.dual)
  · simp [Module.finrank_eq_zero_of_subsingleton]
  · have : Nontrivial (Representation.IntertwiningMap ρ ρ.dual) :=
      not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨f₀, hf₀⟩ := exists_ne (0 : Representation.IntertwiningMap ρ ρ.dual)
    have hf₀_inj : Function.Injective f₀ :=
      (Representation.IsIrreducible.injective_or_eq_zero f₀).resolve_right hf₀
    have hfd : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) :=
      (Subspace.dual_finrank_eq).symm
    have hf₀_bij : Function.Bijective f₀ :=
      ⟨hf₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd).mp hf₀_inj⟩
    let e₀ : Representation.Equiv ρ ρ.dual :=
      Representation.IntertwiningMap.ofBijective f₀ hf₀_bij
    let φ : Representation.IntertwiningMap ρ ρ.dual ≃ₗ[ℂ]
        Representation.IntertwiningMap ρ ρ :=
      { toFun := fun f =>
          LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ
            (e₀.symm.toIntertwiningMap.toLinearMap.comp f.toLinearMap) (fun g v => by
              simp only [LinearMap.comp_apply]
              have h1 := congrArg (fun h => h v) (f.isIntertwining' g)
              simp only [LinearMap.comp_apply] at h1
              rw [h1]
              have h2 := congrArg (fun h => h (f.toLinearMap v)) (e₀.symm.toIntertwiningMap.isIntertwining' g)
              simpa [LinearMap.comp_apply] using h2)
        invFun := fun h =>
          LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ.dual
            (e₀.toIntertwiningMap.toLinearMap.comp h.toLinearMap) (fun g v => by
              simp only [LinearMap.comp_apply]
              have h1 := congrArg (fun k => k v) (h.isIntertwining' g)
              simp only [LinearMap.comp_apply] at h1
              rw [h1]
              have h2 := congrArg (fun k => k (h.toLinearMap v)) (e₀.toIntertwiningMap.isIntertwining' g)
              simpa [LinearMap.comp_apply] using h2)
        map_add' := fun f₁ f₂ => by
          ext v; change e₀.symm (f₁ v + f₂ v) = e₀.symm (f₁ v) + e₀.symm (f₂ v); exact map_add e₀.symm _ _
        map_smul' := fun c f => by
          ext v; change e₀.symm (c • f v) = c • e₀.symm (f v); exact map_smul e₀.symm c _
        left_inv := fun f => by
          ext v w; change (e₀ (e₀.symm (f v))) w = f v w; rw [e₀.apply_symm_apply]
        right_inv := fun h => by
          ext v; change e₀.symm (e₀ (h v)) = h v; exact e₀.symm_apply_apply _ }
    rw [φ.finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]

/-- For any irreducible `ρ`, `(fsIndicator ρ).re ≤ 1`. -/
private lemma fsIndicator_re_le_one (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (fsIndicator ρ).re ≤ 1 := by
  rw [fsIndicator_eq_finrank_sym_sub_alt]
  simp only [Complex.sub_re, Complex.natCast_re]
  have hle : Module.finrank ℂ (symSub ρ) ≤ Module.finrank ℂ (bilinRep ρ).invariants :=
    Submodule.finrank_mono (fun _ hB => hB.1)
  have h1 : Module.finrank ℂ (symSub ρ) ≤ 1 := hle.trans (finrank_bilin_invariants_le_one ρ)
  have h1' : (Module.finrank ℂ (symSub ρ) : ℝ) ≤ 1 := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ (Module.finrank ℂ (altSub ρ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- If `ρ` is irreducible and `fsIndicator ρ = -1`, then `V` carries a nondegenerate `G`-invariant
alternating bilinear form `ω`, `2 ≤ finrank ℂ V`, and `ρ.character g⁻¹ = ρ.character g`. -/
private lemma exists_nondeg_alt_of_fsIndicator_eq_neg_one
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hfs : fsIndicator ρ = -1) :
    ∃ ω : V →ₗ[ℂ] Module.Dual ℂ V,
      (∀ g u v, ω (ρ g u) (ρ g v) = ω u v) ∧
      (∀ u v, ω v u = -ω u v) ∧
      (∀ v, v ≠ 0 → ∃ w, ω v w ≠ 0) ∧
      2 ≤ Module.finrank ℂ V ∧
      (∀ g, ρ.character g⁻¹ = ρ.character g) := by
  have hre := congrArg Complex.re (hfs.symm.trans (fsIndicator_eq_finrank_sym_sub_alt ρ))
  simp only [Complex.neg_re, Complex.one_re, Complex.sub_re, Complex.natCast_re] at hre
  have halt_pos : 0 < Module.finrank ℂ (altSub ρ) := by
    by_contra h0
    have hzero : Module.finrank ℂ (altSub ρ) = 0 := by omega
    have hsym_nonneg : (0 : ℝ) ≤ (Module.finrank ℂ (symSub ρ) : ℝ) := Nat.cast_nonneg _
    have hzero' : (Module.finrank ℂ (altSub ρ) : ℝ) = 0 := by exact_mod_cast hzero
    linarith
  have : Nontrivial (altSub ρ) := Module.finrank_pos_iff.mp halt_pos
  obtain ⟨⟨ω, hω_inv, hω_alt⟩, hω_ne⟩ := exists_ne (0 : altSub ρ)
  have hω_ne0 : ω ≠ 0 := fun h => hω_ne (Subtype.ext h)
  have hinv : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v := by
    intro g u v
    have h : bilinRep ρ g⁻¹ ω = ω := hω_inv g⁻¹
    have h' := congrArg (fun f : V →ₗ[ℂ] Module.Dual ℂ V => f u v) h
    simpa [bilinRep_apply, Module.Dual.transpose_apply] using h'
  have halt : ∀ u v, ω v u = -ω u v := by
    intro u v
    have h' := congrArg (fun f : V →ₗ[ℂ] Module.Dual ℂ V => f u v) hω_alt
    simpa [swapBilin_apply] using h'
  let hinter : Representation.IntertwiningMap ρ ρ.dual :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ.dual ω (fun g u => by
      ext v
      change ω (ρ g u) v = ω u (ρ g⁻¹ v)
      have h := hinv g⁻¹ (ρ g u) v
      have h1 : ρ g⁻¹ (ρ g u) = u := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h1] at h
      exact h.symm)
  have hω_inj : Function.Injective ω :=
    (Representation.IsIrreducible.injective_or_eq_zero hinter).resolve_right (fun h =>
      hω_ne0 (congrArg Representation.IntertwiningMap.toLinearMap h))
  have hnondeg : ∀ v, v ≠ 0 → ∃ w, ω v w ≠ 0 := by
    intro v hv
    by_contra hall
    push Not at hall
    have hzero : ω v = 0 := by ext w; exact hall w
    exact hv (hω_inj (by rw [hzero, map_zero]))
  have hfd : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) :=
    (Subspace.dual_finrank_eq).symm
  have hω_bij : Function.Bijective ω :=
    ⟨hω_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd).mp hω_inj⟩
  have hchar : ∀ g, ρ.character g⁻¹ = ρ.character g := by
    intro g
    let e : Representation.Equiv ρ ρ.dual :=
      Representation.IntertwiningMap.ofBijective hinter hω_bij
    have h := congrFun (Representation.char_iso e) g
    simpa [Representation.char_dual] using h.symm
  have hdim2 : 2 ≤ Module.finrank ℂ V := by
    have hVnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hω_ne0 (by ext u v; simp [Subsingleton.elim u 0])
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨w₀, hw₀⟩ := hnondeg v₀ hv₀
    have hvv : ω v₀ v₀ = 0 := by
      have h := halt v₀ v₀
      have h2 : (2 : ℂ) * ω v₀ v₀ = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hli : LinearIndependent ℂ ![v₀, w₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : ω v₀ (∑ i, c i • ![v₀, w₀] i) = 0 := by rw [hc, map_zero]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_smul, smul_eq_mul, hvv, mul_zero, zero_add] at h1
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hw₀
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc1,
        zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv₀
      intro i; fin_cases i <;> assumption
    have hcard := hli.fintype_card_le_finrank
    simpa using hcard
  exact ⟨ω, hinv, halt, hnondeg, hdim2, hchar⟩

/-- If a commuting set `S` of `ℂ`-endomorphisms of a finite-dimensional space `W` acts transitively
on nonzero vectors (every `0 ≠ v` reaches every `w`), then `finrank ℂ W ≤ 1`. -/
private lemma finrank_le_one_of_comm_transitive {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (S : Set (W →ₗ[ℂ] W))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A.comp B = B.comp A)
    (htrans : ∀ v : W, v ≠ 0 → ∀ w : W, ∃ A ∈ S, A v = w) :
    Module.finrank ℂ W ≤ 1 := by
  by_cases hnt : Nontrivial W
  · have hscalar : ∀ T ∈ S, ∃ lam : ℂ, ∀ w : W, T w = lam • w := by
      intro T hT
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
      have hTv₀ : T v₀ = lam • v₀ := (Module.End.mem_eigenspace_iff).mp hv₀_mem
      refine ⟨lam, fun w => ?_⟩
      obtain ⟨A, hA, rfl⟩ := htrans v₀ hv₀_ne w
      have hTA : T (A v₀) = A (T v₀) := congrArg (fun f => f v₀) (hcomm T hT A hA)
      rw [hTA, hTv₀, map_smul]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
    have hspan : Submodule.span ℂ {v₀} = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨A, hA, rfl⟩ := htrans v₀ hv₀ w
      obtain ⟨lam, hlam⟩ := hscalar A hA
      rw [hlam v₀]
      exact Submodule.smul_mem _ lam (Submodule.subset_span rfl)
    have hfr := finrank_span_singleton (K := ℂ) hv₀
    rw [hspan, finrank_top] at hfr
    exact hfr.le
  · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hnt
    simp [Module.finrank_eq_zero_of_subsingleton]

end RepTheory

section PSL2Structure

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

private abbrev F := GaloisField p n
private abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) (F p n)
private abbrev G := PSL2 p n

private noncomputable instance instFintypeF : Fintype (F p n) := Fintype.ofFinite _
private noncomputable instance instFintypeSL2 : Fintype (SL2 p n) := Fintype.ofFinite _
private noncomputable instance instFintypeG : Fintype (G p n) := Fintype.ofFinite _

/-- Quotient map `SL(2, F) →* PSL(2, F)`. -/
private def proj : SL2 p n →* G p n :=
  QuotientGroup.mk' (Subgroup.center (SL2 p n))

private lemma proj_surjective {p : ℕ} [Fact p.Prime] {n : ℕ} :
    Function.Surjective (proj p n) :=
  QuotientGroup.mk'_surjective _

/-- Construct an element of `SL(2, F)` from its four entries. -/
private def mkSL {p : ℕ} [Fact p.Prime] {n : ℕ} (a b c d : F p n) (h : a * d - b * c = 1) :
    SL2 p n :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

@[simp] private lemma mkSL_val {p : ℕ} [Fact p.Prime] {n : ℕ} (a b c d : F p n)
    (h : a * d - b * c = 1) :
    (mkSL a b c d h).1 = !![a, b; c, d] := rfl

private lemma sl2_eq_mkSL {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) :
    ∃ (a b c d : F p n) (h : a * d - b * c = 1), A = mkSL a b c d h := by
  refine ⟨A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1, ?_, ?_⟩
  · have hdet := A.2
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The center of `SL(2, F)` consists of `{I, -I}`. -/
private lemma mem_center_SL2_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) :
    A ∈ Subgroup.center (SL2 p n) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    let U₁ : SL2 p n := mkSL 1 1 0 1 (by ring)
    let L₁ : SL2 p n := mkSL 1 0 1 1 (by ring)
    have hU := Subgroup.mem_center_iff.mp hA U₁
    have hL := Subgroup.mem_center_iff.mp hA L₁
    have hU01 : (U₁ * mkSL a b c d hdet).1 0 1 = (mkSL a b c d hdet * U₁).1 0 1 := by rw [hU]
    have hU00 : (U₁ * mkSL a b c d hdet).1 0 0 = (mkSL a b c d hdet * U₁).1 0 0 := by rw [hU]
    have hL00 : (L₁ * mkSL a b c d hdet).1 0 0 = (mkSL a b c d hdet * L₁).1 0 0 := by rw [hL]
    simp only [Matrix.SpecialLinearGroup.coe_mul, U₁, L₁, mkSL_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hU01 hU00 hL00
    have hc : c = 0 := by linear_combination hU00
    have hb : b = 0 := by linear_combination -hL00
    have had : a = d := by linear_combination -hU01
    subst hc hb had
    have ha2 : (a - 1) * (a + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp ha2 with h1 | h2
    · left; ext i j
      have ha1 : a = 1 := sub_eq_zero.mp h1
      fin_cases i <;> fin_cases j <;> simp [ha1]
    · right; ext i j
      have ha1 : a = -1 := eq_neg_of_add_eq_zero_left h2
      fin_cases i <;> fin_cases j <;> simp [ha1]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro B; ext i j; simp

private lemma proj_eq_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (A B : SL2 p n) :
    proj p n A = proj p n B ↔ A = B ∨ A = -B := by
  simp only [proj, QuotientGroup.mk'_apply, QuotientGroup.eq, mem_center_SL2_iff]
  constructor
  · rintro (h | h)
    · left; exact (inv_mul_eq_one.mp h)
    · right
      have h1 : A * (A⁻¹ * B) = A * (-1) := congrArg (A * ·) h
      simp only [mul_inv_cancel_left, mul_neg, mul_one] at h1
      exact neg_eq_iff_eq_neg.mp h1.symm
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- Unipotent subgroup embedding `u : F → G`, `u x = ±[1, x; 0, 1]`. -/
private def uSL {p : ℕ} [Fact p.Prime] {n : ℕ} (x : F p n) : SL2 p n :=
  mkSL 1 x 0 1 (by ring)

private def u {p : ℕ} [Fact p.Prime] {n : ℕ} (x : F p n) : G p n :=
  proj p n (uSL x)

private lemma u_zero {p : ℕ} [Fact p.Prime] {n : ℕ} : u (p := p) (n := n) 0 = 1 := by
  change proj p n (uSL 0) = proj p n 1
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [uSL]

private lemma u_add {p : ℕ} [Fact p.Prime] {n : ℕ} (x y : F p n) :
    u (x + y) = u x * u y := by
  simp only [u, ← map_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma u_neg {p : ℕ} [Fact p.Prime] {n : ℕ} (x : F p n) :
    u (-x) = (u x)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  rw [← u_add, add_neg_cancel, u_zero]

private lemma u_injective {p : ℕ} [Fact p.Prime] {n : ℕ} :
    Function.Injective (u (p := p) (n := n)) := by
  intro x y hxy
  rw [u, u, proj_eq_iff] at hxy
  rcases hxy with h | h
  · have h01 := congrArg (fun M : SL2 p n => M.1 0 1) h
    simpa [uSL] using h01
  · have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
    have h01 := congrArg (fun M : SL2 p n => M.1 0 1) h
    simp [uSL] at h00 h01
    -- Here 1 = -1 (char 2), so y = -y = x
    have hchar : (1 : F p n) + 1 = 0 := by linear_combination h00
    have : x + y = 0 := by linear_combination h01
    have h2y : y + y = 0 := by
      calc y + y = (1 + 1) * y := by ring
        _ = 0 := by rw [hchar, zero_mul]
    linear_combination this - h2y

/-- Weyl element `w = ±[0, 1; -1, 0] ∈ PSL(2, F)`. -/
private def wSL {p : ℕ} [Fact p.Prime] {n : ℕ} : SL2 p n :=
  mkSL 0 1 (-1) 0 (by ring)

private def w {p : ℕ} [Fact p.Prime] {n : ℕ} : G p n :=
  proj p n wSL

private lemma w_mul_w {p : ℕ} [Fact p.Prime] {n : ℕ} :
    w (p := p) (n := n) * w = 1 := by
  rw [w, ← map_mul, ← map_one (proj p n), proj_eq_iff]
  right; ext i j; fin_cases i <;> fin_cases j <;> simp [wSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma w_inv {p : ℕ} [Fact p.Prime] {n : ℕ} :
    (w (p := p) (n := n))⁻¹ = w := by
  exact inv_eq_of_mul_eq_one_right w_mul_w

/-- Split torus map `t : Fˣ →* PSL(2, F)`, `t a = ±[a, 0; 0, a⁻¹]`. -/
private def tSL {p : ℕ} [Fact p.Prime] {n : ℕ} (a : (F p n)ˣ) : SL2 p n :=
  mkSL a.1 0 0 a⁻¹.1 (by simp)

private def t {p : ℕ} [Fact p.Prime] {n : ℕ} : (F p n)ˣ →* G p n where
  toFun a := proj p n (tSL a)
  map_one' := by
    change proj p n (tSL 1) = proj p n 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [tSL]
  map_mul' a b := by
    change proj p n (tSL (a * b)) = proj p n (tSL a) * proj p n (tSL b)
    rw [← map_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [tSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma t_eq_one_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (a : (F p n)ˣ) :
    t a = 1 ↔ a = 1 ∨ a = -1 := by
  change proj p n (tSL a) = proj p n 1 ↔ _
  rw [proj_eq_iff]
  constructor
  · rintro (h | h)
    · left; ext
      have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
      simpa [tSL] using h00
    · right; ext
      have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
      simpa [tSL] using h00
  · rintro (rfl | rfl)
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [tSL]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [tSL]

private lemma t_conj_u {p : ℕ} [Fact p.Prime] {n : ℕ} (a : (F p n)ˣ) (x : F p n) :
    t a * u x * (t a)⁻¹ = u ((a : F p n) ^ 2 * x) := by
  change proj p n (tSL a) * proj p n (uSL x) * (proj p n (tSL a))⁻¹ = proj p n (uSL _)
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  have hinv : (tSL a)⁻¹ = tSL a⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> simp [tSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tSL, uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, sq]
  ring

private lemma w_conj_t {p : ℕ} [Fact p.Prime] {n : ℕ} (a : (F p n)ˣ) :
    w * t a * w⁻¹ = (t a)⁻¹ := by
  rw [w_inv]
  change proj p n wSL * proj p n (tSL a) * proj p n wSL = (proj p n (tSL a))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul, proj_eq_iff]
  right
  have hinv : (tSL a)⁻¹ = tSL a⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> simp [tSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [wSL, tSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Bruhat factorization for `c ≠ 0`: `[a, b; c, d] = u(a/c) * [0, -1/c; c, 0] * u(d/c)`. -/
private lemma bruhat_SL2 {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c d : F p n}
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    mkSL a b c d hdet =
      uSL (a / c) * mkSL 0 (-(c⁻¹)) c 0 (by field_simp; ring) * uSL (d / c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · have hb : b = (a * d - 1) / c := by
      field_simp; linear_combination -hdet
    rw [hb]; field_simp; ring
  · field_simp

/-- Any normal subgroup of `PSL(2, F)` containing all `u x` equals `⊤`. -/
private lemma eq_top_of_normal_contains_u {p : ℕ} [Fact p.Prime] {n : ℕ}
    (N : Subgroup (G p n)) [N.Normal] (hu : ∀ x : F p n, u x ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
  have hanti : ∀ (c : F p n) (hc : c ≠ 0),
      proj p n (mkSL 0 (-(c⁻¹)) c 0 (by field_simp; ring)) ∈ N := by
    intro c hc
    have hfac : mkSL 0 (-(c⁻¹)) c 0 (by field_simp; ring) =
        uSL (-(c⁻¹)) * (wSL⁻¹ * uSL (-c) * wSL) * uSL (-(c⁻¹)) := by
      have hwinv : (wSL (p := p) (n := n))⁻¹ = mkSL 0 (-1) 1 0 (by ring) := by
        apply inv_eq_of_mul_eq_one_right
        ext i j; fin_cases i <;> fin_cases j <;> simp [wSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hwinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [uSL, wSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc]
    rw [hfac, map_mul, map_mul, map_mul, map_mul, map_inv]
    refine N.mul_mem (N.mul_mem (hu _) ?_) (hu _)
    have hconj := Subgroup.Normal.conj_mem (inferInstance : N.Normal) (u (-c)) (hu (-c)) w⁻¹
    simpa [u, w] using hconj
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := by intro h; simp [h] at hdet
    have hw_in : w (p := p) (n := n) ∈ N := by
      have := hanti (-1) (by simp)
      have heq : mkSL (0 : F p n) (-((-1 : F p n)⁻¹)) (-1) 0 (by field_simp; ring) = wSL := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [wSL]
      rwa [heq] at this
    have hprod : mkSL a b 0 d hdet = wSL⁻¹ * mkSL 0 d (-a) (-b) (by linear_combination hdet) := by
      have hwinv : (wSL (p := p) (n := n))⁻¹ = mkSL 0 (-1) 1 0 (by ring) := by
        apply inv_eq_of_mul_eq_one_right
        ext i j; fin_cases i <;> fin_cases j <;> simp [wSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hwinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hprod, map_mul, map_inv]
    refine N.mul_mem (N.inv_mem hw_in) ?_
    rw [bruhat_SL2 _ (neg_ne_zero.mpr ha), map_mul, map_mul]
    exact N.mul_mem (N.mul_mem (hu _) (hanti (-a) (neg_ne_zero.mpr ha))) (hu _)
  · rw [bruhat_SL2 hdet hc, map_mul, map_mul]
    exact N.mul_mem (N.mul_mem (hu _) (hanti c hc)) (hu _)

/-- Anti-transpose anti-involution on `SL(2, F)`: `[a, b; c, d] ↦ [d, b; c, a]`. -/
private def tauSL {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) : SL2 p n :=
  mkSL (A.1 1 1) (A.1 0 1) (A.1 1 0) (A.1 0 0) (by
    have hdet := A.2; simp only [Matrix.det_fin_two] at hdet; linear_combination hdet)

private lemma tauSL_mul {p : ℕ} [Fact p.Prime] {n : ℕ} (A B : SL2 p n) :
    tauSL (A * B) = tauSL B * tauSL A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tauSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma tauSL_tauSL {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) :
    tauSL (tauSL A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauSL]

private lemma tauSL_neg {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) :
    tauSL (-A) = -tauSL A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tauSL, Matrix.SpecialLinearGroup.coe_neg]

/-- Anti-transpose anti-involution on `PSL(2, F)`. -/
private def tau {p : ℕ} [Fact p.Prime] {n : ℕ} : G p n → G p n :=
  Quotient.lift (fun A => proj p n (tauSL A)) (fun A B h => by
    have h' : proj p n A = proj p n B := Quotient.sound h
    rw [proj_eq_iff] at h' ⊢
    rcases h' with rfl | rfl
    · left; rfl
    · right; exact tauSL_neg B)

@[simp] private lemma tau_proj {p : ℕ} [Fact p.Prime] {n : ℕ} (A : SL2 p n) :
    tau (proj p n A) = proj p n (tauSL A) := rfl

private lemma tau_mul {p : ℕ} [Fact p.Prime] {n : ℕ} (g h : G p n) :
    tau (g * h) = tau h * tau g := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨B, rfl⟩ := proj_surjective h
  change proj p n (tauSL (A * B)) = proj p n (tauSL B) * proj p n (tauSL A)
  rw [← map_mul, tauSL_mul]

private lemma tau_tau {p : ℕ} [Fact p.Prime] {n : ℕ} (g : G p n) :
    tau (tau g) = g := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  change proj p n (tauSL (tauSL A)) = proj p n A
  rw [tauSL_tauSL]

private lemma tau_u {p : ℕ} [Fact p.Prime] {n : ℕ} (x : F p n) :
    tau (u x) = u x := by
  exact congrArg (proj p n) (by ext i j; fin_cases i <;> fin_cases j <;> simp [tauSL, uSL])

/-- Exact cardinality of `SL(2, F)` is `q * (q - 1) * (q + 1)`. -/
private lemma card_SL2 {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    Fintype.card (SL2 p n) = Fintype.card (F p n) * (Fintype.card (F p n) - 1) *
      (Fintype.card (F p n) + 1) := by
  classical
  set q := Fintype.card (F p n)
  have hq : 2 ≤ q := by
    have hc : q = p ^ n := by dsimp [q]; rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn.ne'
    have hp2 : 2 ≤ p := hp.out.two_le
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
      _ = q := hc.symm
  -- Bijection between SL2 and {(c, d) ≠ (0, 0)} × F
  let S := {cd : F p n × F p n // cd ≠ (0, 0)}
  have hcardS : Fintype.card S = q * q - 1 := by
    have h1 := Fintype.card_subtype_compl (fun cd : F p n × F p n => cd = (0, 0))
    have h2 : Fintype.card {cd : F p n × F p n // cd = (0, 0)} = 1 := Fintype.card_unique
    rw [h2, Fintype.card_prod] at h1
    exact h1
  let e : SL2 p n ≃ S × F p n :=
    { toFun := fun A =>
        (⟨(A.1 1 0, A.1 1 1), by
          intro h
          have h10 : A.1 1 0 = 0 := congrArg Prod.fst h
          have h11 : A.1 1 1 = 0 := congrArg Prod.snd h
          have hdet : A.1.det = 1 := A.2
          rw [Matrix.det_fin_two, h10, h11] at hdet
          simp at hdet⟩,
         if A.1 1 1 ≠ 0 then A.1 0 1 else A.1 0 0)
      invFun := fun ⟨⟨⟨c, d⟩, hcd⟩, s⟩ =>
        if hd : d ≠ 0 then
          mkSL ((1 + s * c) / d) s c d (by field_simp; ring)
        else
          have hc : c ≠ 0 := by
            intro hc0; apply hcd; ext
            · exact hc0
            · exact not_not.mp hd
          mkSL s ((s * d - 1) / c) c d (by field_simp; ring)
      left_inv := fun A => by
        obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
        by_cases hd : d ≠ 0
        · simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
          have : (1 + b * c) / d = a := by field_simp; linear_combination -hdet
          exact this
        · have hd0 : d = 0 := not_not.mp hd
          have hc : c ≠ 0 := by intro hc0; simp [hc0, hd0] at hdet
          simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, hd, ↓reduceIte, ↓reduceDIte]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd0]
          have : -1 / c = b := by field_simp; linear_combination hdet - a * hd0
          exact this
      right_inv := fun ⟨⟨⟨c, d⟩, hcd⟩, s⟩ => by
        by_cases hd : d ≠ 0
        · simp [hd]
        · simp [hd] }
  rw [Fintype.card_congr e, Fintype.card_prod, hcardS]
  zify [show 1 ≤ q by omega, show 1 ≤ q * q by nlinarith]
  ring

/-- For odd `p`, `Nat.card (PSL2 p n) = q * (q - 1) * (q + 1) / 2`. -/
private lemma card_PSL2_odd {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) (hp2 : p ≠ 2) :
    Nat.card (G p n) = Fintype.card (F p n) * (Fintype.card (F p n) - 1) *
      (Fintype.card (F p n) + 1) / 2 := by
  classical
  have hneg_ne : (-1 : SL2 p n) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    have h2 : (2 : F p n) = 0 := by linear_combination -h00
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  have hcent : Fintype.card (Subgroup.center (SL2 p n)) = 2 := by
    have hset : (Finset.univ : Finset (Subgroup.center (SL2 p n))).map
        ⟨Subtype.val, Subtype.val_injective⟩ = {1, -1} := by
      ext A
      simp [mem_center_SL2_iff]
    have h1 := congrArg Finset.card hset
    rw [Finset.card_map, Finset.card_univ, Finset.card_pair (Ne.symm hneg_ne)] at h1
    exact h1
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 p n))
  simp only [Nat.card_eq_fintype_card] at hlag
  rw [hcent, card_SL2 hn] at hlag
  change Fintype.card (F p n) * (Fintype.card (F p n) - 1) * (Fintype.card (F p n) + 1) =
      Fintype.card (G p n) * 2 at hlag
  change Nat.card (G p n) = _
  rw [Nat.card_eq_fintype_card]
  omega

end PSL2Structure

section AdditiveCharsAndGelfandGraev

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- A fixed `ZMod p`-basis of `F p n = GaloisField p n`. -/
private noncomputable def basisF (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    Module.Basis (Fin n) (ZMod p) (F p n) := by
  have hfr : Module.finrank (ZMod p) (F p n) = n := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F p n)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne'] at hcard
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard.symm
  exact (Module.finBasis (ZMod p) (F p n)).reindex (finCongr hfr)

/-- Standard nontrivial additive character `ψ₀ : F p n → ℂ` using the 0-th coordinate. -/
private noncomputable def psi0 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (x : F p n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((basisF p n hn).repr x ⟨0, hn⟩).val : ℂ) / (p : ℂ))

/-- Parameterized additive characters `psi c x = psi0 (c * x)` on `F p n`. -/
private noncomputable def psi (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c x : F p n) : ℂ :=
  psi0 p n hn (c * x)

private lemma psi0_zero (hn : 0 < n) : psi0 p n hn 0 = 1 := by
  simp [psi0]

private lemma psi0_add (hn : 0 < n) (x y : F p n) :
    psi0 p n hn (x + y) = psi0 p n hn x * psi0 p n hn y := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp only [psi0, map_add, Finsupp.add_apply, ← Complex.exp_add]
  have hval : (((basisF p n hn).repr x ⟨0, hn⟩ + (basisF p n hn).repr y ⟨0, hn⟩).val : ℕ) =
      (((basisF p n hn).repr x ⟨0, hn⟩).val + ((basisF p n hn).repr y ⟨0, hn⟩).val) % p :=
    ZMod.val_add _ _
  set a := ((basisF p n hn).repr x ⟨0, hn⟩).val
  set b := ((basisF p n hn).repr y ⟨0, hn⟩).val
  set q := (a + b) / p
  have hdiv : (((a + b) % p : ℕ) : ℂ) = (a : ℂ) + (b : ℂ) - (p : ℂ) * (q : ℂ) := by
    have hnat := Nat.mod_add_div (a + b) p
    have hcast : (((a + b) % p + p * q : ℕ) : ℂ) = ((a + b : ℕ) : ℂ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linear_combination hcast
  rw [hval, hdiv]
  have hexp :
      2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) - (p : ℂ) * (q : ℂ)) / (p : ℂ) =
      2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (b : ℂ) / (p : ℂ) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ)), mul_one]

private lemma psi_zero_left (hn : 0 < n) (x : F p n) : psi p n hn 0 x = 1 := by
  simp [psi, psi0_zero]

private lemma psi_zero_right (hn : 0 < n) (c : F p n) : psi p n hn c 0 = 1 := by
  simp [psi, psi0_zero]

private lemma psi_add_right (hn : 0 < n) (c x y : F p n) :
    psi p n hn c (x + y) = psi p n hn c x * psi p n hn c y := by
  simp only [psi, mul_add, psi0_add]

private lemma psi_add_left (hn : 0 < n) (c d x : F p n) :
    psi p n hn (c + d) x = psi p n hn c x * psi p n hn d x := by
  simp only [psi, add_mul, psi0_add]

private lemma psi_neg_right (hn : 0 < n) (c x : F p n) :
    psi p n hn c (-x) = (psi p n hn c x)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  rw [← psi_add_right, add_neg_cancel, psi_zero_right]

private lemma psi_ne_zero (hn : 0 < n) (c x : F p n) : psi p n hn c x ≠ 0 :=
  Complex.exp_ne_zero _

private lemma psi_comm (hn : 0 < n) (c x : F p n) : psi p n hn c x = psi p n hn x c := by
  simp [psi, mul_comm]

private lemma exists_psi_ne_one (hn : 0 < n) {c : F p n} (hc : c ≠ 0) :
    ∃ x : F p n, psi p n hn c x ≠ 1 := by
  refine ⟨c⁻¹ * basisF p n hn ⟨0, hn⟩, ?_⟩
  simp only [psi, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, psi0, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [h1val, Nat.cast_one, mul_one]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hk1 : (k : ℂ) * (p : ℂ) = 1 := by
    have h1 : (2 * Real.pi * Complex.I) * (p : ℂ)⁻¹ = (2 * Real.pi * Complex.I) * (k : ℂ) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hk
    have h2 : (p : ℂ)⁻¹ = (k : ℂ) := mul_left_cancel₀ hpi h1
    rw [← h2, inv_mul_cancel₀ hp0]
  have hk_int : k * (p : ℤ) = 1 := by exact_mod_cast hk1
  have hp_dvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hp_le : p ≤ 1 := by
    have := Int.le_of_dvd (by norm_num) hp_dvd
    omega
  exact absurd hp_le (by have := hp.out.two_le; omega)

private lemma sum_psi_right (hn : 0 < n) (c : F p n) :
    ∑ x : F p n, psi p n hn c x = if c = 0 then (Fintype.card (F p n) : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [psi_zero_left]
  · obtain ⟨x₀, hx₀⟩ := exists_psi_ne_one hn hc
    have hshift : psi p n hn c x₀ * ∑ x : F p n, psi p n hn c x =
        ∑ x : F p n, psi p n hn c x := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x => ?_
      simp [psi_add_right]
    have hmul : (psi p n hn c x₀ - 1) * ∑ x : F p n, psi p n hn c x = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx₀)

private lemma sum_psi_left (hn : 0 < n) (x : F p n) :
    ∑ c : F p n, psi p n hn c x = if x = 0 then (Fintype.card (F p n) : ℂ) else 0 := by
  simp_rw [psi_comm]
  exact sum_psi_right hn x

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Projection onto the `psi c`-isotypic subspace for `U`. -/
private noncomputable def projU (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c : F p n) :
    V →ₗ[ℂ] V :=
  (Fintype.card (F p n) : ℂ)⁻¹ • ∑ x : F p n, (psi p n hn c x)⁻¹ • ρ (u x)

/-- The `psi c`-isotypic subspace `V_c = {v | ∀ x, ρ (u x) v = psi c x • v}`. -/
private noncomputable def unipSpace (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c : F p n) :
    Submodule ℂ V :=
  LinearMap.range (projU hn ρ c)

private lemma projU_apply (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c : F p n) (v : V) :
    projU hn ρ c v = (Fintype.card (F p n) : ℂ)⁻¹ • ∑ x : F p n, (psi p n hn c x)⁻¹ • ρ (u x) v := by
  simp [projU, LinearMap.smul_apply, LinearMap.sum_apply]

private lemma rho_u_comp_projU (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c x : F p n) :
    (ρ (u x)).comp (projU hn ρ c) = psi p n hn c x • projU hn ρ c := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, projU_apply, map_smul, map_sum,
    smul_comm (psi p n hn c x)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_addLeft, ← Module.End.mul_apply, ← map_mul, ← u_add, smul_smul]
  congr 1
  rw [psi_add_right, mul_inv]
  have hne := psi_ne_zero hn c x
  field_simp

private lemma projU_comp_rho_u (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c x : F p n) :
    (projU hn ρ c).comp (ρ (u x)) = psi p n hn c x • projU hn ρ c := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, projU_apply,
    smul_comm (psi p n hn c x)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun y => ?_
  simp only [Equiv.coe_addRight, ← Module.End.mul_apply, ← map_mul, ← u_add, smul_smul]
  congr 1
  rw [psi_add_right, mul_inv]
  have hne := psi_ne_zero hn c x
  field_simp

private lemma projU_comp_projU (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c d : F p n) :
    (projU hn ρ c).comp (projU hn ρ d) = if c = d then projU hn ρ c else 0 := by
  have hq : (Fintype.card (F p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext v
  simp only [LinearMap.comp_apply]
  rw [projU_apply hn ρ d v]
  simp only [map_smul, map_sum]
  have hterm : ∀ x : F p n, (projU hn ρ c) (ρ (u x) v) = psi p n hn c x • projU hn ρ c v :=
    fun x => congrArg (fun f => f v) (projU_comp_rho_u hn ρ c x)
  simp_rw [hterm, smul_smul, ← Finset.sum_smul]
  have hsum : ∑ x : F p n, (psi p n hn d x)⁻¹ * psi p n hn c x =
      if c = d then (Fintype.card (F p n) : ℂ) else 0 := by
    have heq : ∀ x : F p n, (psi p n hn d x)⁻¹ * psi p n hn c x = psi p n hn (c - d) x := by
      intro x
      rw [sub_eq_add_neg, psi_add_left, mul_comm]
      congr 1
      rw [psi_comm hn d x, ← psi_neg_right, psi_comm hn x (-d)]
    simp_rw [heq, sum_psi_right hn (c - d), sub_eq_zero]
  rw [hsum]
  split_ifs with hcd
  · subst hcd; rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  · simp

private lemma sum_projU (hn : 0 < n) (ρ : Representation ℂ (G p n) V) :
    ∑ c : F p n, projU hn ρ c = LinearMap.id := by
  have hq : (Fintype.card (F p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext v
  simp only [LinearMap.sum_apply, projU_apply, LinearMap.id_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hsum : ∀ x : F p n, ∑ c : F p n, (psi p n hn c x)⁻¹ =
      if x = 0 then (Fintype.card (F p n) : ℂ) else 0 := by
    intro x
    simp_rw [← psi_neg_right]
    rw [sum_psi_left hn (-x), neg_eq_zero]
  simp_rw [hsum]
  simp [u_zero, hq]

private lemma mem_unipSpace_iff (hn : 0 < n) (ρ : Representation ℂ (G p n) V) (c : F p n) (v : V) :
    v ∈ unipSpace hn ρ c ↔ ∀ x : F p n, ρ (u x) v = psi p n hn c x • v := by
  have hq : (Fintype.card (F p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rintro ⟨w, rfl⟩ x
    exact congrArg (fun f => f w) (rho_u_comp_projU hn ρ c x)
  · intro hv
    refine ⟨v, ?_⟩
    rw [projU_apply]
    simp_rw [hv, smul_smul, inv_mul_cancel₀ (psi_ne_zero hn c _), one_smul,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hq, one_smul]

variable [FiniteDimensional ℂ V]

/-- Gelfand-Graev / Whittaker multiplicity-one theorem for `PSL(2, q)`:
for every `c ≠ 0` and every irreducible `ρ`, `finrank ℂ (unipSpace hn ρ c) ≤ 1`. -/
private lemma finrank_unipSpace_le_one (hn : 0 < n) (ρ : Representation ℂ (G p n) V)
    [ρ.IsIrreducible] {c : F p n} (hc : c ≠ 0) :
    Module.finrank ℂ (unipSpace hn ρ c) ≤ 1 := by
  classical
  -- Hecke functions f : G → ℂ with f (u x * g * u y) = (psi c x)⁻¹ * (psi c y)⁻¹ * f g
  let isHecke (f : G p n → ℂ) : Prop :=
    ∀ x y : F p n, ∀ g : G p n, f (u x * g * u y) = (psi p n hn c x)⁻¹ * (psi p n hn c y)⁻¹ * f g
  have hhecke_tau : ∀ f : G p n → ℂ, isHecke f → ∀ g : G p n, f (tau g) = f g := by
    intro f hf g
    obtain ⟨A, rfl⟩ := proj_surjective g
    obtain ⟨a, b, r, d, hdet, rfl⟩ := sl2_eq_mkSL A
    by_cases hr : r = 0
    · subst hr
      by_cases ha2 : a ^ 2 = 1
      · have hpm : a = 1 ∨ a = -1 := by
          have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
          rcases mul_eq_zero.mp this with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        have hd : d = a := by
          rcases hpm with rfl | rfl
          · simpa using hdet
          · simp at hdet; linear_combination -hdet
        have hfix : tauSL (mkSL a b 0 d hdet) = mkSL a b 0 d hdet := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [tauSL, hd]
        rw [tau_proj, hfix]
      · -- Both f g = 0 and f (tau g) = 0 because a² ≠ 1
        have hzero : ∀ (α β δ : F p n) (hd' : α * δ - β * 0 = 1), α ^ 2 ≠ 1 →
            f (proj p n (mkSL α β 0 δ hd')) = 0 := by
          intro α β δ hd' hα2
          have hα0 : α ≠ 0 := by intro h; simp [h] at hd'
          have hδ : δ = α⁻¹ := by
            have : α * δ = 1 := by simpa using hd'
            exact eq_inv_of_mul_eq_one_right this
          have hconj : ∀ x : F p n,
              proj p n (mkSL α β 0 δ hd') * u x = u (α ^ 2 * x) * proj p n (mkSL α β 0 δ hd') := by
            intro x
            change proj p n _ * proj p n (uSL x) = proj p n (uSL _) * proj p n _
            rw [← map_mul, ← map_mul]
            congr 1; ext i j; fin_cases i <;> fin_cases j <;>
              simp [uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ, sq]; field_simp; ring
          obtain ⟨x, hx⟩ := exists_psi_ne_one hn (mul_ne_zero hc (sub_ne_zero.mpr hα2))
          have h1 := hf 0 x (proj p n (mkSL α β 0 δ hd'))
          have h2 := hf (α ^ 2 * x) 0 (proj p n (mkSL α β 0 δ hd'))
          simp only [u_zero, one_mul, mul_one, psi_zero_right, inv_one] at h1 h2
          rw [hconj x] at h1
          have heq : (psi p n hn c x)⁻¹ * f (proj p n (mkSL α β 0 δ hd')) =
              (psi p n hn c (α ^ 2 * x))⁻¹ * f (proj p n (mkSL α β 0 δ hd')) := by
            rw [← h1, ← h2]
          have hne_psi : (psi p n hn c x)⁻¹ ≠ (psi p n hn c (α ^ 2 * x))⁻¹ := by
            intro heq'
            have heq'' := inv_injective heq'
            apply hx
            have h3 : psi p n hn (c * (α ^ 2 - 1)) x =
                psi p n hn c (α ^ 2 * x) * (psi p n hn c x)⁻¹ := by
              rw [← psi_neg_right, ← psi_add_right]
              simp only [psi]; congr 1; ring
            rw [h3, ← heq'', mul_inv_cancel₀ (psi_ne_zero hn c x)]
          have hmul : ((psi p n hn c x)⁻¹ - (psi p n hn c (α ^ 2 * x))⁻¹) *
              f (proj p n (mkSL α β 0 δ hd')) = 0 := by linear_combination heq
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne_psi)
        have hd2 : d ^ 2 ≠ 1 := by
          have had : a * d = 1 := by simpa using hdet
          intro hd2
          apply ha2
          calc a ^ 2 = a ^ 2 * 1 := (mul_one _).symm
            _ = a ^ 2 * d ^ 2 := by rw [hd2]
            _ = (a * d) ^ 2 := by ring
            _ = 1 := by rw [had, one_pow]
        rw [tau_proj]
        have h1 := hzero a b d hdet ha2
        have h2 : f (proj p n (tauSL (mkSL a b 0 d hdet))) = 0 := by
          simpa [tauSL] using hzero d b a (by linear_combination hdet) hd2
        rw [h1, h2]
    · -- r ≠ 0: Bruhat factorization
      let M : SL2 p n := mkSL 0 (-(r⁻¹)) r 0 (by field_simp; ring)
      have hM_tau : tauSL M = M := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [tauSL, M]
      have hbr : proj p n (mkSL a b r d hdet) = u (a / r) * proj p n M * u (d / r) := by
        rw [bruhat_SL2 hdet hr, map_mul, map_mul]; rfl
      rw [hbr, tau_mul, tau_mul, tau_u, tau_u, tau_proj, hM_tau, ← mul_assoc, hf, hf]
      ring
  -- Action of a Hecke function on unipSpace hn ρ c
  let act (f : G p n → ℂ) (hf : isHecke f) : unipSpace hn ρ c →ₗ[ℂ] unipSpace hn ρ c :=
    { toFun := fun v =>
        ⟨∑ g : G p n, f g • ρ g v.1, by
          rw [mem_unipSpace_iff]
          intro x
          rw [map_sum, Finset.smul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft (u x)) _ _ fun g => ?_
          simp only [Equiv.coe_mulLeft, map_smul, ← Module.End.mul_apply, ← map_mul, smul_smul]
          have hfx := hf x 0 g
          simp only [u_zero, mul_one, psi_zero_right, inv_one] at hfx
          rw [hfx]
          congr 1
          have hne := psi_ne_zero hn c x
          field_simp⟩
      map_add' := fun _ _ => by ext; simp [Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext; change ∑ g, f g • ρ g (r • v.1) = r • ∑ g, f g • ρ g v.1
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_comm] }
  -- Convolution of two Hecke functions is Hecke and commutative
  let conv (f₁ f₂ : G p n → ℂ) : G p n → ℂ := fun g => ∑ x : G p n, f₁ x * f₂ (x⁻¹ * g)
  have hconv_hecke_fn : ∀ f₁ f₂, isHecke f₁ → isHecke f₂ → isHecke (conv f₁ f₂) := by
    intro f₁ f₂ hf₁ hf₂ x y z
    simp only [conv]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (u x)⁻¹) _ _ fun t => ?_
    simp only [Equiv.coe_mulLeft]
    have h1 := hf₁ (-x) 0 t
    simp only [u_neg, u_zero, mul_one, psi_zero_right, inv_one, psi_neg_right, inv_inv] at h1
    have harg : ((u x)⁻¹ * t)⁻¹ * z = t⁻¹ * (u x * z) := by group
    rw [harg]
    have h2 := hf₂ 0 y (t⁻¹ * (u x * z))
    simp only [u_zero, one_mul, psi_zero_right, inv_one] at h2
    have harg2 : t⁻¹ * (u x * z * u y) = t⁻¹ * (u x * z) * u y := by group
    rw [harg2, h1, h2]
    have hne := psi_ne_zero hn c x
    field_simp
  have hact_comp : ∀ f₁ f₂ (hf₁ : isHecke f₁) (hf₂ : isHecke f₂)
      (h12 : isHecke (conv f₁ f₂)),
      (act f₁ hf₁).comp (act f₂ hf₂) = act (conv f₁ f₂) h12 := by
    intro f₁ f₂ hf₁ hf₂ h12
    ext ⟨v, hv⟩
    simp only [LinearMap.comp_apply, act, LinearMap.coe_mk, AddHom.coe_mk, conv]
    simp_rw [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, ← Module.End.mul_apply,
      ← map_mul, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
    simp [Equiv.coe_mulLeft]
  have hconv_comm : ∀ f₁ f₂, isHecke f₁ → isHecke f₂ → conv f₁ f₂ = conv f₂ f₁ := by
    intro f₁ f₂ hf₁ hf₂
    have hconv_hecke := hconv_hecke_fn f₁ f₂ hf₁ hf₂
    have htau_one : tau (1 : G p n) = 1 := by
      change proj p n (tauSL 1) = proj p n 1
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [tauSL]
    have htau_inv : ∀ x : G p n, tau x⁻¹ = (tau x)⁻¹ := fun x => by
      symm; apply inv_eq_of_mul_eq_one_right
      rw [← tau_mul, inv_mul_cancel, htau_one]
    funext g
    rw [← hhecke_tau (conv f₁ f₂) hconv_hecke g]
    simp only [conv]
    let e_sw : G p n ≃ G p n := ⟨fun x => g * (tau x)⁻¹, fun y => tau (y⁻¹ * g),
      fun x => by dsimp only; rw [mul_inv_rev, inv_inv, inv_mul_cancel_right, tau_tau],
      fun y => by dsimp only; rw [tau_tau, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
    refine Fintype.sum_equiv e_sw _ _ fun x => ?_
    simp only [e_sw, Equiv.coe_fn_mk]
    have h1 : (g * (tau x)⁻¹)⁻¹ * g = tau x := by
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    have h2 : tau (g * (tau x)⁻¹) = x⁻¹ * tau g := by
      rw [tau_mul, htau_inv, tau_tau]
    rw [h1, hhecke_tau f₁ hf₁ x, ← hhecke_tau f₂ hf₂ (g * (tau x)⁻¹), h2, mul_comm]
  let S : Set (unipSpace hn ρ c →ₗ[ℂ] unipSpace hn ρ c) :=
    {T | ∃ (f : G p n → ℂ) (hf : isHecke f), T = act f hf}
  apply finrank_le_one_of_comm_transitive S
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    have h12 := hconv_hecke_fn f₁ f₂ hf₁ hf₂
    have h21 : isHecke (conv f₂ f₁) := by rw [← hconv_comm f₁ f₂ hf₁ hf₂]; exact h12
    rw [hact_comp f₁ f₂ hf₁ hf₂ h12, hact_comp f₂ f₁ hf₂ hf₁ h21]
    congr 1; exact hconv_comm f₁ f₂ hf₁ hf₂
  · rintro ⟨v, hv⟩ hv_ne ⟨w, hw⟩
    have hv_ne0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    let spanGv : Subrepresentation ρ :=
      { toSubmodule := Submodule.span ℂ (Set.range fun g : G p n => ρ g v)
        apply_mem_toSubmodule := fun g x hx => by
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
          rintro _ ⟨h, rfl⟩
          exact Submodule.subset_span ⟨g * h, by simp⟩ }
    have hne_bot : spanGv ≠ ⊥ := by
      intro hbot
      have hv_mem : v ∈ spanGv.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
      rw [hbot] at hv_mem
      exact hv_ne0 ((Submodule.mem_bot ℂ).mp hv_mem)
    have htop : spanGv = ⊤ := (eq_bot_or_eq_top spanGv).resolve_left hne_bot
    have hw_mem : w ∈ Submodule.span ℂ (Set.range fun g : G p n => ρ g v) := by
      change w ∈ spanGv.toSubmodule; rw [htop]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨a, ha⟩ := hw_mem
    have hq : (Fintype.card (F p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let f : G p n → ℂ := fun g =>
      ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ *
        ∑ x : F p n, ∑ y : F p n, psi p n hn c x * psi p n hn c y * a (u x * g * u y)
    have hf : isHecke f := by
      intro x₀ y₀ g
      simp only [f]
      have hmul : (psi p n hn c x₀)⁻¹ * (psi p n hn c y₀)⁻¹ *
          (((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ *
            ∑ x : F p n, ∑ y : F p n, psi p n hn c x * psi p n hn c y * a (u x * g * u y)) =
          ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ *
            ∑ x : F p n, ∑ y : F p n,
              (psi p n hn c x₀)⁻¹ * psi p n hn c x * ((psi p n hn c y₀)⁻¹ * psi p n hn c y) *
                a (u x * g * u y) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hmul]; congr 1
      refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x => ?_
      refine Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun y => ?_
      simp only [Equiv.coe_addLeft, Equiv.coe_addRight, psi_add_right]
      have harg : u x * (u x₀ * g * u y₀) * u y = u (x₀ + x) * g * u (y + y₀) := by
        calc u x * (u x₀ * g * u y₀) * u y
            = (u x * u x₀) * g * (u y₀ * u y) := by group
          _ = u (x + x₀) * g * u (y₀ + y) := by rw [← u_add, ← u_add]
          _ = u (x₀ + x) * g * u (y + y₀) := by rw [add_comm x x₀, add_comm y₀ y]
      rw [← harg]
      have h1 := psi_ne_zero hn c x₀
      have h2 := psi_ne_zero hn c y₀
      field_simp
    refine ⟨act f hf, ⟨f, hf, rfl⟩, ?_⟩
    ext
    change ∑ g : G p n, f g • ρ g v = w
    have hv_u : ∀ y : F p n, ρ (u y) v = psi p n hn c y • v := (mem_unipSpace_iff hn ρ c v).mp hv
    have hw_u : ∀ x : F p n, ρ (u x) w = psi p n hn c x • w := (mem_unipSpace_iff hn ρ c w).mp hw
    have hcalc : ∑ g : G p n, f g • ρ g v = projU hn ρ c w := by
      have h1 : ∑ g : G p n, f g • ρ g v =
          ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ •
            ∑ x : F p n, ∑ y : F p n,
              ∑ g : G p n, (psi p n hn c x * psi p n hn c y * a (u x * g * u y)) • ρ g v := by
        calc ∑ g : G p n, f g • ρ g v
            = ∑ g : G p n, ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ •
                ∑ x : F p n, ∑ y : F p n,
                  (psi p n hn c x * psi p n hn c y * a (u x * g * u y)) • ρ g v := by
              refine Finset.sum_congr rfl fun g _ => ?_
              simp only [f, mul_smul, Finset.sum_smul]
          _ = ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ •
                ∑ g : G p n, ∑ x : F p n, ∑ y : F p n,
                  (psi p n hn c x * psi p n hn c y * a (u x * g * u y)) • ρ g v := by
              rw [← Finset.smul_sum]
          _ = ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ •
                ∑ x : F p n, ∑ y : F p n, ∑ g : G p n,
                  (psi p n hn c x * psi p n hn c y * a (u x * g * u y)) • ρ g v := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [h1]
      have h2 : ∀ x y : F p n,
          ∑ g : G p n, (psi p n hn c x * psi p n hn c y * a (u x * g * u y)) • ρ g v =
          psi p n hn c x • ρ (u (-x)) w := by
        intro x y
        rw [← ha, map_sum, Finset.smul_sum]
        refine Fintype.sum_equiv
            ((Equiv.mulRight (u y)).trans (Equiv.mulLeft (u x))) _ _ fun g => ?_
        simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft,
          map_smul, ← Module.End.mul_apply, ← map_mul, smul_smul]
        have harg : u (-x) * (u x * (g * u y)) = g * u y := by rw [u_neg]; group
        rw [harg, map_mul, Module.End.mul_apply, hv_u y, map_smul, smul_smul, mul_assoc (u x) g (u y)]
        congr 1; ring
      simp_rw [h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        ← Finset.smul_sum, smul_smul]
      rw [projU_apply]
      have hcoef : ((Fintype.card (F p n) : ℂ) ^ 2)⁻¹ * (Fintype.card (F p n) : ℂ) =
          (Fintype.card (F p n) : ℂ)⁻¹ := by field_simp
      rw [hcoef]
      congr 1
      refine Fintype.sum_equiv (Equiv.neg (F p n)) _ _ fun x => ?_
      simp [psi_neg_right]
    rw [hcalc]
    have hproj_w : projU hn ρ c w = w := by
      rcases hw with ⟨z, rfl⟩
      have hpp := congrArg (fun T => T z) (projU_comp_projU hn ρ c c)
      simpa using hpp
    exact hproj_w

/-- For any irreducible `ρ` with `2 ≤ finrank ℂ V`, there exists `c ≠ 0` with `unipSpace hn ρ c ≠ ⊥`. -/
private lemma exists_nonzero_unipSpace (hn : 0 < n) (ρ : Representation ℂ (G p n) V)
    [ρ.IsIrreducible] (hdim2 : 2 ≤ Module.finrank ℂ V) :
    ∃ c : F p n, c ≠ 0 ∧ unipSpace hn ρ c ≠ ⊥ := by
  by_contra hall
  push Not at hall
  -- Then V = unipSpace hn ρ 0, so every u x acts trivially on V
  have hu_triv : ∀ x : F p n, ρ (u x) = 1 := by
    intro x
    ext v
    have hv_sum : v = ∑ c : F p n, projU hn ρ c v := by
      have h := congrArg (fun T => T v) (sum_projU hn ρ)
      simpa [LinearMap.sum_apply] using h.symm
    have hv0 : v ∈ unipSpace hn ρ 0 := by
      rw [hv_sum, Finset.sum_eq_single 0]
      · exact ⟨v, rfl⟩
      · intro c _ hc0
        have hmem : projU hn ρ c v ∈ unipSpace hn ρ c := ⟨v, rfl⟩
        rw [hall c hc0] at hmem
        exact hmem
      · intro h; exact absurd (Finset.mem_univ 0) h
    have := (mem_unipSpace_iff hn ρ 0 v).mp hv0 x
    simpa [psi_zero_left] using this
  have hker : ρ.ker = ⊤ := eq_top_of_normal_contains_u ρ.ker (fun x => hu_triv x)
  -- So ρ is trivial on all of G, hence every 1-dim subspace is a subrepresentation
  have htriv : ∀ g : G p n, ρ g = 1 := fun g => by
    have hg : g ∈ ρ.ker := by rw [hker]; trivial
    exact hg
  have hnt : Nontrivial V := Module.finrank_pos_iff (R := ℂ).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let L : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {v₀}
      apply_mem_toSubmodule := fun g x hx => by rw [htriv g]; exact hx }
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    have hv_mem : v₀ ∈ L.toSubmodule := Submodule.subset_span rfl
    rw [hbot] at hv_mem
    exact hv₀ ((Submodule.mem_bot ℂ).mp hv_mem)
  have htop : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hne_bot
  have hfr : Module.finrank ℂ V = 1 := by
    have := finrank_span_singleton (K := ℂ) hv₀
    change Module.finrank ℂ L.toSubmodule = 1 at this
    rw [htop] at this
    change Module.finrank ℂ (⊤ : Submodule ℂ V) = 1 at this
    simpa using this
  omega

omit [FiniteDimensional ℂ V] in
/-- Orthogonality of `unipSpace hn ρ c` and `unipSpace hn ρ d` under any `G`-invariant bilinear form
when `c + d ≠ 0`. -/
private lemma bilin_eq_zero_of_unipSpace (hn : 0 < n) (ρ : Representation ℂ (G p n) V)
    {ω : V →ₗ[ℂ] Module.Dual ℂ V} (hinv : ∀ g u v, ω (ρ g u) (ρ g v) = ω u v)
    {c d : F p n} (hcd : c + d ≠ 0) {v w : V}
    (hv : v ∈ unipSpace hn ρ c) (hw : w ∈ unipSpace hn ρ d) :
    ω v w = 0 := by
  obtain ⟨x, hx⟩ := exists_psi_ne_one hn hcd
  have h1 := hinv (u x) v w
  rw [(mem_unipSpace_iff hn ρ c v).mp hv x, (mem_unipSpace_iff hn ρ d w).mp hw x] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : (psi p n hn (c + d) x - 1) * ω v w = 0 := by
    rw [psi_add_left]; linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hx)

/-- Case 1: `p = 2` (characteristic 2). -/
private lemma case_p_eq_two (hn : 0 < n) (hp2 : p = 2) (ρ : Representation ℂ (G p n) V)
    [ρ.IsIrreducible] (hfs : fsIndicator ρ = -1) : False := by
  obtain ⟨ω, hinv, halt, hnondeg, hdim2, _⟩ := exists_nondeg_alt_of_fsIndicator_eq_neg_one ρ hfs
  obtain ⟨c, hc0, hc_ne⟩ := exists_nonzero_unipSpace hn ρ hdim2
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc_ne
  obtain ⟨w, hvw⟩ := hnondeg v hv_ne
  -- In char 2, c + c = 0, so c + d ≠ 0 iff d ≠ c
  have hchar2 : ∀ x : F p n, x + x = 0 := by
    intro x
    have hchar : CharP (F p n) p := inferInstance
    have h2 : (2 : F p n) = 0 := by
      have h : ((2 : ℕ) : F p n) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero (F p n) p
      simpa using h
    calc x + x = (2 : F p n) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hsum : w = ∑ d : F p n, projU hn ρ d w := by
    have h := congrArg (fun T => T w) (sum_projU hn ρ)
    simpa [LinearMap.sum_apply] using h.symm
  apply hvw
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hdc : d = c
  · rw [hdc]
    have hle1 := finrank_unipSpace_le_one hn ρ hc0
    have hmem : projU hn ρ c w ∈ unipSpace hn ρ c := ⟨w, rfl⟩
    -- Since finrank ≤ 1 and v ≠ 0, projU hn ρ c w is a scalar multiple of v
    have hspan : Submodule.span ℂ ({⟨v, hv_mem⟩} : Set (unipSpace hn ρ c)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 : Module.finrank ℂ (Submodule.span ℂ ({⟨v, hv_mem⟩} : Set (unipSpace hn ρ c))) = 1 :=
        finrank_span_singleton (fun h => hv_ne (congrArg Subtype.val h))
      have hpos : 0 < Module.finrank ℂ (unipSpace hn ρ c) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
      omega
    have hmem_span : (⟨projU hn ρ c w, hmem⟩ : unipSpace hn ρ c) ∈
        Submodule.span ℂ ({⟨v, hv_mem⟩} : Set (unipSpace hn ρ c)) := by rw [hspan]; trivial
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨lam, hlam⟩ := hmem_span
    have hval : projU hn ρ c w = lam • v := (congrArg Subtype.val hlam).symm
    rw [hval, map_smul, smul_eq_mul]
    have hvv : ω v v = 0 := by
      have h := halt v v
      have h2 : (2 : ℂ) * ω v v = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hvv, mul_zero]
  · refine bilin_eq_zero_of_unipSpace hn ρ hinv ?_ hv_mem ⟨w, rfl⟩
    intro h0
    apply hdc
    have := hchar2 c
    linear_combination h0 - this

/-- Case 2: `Fintype.card (F p n) % 4 = 1` (so `-1` is a square in `F p n`). -/
private lemma case_q_mod_4_eq_one (hn : 0 < n) (hq1 : Fintype.card (F p n) % 4 = 1)
    (ρ : Representation ℂ (G p n) V) [ρ.IsIrreducible] (hfs : fsIndicator ρ = -1) : False := by
  obtain ⟨ω, hinv, halt, hnondeg, hdim2, _⟩ := exists_nondeg_alt_of_fsIndicator_eq_neg_one ρ hfs
  obtain ⟨c, hc0, hc_ne⟩ := exists_nonzero_unipSpace hn ρ hdim2
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc_ne
  obtain ⟨i, hi_sq⟩ : IsSquare (-1 : F p n) :=
    (FiniteField.isSquare_neg_one_iff).mpr (by omega)
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi_sq
  let iu : (F p n)ˣ := Units.mk0 i hi0
  let s : G p n := t iu
  have hs_sq : s * s = 1 := by
    rw [← map_mul, t_eq_one_iff]
    right; ext
    simp only [Units.val_mul, Units.val_neg, Units.val_one, iu, Units.val_mk0]
    exact hi_sq.symm
  have hs_conj_u : ∀ x : F p n, s * u x * s⁻¹ = u (-x) := by
    intro x
    rw [t_conj_u]
    congr 1
    simp only [iu, Units.val_mk0, sq, ← hi_sq]; ring
  have hsv_mem : ρ s v ∈ unipSpace hn ρ (-c) := by
    rw [mem_unipSpace_iff]
    intro x
    have hconj : u x * s = s * u (-x) := by
      have h1 := hs_conj_u (-x)
      rw [neg_neg] at h1
      have h2 := congrArg (· * s) h1
      simp only [inv_mul_cancel_right] at h2
      exact h2.symm
    calc ρ (u x) (ρ s v) = ρ (u x * s) v := by rw [map_mul]; rfl
      _ = ρ (s * u (-x)) v := by rw [hconj]
      _ = ρ s (ρ (u (-x)) v) := by rw [map_mul]; rfl
      _ = ρ s (psi p n hn c (-x) • v) := by rw [(mem_unipSpace_iff hn ρ c v).mp hv_mem]
      _ = psi p n hn (-c) x • ρ s v := by
        rw [map_smul]; congr 1; simp only [psi]; congr 1; ring
  have hsv_ne : ρ s v ≠ 0 := by
    intro h0
    have h1 : ρ s (ρ s v) = 0 := by rw [h0, map_zero]
    have h2 : ρ s (ρ s v) = v := by
      calc ρ s (ρ s v) = ρ (s * s) v := by rw [map_mul]; rfl
        _ = v := by rw [hs_sq, map_one]; rfl
    exact hv_ne (h2.symm.trans h1)
  have hω_v_sv : ω v (ρ s v) = 0 := by
    have h1 := hinv s v (ρ s v)
    have h2 : ρ s (ρ s v) = v := by
      calc ρ s (ρ s v) = ρ (s * s) v := by rw [map_mul]; rfl
        _ = v := by rw [hs_sq, map_one]; rfl
    rw [h2, halt v (ρ s v)] at h1
    have h3 : (2 : ℂ) * ω v (ρ s v) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  obtain ⟨w, hvw⟩ := hnondeg v hv_ne
  have hsum : w = ∑ d : F p n, projU hn ρ d w := by
    have h := congrArg (fun T => T w) (sum_projU hn ρ)
    simpa [LinearMap.sum_apply] using h.symm
  apply hvw
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hdc : d = -c
  · subst hdc
    have hle1 := finrank_unipSpace_le_one hn ρ (neg_ne_zero.mpr hc0)
    have hmem : projU hn ρ (-c) w ∈ unipSpace hn ρ (-c) := ⟨w, rfl⟩
    have hspan : Submodule.span ℂ ({⟨ρ s v, hsv_mem⟩} : Set (unipSpace hn ρ (-c))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 : Module.finrank ℂ (Submodule.span ℂ ({⟨ρ s v, hsv_mem⟩} : Set (unipSpace hn ρ (-c)))) = 1 :=
        finrank_span_singleton (fun h => hsv_ne (congrArg Subtype.val h))
      have hpos : 0 < Module.finrank ℂ (unipSpace hn ρ (-c)) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨ρ s v, hsv_mem⟩, 0, fun h => hsv_ne (congrArg Subtype.val h)⟩⟩
      omega
    have hmem_span : (⟨projU hn ρ (-c) w, hmem⟩ : unipSpace hn ρ (-c)) ∈
        Submodule.span ℂ ({⟨ρ s v, hsv_mem⟩} : Set (unipSpace hn ρ (-c))) := by rw [hspan]; trivial
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨lam, hlam⟩ := hmem_span
    have hval : projU hn ρ (-c) w = lam • ρ s v := (congrArg Subtype.val hlam).symm
    rw [hval, map_smul, smul_eq_mul, hω_v_sv, mul_zero]
  · refine bilin_eq_zero_of_unipSpace hn ρ hinv ?_ hv_mem ⟨w, rfl⟩
    intro h0; apply hdc; linear_combination h0

end AdditiveCharsAndGelfandGraev

section CaseMod4Eq3_Fixed

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- Upper triangular subgroup `BSL ≤ SL(2, F)`. -/
private def BSL (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (SL2 p n) where
  carrier := {A | A.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change A.1 1 0 = 0 at hA
    change B.1 1 0 = 0 at hB
    change (A.1 * B.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  inv_mem' {A} hA := by
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    simp only [Set.mem_ofPred_eq, mkSL_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero] at hA
    subst hA
    have hinv : (mkSL a b 0 d hdet)⁻¹ = mkSL d (-b) 0 a (by linear_combination hdet) := by
      apply inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · linear_combination hdet
    change (mkSL a b 0 d hdet)⁻¹.1 1 0 = 0
    rw [hinv]; simp

/-- Borel subgroup `B ≤ PSL(2, F)`. -/
private def BSub (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (G p n) :=
  (BSL p n).map (proj p n)

private lemma proj_mem_BSub_iff (A : SL2 p n) :
    proj p n A ∈ BSub p n ↔ A.1 1 0 = 0 := by
  simp only [BSub, Subgroup.mem_map]
  constructor
  · rintro ⟨M, hM, hproj⟩
    rw [proj_eq_iff] at hproj
    rcases hproj with rfl | hneg
    · exact hM
    · rw [hneg] at hM
      have hM' : ((-A : SL2 p n) : Matrix (Fin 2) (Fin 2) (F p n)) 1 0 = 0 := hM
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hM'
  · intro hA
    exact ⟨A, hA, rfl⟩

private lemma u_mem_BSub (x : F p n) : u x ∈ BSub p n := by
  rw [u, proj_mem_BSub_iff]; simp [uSL]

private lemma t_mem_BSub (a : (F p n)ˣ) : t a ∈ BSub p n := by
  rw [t, MonoidHom.coe_mk, OneHom.coe_mk, proj_mem_BSub_iff]; simp [tSL]

private lemma mem_BSub_eq_u_mul_t {g : G p n} (hg : g ∈ BSub p n) :
    ∃ (x : F p n) (a : (F p n)ˣ), g = u x * t a := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  rw [proj_mem_BSub_iff] at hg
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
  simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero] at hg
  subst hg
  have ha : a ≠ 0 := by intro h; simp [h] at hdet
  have hd : d = a⁻¹ := by
    have : a * d = 1 := by simpa using hdet
    exact eq_inv_of_mul_eq_one_right this
  let au : (F p n)ˣ := Units.mk0 a ha
  refine ⟨b * a, au, ?_⟩
  change proj p n (mkSL a b 0 d hdet) = proj p n (uSL (b * a)) * proj p n (tSL au)
  rw [← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uSL, tSL, au, hd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- Bruhat decomposition in `PSL(2, F)`: every `g ∉ B` has `g = b * w * u x` for some `b ∈ B, x ∈ F`. -/
private lemma bruhat_PSL2_not_mem_BSub {g : G p n} (hg : g ∉ BSub p n) :
    ∃ (b : BSub p n) (x : F p n), g = b.1 * w * u x := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
  have hc : c ≠ 0 := by
    intro hc0; apply hg; rw [proj_mem_BSub_iff]; simpa using hc0
  let cu : (F p n)ˣ := Units.mk0 c hc
  have hfac : mkSL a b c d hdet =
      (uSL (a / c) * tSL (-cu⁻¹)) * wSL * uSL (d / c) := by
    rw [bruhat_SL2 hdet hc]
    congr 1
    rw [mul_assoc]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tSL, wSL, cu, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨u (a / c) * t (-cu⁻¹), (BSub p n).mul_mem (u_mem_BSub _) (t_mem_BSub _)⟩, d / c, ?_⟩
  rw [hfac, map_mul, map_mul, map_mul]; rfl

/-- Exact cardinality of `BSub p n` for odd `p`: `q * (q - 1) / 2`. -/
private lemma card_BSub_odd (_hn : 0 < n) (hp2 : p ≠ 2) :
    Fintype.card (BSub p n) = Fintype.card (F p n) * (Fintype.card (F p n) - 1) / 2 := by
  classical
  let eBSL : BSL p n ≃ (F p n)ˣ × F p n :=
    { toFun := fun A =>
        (Units.mk0 (A.1.1 0 0) (by
          intro h0
          have hdet : A.1.1.det = 1 := A.1.2
          have h10 : A.1.1 1 0 = 0 := A.2
          rw [Matrix.det_fin_two, h0, h10] at hdet
          simp at hdet), A.1.1 0 1)
      invFun := fun ⟨a, b⟩ =>
        ⟨mkSL a.1 b 0 a⁻¹.1 (by simp), by change (mkSL a.1 b 0 a⁻¹.1 _).1 1 0 = 0; simp⟩
      left_inv := fun A => by
        rcases A with ⟨A, hA⟩
        obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
        change c = 0 at hA; subst hA
        have ha : a ≠ 0 := by intro h; simp [h] at hdet
        have hd : d = a⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using hdet)
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  have hcard_BSL : Fintype.card (BSL p n) = Fintype.card (F p n) * (Fintype.card (F p n) - 1) := by
    rw [Fintype.card_congr eBSL, Fintype.card_prod, Fintype.card_units, mul_comm]
  have hneg_ne : (-1 : SL2 p n) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    have h2 : (2 : F p n) = 0 := by linear_combination -h00
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  -- The restriction proj : BSL → BSub is surjective with kernel of size 2 ({1, -1})
  let φ : BSL p n →* BSub p n :=
    (proj p n).subgroupMap (BSL p n)
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, ⟨A, hA, rfl⟩⟩
    exact ⟨⟨A, hA⟩, rfl⟩
  have hker : Fintype.card φ.ker = 2 := by
    have hset : (Finset.univ : Finset φ.ker).map ⟨fun x => x.1.1, fun x y h =>
        Subtype.ext (Subtype.ext h)⟩ = {1, -1} := by
      ext A
      simp only [Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨A, hA⟩, hkerA⟩, rfl⟩
        have h1 : proj p n A = proj p n 1 := by
          change φ ⟨A, hA⟩ = 1 at hkerA
          have hval : proj p n A = 1 := congrArg Subtype.val hkerA
          rw [map_one]; exact hval
        exact (proj_eq_iff A 1).mp h1
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨1, (BSL p n).one_mem⟩, φ.ker.one_mem⟩, rfl⟩
        · refine ⟨⟨⟨-1, ?_⟩, ?_⟩, rfl⟩
          · change (-1 : SL2 p n).1 1 0 = 0; simp
          · ext; change proj p n (-1) = 1
            rw [← map_one (proj p n), proj_eq_iff]; right; simp
    have h1 := congrArg Finset.card hset
    rw [Finset.card_map, Finset.card_univ, Finset.card_pair (Ne.symm hneg_ne)] at h1
    exact h1
  have hq : Fintype.card (BSL p n) = Fintype.card (BSub p n) * Fintype.card φ.ker := by
    let : Fintype (BSL p n ⧸ φ.ker) := Fintype.ofFinite _
    have he := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [Fintype.card_congr he.toEquiv] at hlag
    exact hlag
  rw [hcard_BSL, hker] at hq
  omega

/-- Count of `{g ∈ G \ B | g^2 ∈ B}` for odd `p`: equals `|B|`, and every such `g` satisfies `g^2 = 1`. -/
private lemma not_mem_BSub_sq_mem_BSub_iff (_hp2 : p ≠ 2) (g : G p n) (hg : g ∉ BSub p n) :
    g ^ 2 ∈ BSub p n ↔ g ^ 2 = 1 := by
  constructor
  · intro hsq
    obtain ⟨A, rfl⟩ := proj_surjective g
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    have hc : c ≠ 0 := by intro hc0; apply hg; rw [proj_mem_BSub_iff]; simpa using hc0
    rw [← map_pow, proj_mem_BSub_iff] at hsq
    have h10 : ((mkSL a b c d hdet) ^ 2).1 1 0 = c * (a + d) := by
      rw [sq]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [h10] at hsq
    have htr : a + d = 0 := (mul_eq_zero.mp hsq).resolve_left hc
    rw [← map_pow, ← map_one (proj p n), proj_eq_iff]
    right
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hdet + a * htr
    · linear_combination b * htr
    · linear_combination c * htr
    · linear_combination -hdet + d * htr
  · intro h1; rw [h1]; exact (BSub p n).one_mem

private lemma card_not_mem_BSub_sq_eq_one (hn : 0 < n) (hp2 : p ≠ 2) :
    (Finset.univ.filter (fun g : G p n => g ∉ BSub p n ∧ g ^ 2 ∈ BSub p n)).card =
      Fintype.card (BSub p n) := by
  classical
  -- Count S_SL = {A ∈ SL2 | A.1 1 0 ≠ 0 ∧ A.1 0 0 + A.1 1 1 = 0} via bijection with F × Fˣ
  let S_SL : Finset (SL2 p n) :=
    Finset.univ.filter (fun A : SL2 p n => A.1 1 0 ≠ 0 ∧ A.1 0 0 + A.1 1 1 = 0)
  let eS : {A : SL2 p n // A ∈ S_SL} ≃ F p n × (F p n)ˣ :=
    { toFun := fun ⟨A, hA⟩ =>
        have hc : A.1 1 0 ≠ 0 := (Finset.mem_filter.mp hA).2.1
        (A.1 0 0, Units.mk0 (A.1 1 0) hc)
      invFun := fun ⟨a, c⟩ =>
        ⟨mkSL a (-(a ^ 2 + 1) / c.1) c.1 (-a) (by field_simp; ring), by
          simp [S_SL, c.ne_zero]⟩
      left_inv := fun ⟨A, hA⟩ => by
        obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
        have h' := (Finset.mem_filter.mp hA).2
        simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_zero] at h'
        rcases h' with ⟨hc, htr⟩
        have hd : d = -a := eq_neg_of_add_eq_zero_right htr
        have hb : b = -(a ^ 2 + 1) / c := by
          field_simp; linear_combination -hdet + a * htr
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd, hb]
      right_inv := fun ⟨a, c⟩ => by ext <;> simp }
  have hcard_SSL : S_SL.card = Fintype.card (F p n) * (Fintype.card (F p n) - 1) := by
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_prod, Fintype.card_units]
  -- Map proj : S_SL → T_G is 2-to-1
  let T_G : Finset (G p n) :=
    Finset.univ.filter (fun g : G p n => g ∉ BSub p n ∧ g ^ 2 ∈ BSub p n)
  have hneg_ne : (-1 : SL2 p n) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    have h2 : (2 : F p n) = 0 := by linear_combination -h00
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  have hmaps : ∀ A ∈ S_SL, proj p n A ∈ T_G := by
    intro A hA
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    have h' := (Finset.mem_filter.mp hA).2
    simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero] at h'
    simp only [T_G, Finset.mem_filter, Finset.mem_univ, true_and, proj_mem_BSub_iff, ← map_pow]
    refine ⟨by simpa using h'.1, ?_⟩
    rw [sq]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination c * h'.2
  have hfiber : ∀ g ∈ T_G, (S_SL.filter (fun A => proj p n A = g)).card = 2 := by
    intro g hg
    obtain ⟨A, rfl⟩ := proj_surjective g
    have hg' := (Finset.mem_filter.mp hg).2
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    have hc : c ≠ 0 := by intro hc0; apply hg'.1; rw [proj_mem_BSub_iff]; simpa using hc0
    have hsq := hg'.2
    rw [← map_pow, proj_mem_BSub_iff] at hsq
    have h10 : ((mkSL a b c d hdet) ^ 2).1 1 0 = c * (a + d) := by
      rw [sq]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [h10] at hsq
    have htr : a + d = 0 := (mul_eq_zero.mp hsq).resolve_left hc
    have hA_in : mkSL a b c d hdet ∈ S_SL := by simp [S_SL, hc, htr]
    have hnegA_in : -(mkSL a b c d hdet) ∈ S_SL := by
      simp only [S_SL, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, mkSL_val, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        neg_ne_zero]
      exact ⟨hc, by linear_combination -htr⟩
    have hne : -(mkSL a b c d hdet) ≠ mkSL a b c d hdet := by
      intro heq
      apply hneg_ne
      calc (-1 : SL2 p n) = -(mkSL a b c d hdet) * (mkSL a b c d hdet)⁻¹ := by simp
        _ = mkSL a b c d hdet * (mkSL a b c d hdet)⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel _
    have hfeq : S_SL.filter (fun M => proj p n M = proj p n (mkSL a b c d hdet)) =
        {mkSL a b c d hdet, -(mkSL a b c d hdet)} := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, proj_eq_iff]
      constructor
      · rintro ⟨_, h | h⟩
        · left; exact h
        · right; exact h
      · rintro (rfl | rfl)
        · exact ⟨hA_in, Or.inl rfl⟩
        · exact ⟨hnegA_in, Or.inr rfl⟩
    rw [hfeq, Finset.card_pair (Ne.symm hne)]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := proj p n) (s := S_SL) (t := T_G) hmaps
  have h2 : S_SL.card = T_G.card * 2 := by
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hmul : T_G.card * 2 = Fintype.card (F p n) * (Fintype.card (F p n) - 1) := by
    rw [← h2, hcard_SSL]
  change T_G.card = Fintype.card (BSub p n)
  rw [card_BSub_odd hn hp2, ← hmul]
  omega

/-- Induced representation `Ind_B^G(χ)` as a submodule of `G → ℂ`. -/
private def IndSpace (χ : BSub p n →* ℂˣ) : Submodule ℂ (G p n → ℂ) where
  carrier := {f | ∀ (b : BSub p n) (g : G p n), f (b.1 * g) = (χ b : ℂ) * f g}
  add_mem' {f₁ f₂} h₁ h₂ b g := by simp [h₁ b g, h₂ b g, mul_add]
  zero_mem' b g := by simp
  smul_mem' c {f} hf b g := by simp [hf b g]; ring

/-- Right-translation representation of `G` on `IndSpace χ`. -/
private def IndB (χ : BSub p n →* ℂˣ) : Representation ℂ (G p n) (IndSpace χ) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g), fun b x => by dsimp only; rw [mul_assoc, f.2 b (x * g)]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

/-- Trace formula for `IndB χ`:
`(IndB χ).character x = (|B| : ℂ)⁻¹ * ∑ h : G, if h * x * h⁻¹ ∈ B then χ (h * x * h⁻¹) else 0`. -/
private lemma character_IndB (χ : BSub p n →* ℂˣ) (x : G p n) :
    (IndB χ).character x =
      (Fintype.card (BSub p n) : ℂ)⁻¹ *
        ∑ h : G p n, if hx : h * x * h⁻¹ ∈ BSub p n then (χ ⟨h * x * h⁻¹, hx⟩ : ℂ) else 0 := by
  classical
  have hBne : (Fintype.card (BSub p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Define projection Q : (G → ℂ) →ₗ[ℂ] (G → ℂ) onto IndSpace χ
  let Q : (G p n → ℂ) →ₗ[ℂ] (G p n → ℂ) :=
    { toFun := fun f y =>
        (Fintype.card (BSub p n) : ℂ)⁻¹ * ∑ b : BSub p n, ((χ b : ℂ)⁻¹ * f (b.1 * y))
      map_add' := fun f₁ f₂ => by
        funext y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  have hQ_proj : LinearMap.IsProj (IndSpace χ) Q := by
    refine ⟨fun f b y => ?_, fun f hf => ?_⟩
    · simp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun b' => ?_
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc, map_mul, Units.val_mul, mul_inv]
      have hne : (χ b : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
    · funext y
      simp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ b : BSub p n, (χ b : ℂ)⁻¹ * f (b.1 * y) = f y := fun b => by
        rw [hf b y, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hBne, one_mul]
  let Rx : (G p n → ℂ) →ₗ[ℂ] (G p n → ℂ) :=
    { toFun := fun f y => f (y * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomm : Q.comp Rx = Rx.comp Q := by
    ext f y; simp [Q, Rx, mul_assoc]
  -- Restrict Q ∘ Rx to IndSpace χ equals IndB χ x, and vanishes on ker Q
  let eSplit : (G p n → ℂ) ≃ₗ[ℂ] IndSpace χ × LinearMap.ker Q :=
    { toFun := fun f => (⟨Q f, hQ_proj.1 f⟩, ⟨f - Q f, by
        rw [LinearMap.mem_ker, map_sub, hQ_proj.2 (Q f) (hQ_proj.1 f), sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      map_add' := fun f₁ f₂ => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun c f => by ext <;> simp [smul_sub]
      left_inv := fun f => by simp
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        rw [LinearMap.mem_ker] at hv
        ext
        · simp [hQ_proj.2 u hu, hv]
        · simp [hQ_proj.2 u hu, hv] }
  have htr_eq : LinearMap.trace ℂ (G p n → ℂ) (Q.comp Rx) = (IndB χ).character x := by
    have hconj : eSplit.conj (Q.comp Rx) = LinearMap.prodMap (IndB χ x) 0 := by
      apply LinearMap.ext; rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      rw [LinearMap.mem_ker] at hv
      have hQv : Q (Rx v) = 0 := by
        have := congrArg (fun T => T v) hcomm
        simpa [hv] using this
      have hQu : Q (Rx u) = Rx u := hQ_proj.2 (Rx u) (fun b y => by
        change u (b.1 * y * x) = (χ b : ℂ) * u (y * x); rw [mul_assoc, hu b (y * x)])
      have hQ2 : Q (Q (Rx (u + v))) = Q (Rx (u + v)) := hQ_proj.2 _ (hQ_proj.1 _)
      apply Prod.ext
      · apply Subtype.ext
        have hfst : ((eSplit.conj (Q.comp Rx)) (⟨u, hu⟩, ⟨v, hv⟩)).1.1 = Q (Q (Rx (u + v))) := rfl
        rw [hfst, hQ2, map_add, map_add, hQv, add_zero, hQu]
        rfl
      · apply Subtype.ext
        have hsnd : ((eSplit.conj (Q.comp Rx)) (⟨u, hu⟩, ⟨v, hv⟩)).2.1 =
            Q (Rx (u + v)) - Q (Q (Rx (u + v))) := rfl
        rw [hsnd, hQ2, sub_self]
        rfl
    rw [← LinearMap.trace_conj' (Q.comp Rx) eSplit, hconj, LinearMap.trace_prodMap',
      map_zero, add_zero]
    rfl
  rw [← htr_eq, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (G p n)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.comp_apply, Q, Rx, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hx : h * x * h⁻¹ ∈ BSub p n
  · rw [dif_pos hx]
    have huniq : ∀ b : BSub p n,
        (if b.1 * h * x = h then (1 : ℂ) else 0) =
        if b = ⟨h * x * h⁻¹, hx⟩⁻¹ then 1 else 0 := by
      intro b
      congr 1
      rw [propext_iff]
      constructor
      · intro hb
        ext; simp only [Subgroup.coe_inv]
        have : b.1 * (h * x) = h := by rwa [← mul_assoc]
        calc b.1 = h * (h * x)⁻¹ := eq_mul_inv_of_mul_eq this
          _ = (h * x * h⁻¹)⁻¹ := by group
      · intro hb
        have hb' : b.1 = (h * x * h⁻¹)⁻¹ := by rw [hb]; rfl
        rw [hb']; group
    simp_rw [Pi.single_apply, huniq]
    simp
  · rw [dif_neg hx]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 * h * x ≠ h := by
      intro heq
      apply hx
      have hb : h * x * h⁻¹ = b.1⁻¹ := by
        calc h * x * h⁻¹ = b.1⁻¹ * (b.1 * h * x) * h⁻¹ := by group
          _ = b.1⁻¹ * h * h⁻¹ := by rw [heq]
          _ = b.1⁻¹ := by group
      rw [hb]; exact (BSub p n).inv_mem b.2
    simp [hne]

/-- Exact Frobenius-Schur indicator of `IndB χ` for odd `p`: `2` if `χ^2 = 1`, else `1`. -/
private lemma fsIndicator_IndB_odd (hn : 0 < n) (hp2 : p ≠ 2) (χ : BSub p n →* ℂˣ) :
    fsIndicator (IndB χ) = if (∀ b : BSub p n, χ b ^ 2 = 1) then 2 else 1 := by
  classical
  have hGne : (Nat.card (G p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hBne : (Fintype.card (BSub p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fsIndicator, finsum_eq_sum_of_fintype]
  simp_rw [character_IndB]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ h : G p n,
      (∑ g : G p n, if hx : h * g ^ 2 * h⁻¹ ∈ BSub p n then (χ ⟨h * g ^ 2 * h⁻¹, hx⟩ : ℂ) else 0) =
      ∑ g : G p n, if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0 := by
    intro h
    refine Fintype.sum_equiv
        ⟨fun g => h * g * h⁻¹, fun g => h⁻¹ * g * h, fun g => by group, fun g => by group⟩
        _ _ fun g => ?_
    have hsq : (h * g * h⁻¹) ^ 2 = h * g ^ 2 * h⁻¹ := by rw [sq, sq]; group
    simp only [Equiv.coe_fn_mk, hsq]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card]
  have hcancel : (Fintype.card (G p n) : ℂ)⁻¹ *
      ((Fintype.card (BSub p n) : ℂ)⁻¹ *
        ((Fintype.card (G p n) : ℂ) *
          ∑ g : G p n, if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0)) =
      (Fintype.card (BSub p n) : ℂ)⁻¹ *
        ∑ g : G p n, if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0 := by
    have hFne : (Fintype.card (G p n) : ℂ) ≠ 0 := by
      rw [← Nat.card_eq_fintype_card]; exact hGne
    field_simp
  rw [hcancel]
  -- Split sum over g ∈ B and g ∉ B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G p n => g ∈ BSub p n)]
  have hsumB :
      ∑ g ∈ Finset.univ.filter (fun g : G p n => g ∈ BSub p n),
        (if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0) =
      ∑ b : BSub p n, ((χ b : ℂ) ^ 2) := by
    refine (Finset.sum_bij (fun (b : BSub p n) _ => b.1) (fun b _ => by simp [b.2])
      (fun b₁ _ b₂ _ h => Subtype.ext h) (fun g hg => ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
      (fun b _ => ?_)).symm
    have hsq : b.1 ^ 2 ∈ BSub p n := (BSub p n).pow_mem b.2 2
    rw [dif_pos hsq]
    have heq : (⟨b.1 ^ 2, hsq⟩ : BSub p n) = b ^ 2 := by ext; rfl
    rw [heq, map_pow, Units.val_pow_eq_pow_val]
  have hsumB_val : (Fintype.card (BSub p n) : ℂ)⁻¹ * ∑ b : BSub p n, ((χ b : ℂ) ^ 2) =
      if (∀ b : BSub p n, χ b ^ 2 = 1) then 1 else 0 := by
    split_ifs with hall
    · have hterm : ∀ b : BSub p n, (χ b : ℂ) ^ 2 = 1 := fun b => by
        rw [← Units.val_pow_eq_pow_val, hall b, Units.val_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hBne]
    · push Not at hall
      obtain ⟨b₀, hb₀⟩ := hall
      have hne1 : (χ b₀ : ℂ) ^ 2 ≠ 1 := by
        intro h1; apply hb₀; ext; simpa [Units.val_pow_eq_pow_val] using h1
      have hshift : (χ b₀ : ℂ) ^ 2 * ∑ b : BSub p n, ((χ b : ℂ) ^ 2) =
          ∑ b : BSub p n, ((χ b : ℂ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft b₀) _ _ fun b => ?_
        simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, mul_pow]
      have h0 : ∑ b : BSub p n, ((χ b : ℂ) ^ 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination hshift : ((χ b₀ : ℂ) ^ 2 - 1) * _ = 0)).resolve_left
          (sub_ne_zero.mpr hne1)
      rw [h0, mul_zero]
  have hsumNotB :
      ∑ g ∈ Finset.univ.filter (fun g : G p n => g ∉ BSub p n),
        (if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0) =
      (Fintype.card (BSub p n) : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun g : G p n => g ∉ BSub p n))
      (fun g => g ^ 2 ∈ BSub p n)]
    have hzero : ∑ g ∈ (Finset.univ.filter (fun g : G p n => g ∉ BSub p n)).filter
        (fun g => ¬ g ^ 2 ∈ BSub p n),
        (if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [dif_neg (Finset.mem_filter.mp hg).2]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ.filter (fun g : G p n => g ∉ BSub p n)).filter (fun g => g ^ 2 ∈ BSub p n) =
        Finset.univ.filter (fun g : G p n => g ∉ BSub p n ∧ g ^ 2 ∈ BSub p n) := by
      ext g; simp
    rw [hfilt]
    have hterm : ∀ g ∈ Finset.univ.filter (fun g : G p n => g ∉ BSub p n ∧ g ^ 2 ∈ BSub p n),
        (if hx : g ^ 2 ∈ BSub p n then (χ ⟨g ^ 2, hx⟩ : ℂ) else 0) = 1 := by
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      rw [dif_pos hg'.2]
      have hsq1 : g ^ 2 = 1 := (not_mem_BSub_sq_mem_BSub_iff hp2 g hg'.1).mp hg'.2
      have heq : (⟨g ^ 2, hg'.2⟩ : BSub p n) = 1 := Subtype.ext hsq1
      rw [heq, map_one, Units.val_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_not_mem_BSub_sq_eq_one hn hp2]
  rw [mul_add, hsumB, hsumB_val, hsumNotB, inv_mul_cancel₀ hBne]
  split_ifs <;> norm_num

/-- Endomorphism dimension bound for `IndB χ` when `χ` is trivial on `U`. -/
private lemma finrank_end_IndB_le (χ : BSub p n →* ℂˣ)
    (hχU : ∀ x : F p n, χ ⟨u x, u_mem_BSub x⟩ = 1) :
    Module.finrank ℂ (Representation.IntertwiningMap (IndB χ) (IndB χ)) ≤
      if (∀ b : BSub p n, χ b ^ 2 = 1) then 2 else 1 := by
  classical
  have hBne : (Fintype.card (BSub p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Generator f₀ ∈ IndSpace χ supported on B
  let f₀ : IndSpace χ :=
    ⟨fun g => if hg : g ∈ BSub p n then (χ ⟨g, hg⟩ : ℂ) else 0, fun b g => by
      dsimp only
      by_cases hg : g ∈ BSub p n
      · have hbg : b.1 * g ∈ BSub p n := (BSub p n).mul_mem b.2 hg
        rw [dif_pos hbg, dif_pos hg]
        have : (⟨b.1 * g, hbg⟩ : BSub p n) = b * ⟨g, hg⟩ := rfl
        rw [this, map_mul, Units.val_mul]
      · have hbg : b.1 * g ∉ BSub p n := fun h => hg (by
          have := (BSub p n).mul_mem ((BSub p n).inv_mem b.2) h
          simpa using this)
        rw [dif_neg hbg, dif_neg hg, mul_zero]⟩
  have hf₀_right : ∀ b : BSub p n, IndB χ b.1 f₀ = (χ b : ℂ) • f₀ := by
    intro b
    ext x
    change (if hx : x * b.1 ∈ BSub p n then (χ ⟨x * b.1, hx⟩ : ℂ) else 0) =
      (χ b : ℂ) * (if hx : x ∈ BSub p n then (χ ⟨x, hx⟩ : ℂ) else 0)
    by_cases hx : x ∈ BSub p n
    · have hxb : x * b.1 ∈ BSub p n := (BSub p n).mul_mem hx b.2
      rw [dif_pos hxb, dif_pos hx]
      have : (⟨x * b.1, hxb⟩ : BSub p n) = ⟨x, hx⟩ * b := rfl
      rw [this, map_mul, Units.val_mul, mul_comm]
    · have hxb : x * b.1 ∉ BSub p n := fun h => hx (by
        have := (BSub p n).mul_mem h ((BSub p n).inv_mem b.2)
        simpa using this)
      rw [dif_neg hxb, dif_neg hx, mul_zero]
  have hf₀_gen : ∀ f : IndSpace χ,
      f = (Fintype.card (BSub p n) : ℂ)⁻¹ • ∑ g : G p n, f.1 g⁻¹ • IndB χ g f₀ := by
    intro f
    ext x
    simp only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_sum, IndB, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ g : G p n, f.1 g⁻¹ * (if h : x * g ∈ BSub p n then (χ ⟨x * g, h⟩ : ℂ) else 0) =
        (Fintype.card (BSub p n) : ℂ) * f.1 x := by
      have h1 : ∑ g : G p n, f.1 g⁻¹ * (if h : x * g ∈ BSub p n then (χ ⟨x * g, h⟩ : ℂ) else 0) =
          ∑ y : G p n, f.1 (y⁻¹ * x) * (if h : y ∈ BSub p n then (χ ⟨y, h⟩ : ℂ) else 0) := by
        refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
        simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rfl
      rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : G p n => y ∈ BSub p n)]
      have hzero : ∑ y ∈ Finset.univ.filter (fun y : G p n => ¬ y ∈ BSub p n),
          f.1 (y⁻¹ * x) * (if h : y ∈ BSub p n then (χ ⟨y, h⟩ : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [dif_neg (Finset.mem_filter.mp hy).2, mul_zero]
      rw [hzero, add_zero]
      have h2 : ∑ y ∈ Finset.univ.filter (fun y : G p n => y ∈ BSub p n),
            f.1 (y⁻¹ * x) * (if h : y ∈ BSub p n then (χ ⟨y, h⟩ : ℂ) else 0) =
          ∑ b : BSub p n, f.1 x := by
        refine (Finset.sum_bij (fun (b : BSub p n) _ => b.1) (fun b _ => by simp [b.2])
          (fun b₁ _ b₂ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun b _ => ?_)).symm
        rw [dif_pos b.2]
        have hfb := f.2 b⁻¹ x
        simp only [Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val] at hfb
        rw [hfb, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
      rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hBne, one_mul]
  -- Evaluation map T ↦ ((T f₀).1 1, (T f₀).1 w) is injective
  let eval2 : Representation.IntertwiningMap (IndB χ) (IndB χ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun T => ((T f₀).1 1, (T f₀).1 w)
      map_add' := fun T₁ T₂ => by simp
      map_smul' := fun c T => by simp }
  have heval2_inj : Function.Injective eval2 := by
    intro T₁ T₂ h12
    have h1 : (T₁ f₀).1 1 = (T₂ f₀).1 1 := congrArg Prod.fst h12
    have hw : (T₁ f₀).1 w = (T₂ f₀).1 w := congrArg Prod.snd h12
    have hTf₀ : T₁ f₀ = T₂ f₀ := by
      have hright : ∀ (T : Representation.IntertwiningMap (IndB χ) (IndB χ))
          (g : G p n) (b : BSub p n), (T f₀).1 (g * b.1) = (χ b : ℂ) * (T f₀).1 g := by
        intro T g b
        have h := congrArg (fun f => f.1 g) (congrArg (fun h => h f₀) (T.isIntertwining' b.1))
        simp only [LinearMap.comp_apply, hf₀_right b, map_smul] at h
        exact h.symm
      ext g
      by_cases hg : g ∈ BSub p n
      · have h1' := (T₁ f₀).2 ⟨g, hg⟩ 1
        have h2' := (T₂ f₀).2 ⟨g, hg⟩ 1
        simp only [mul_one] at h1' h2'
        rw [h1', h2', h1]
      · obtain ⟨b, x, rfl⟩ := bruhat_PSL2_not_mem_BSub hg
        rw [mul_assoc, (T₁ f₀).2 b (w * u x), (T₂ f₀).2 b (w * u x),
          hright T₁ w ⟨u x, u_mem_BSub x⟩, hright T₂ w ⟨u x, u_mem_BSub x⟩, hw]
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro f
    change T₁ f = T₂ f
    rw [hf₀_gen f, map_smul, map_smul, map_sum, map_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have hT1 := congrArg (fun h => h f₀) (T₁.isIntertwining' g)
    have hT2 := congrArg (fun h => h f₀) (T₂.isIntertwining' g)
    simp only [LinearMap.comp_apply] at hT1 hT2
    change T₁.toLinearMap (IndB χ g f₀) = T₂.toLinearMap (IndB χ g f₀)
    rw [hT1, hT2]
    exact congrArg (IndB χ g) hTf₀
  split_ifs with hall
  · have hle := LinearMap.finrank_le_finrank_of_injective heval2_inj
    simpa using hle
  · push Not at hall
    obtain ⟨b₀, hb₀⟩ := hall
    obtain ⟨x₀, a₀, hb₀_eq⟩ := mem_BSub_eq_u_mul_t b₀.2
    have hta : χ ⟨t a₀, t_mem_BSub a₀⟩ ^ 2 ≠ 1 := by
      have heq : b₀ = ⟨u x₀, u_mem_BSub x₀⟩ * ⟨t a₀, t_mem_BSub a₀⟩ := Subtype.ext hb₀_eq
      rw [heq, map_mul, hχU x₀, one_mul] at hb₀
      exact hb₀
    let eval1 : Representation.IntertwiningMap (IndB χ) (IndB χ) →ₗ[ℂ] ℂ :=
      { toFun := fun T => (T f₀).1 1
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have heval1_inj : Function.Injective eval1 := by
      intro T₁ T₂ h1
      apply heval2_inj
      refine Prod.ext h1 ?_
      have hzero : ∀ T : Representation.IntertwiningMap (IndB χ) (IndB χ), (T f₀).1 w = 0 := by
        intro T
        have hright : ∀ b : BSub p n, (T f₀).1 (w * b.1) = (χ b : ℂ) * (T f₀).1 w := by
          intro b
          have h := congrArg (fun f => f.1 w) (congrArg (fun h => h f₀) (T.isIntertwining' b.1))
          simp only [LinearMap.comp_apply, hf₀_right b, map_smul] at h
          exact h.symm
        have hconj : t a₀ * w = w * (t a₀)⁻¹ := by
          have h := w_conj_t a₀
          rw [w_inv] at h
          calc t a₀ * w = w * (w * t a₀ * w) := by rw [← mul_assoc, ← mul_assoc, w_mul_w, one_mul]
            _ = w * (t a₀)⁻¹ := by rw [h]
        have hL := (T f₀).2 ⟨t a₀, t_mem_BSub a₀⟩ w
        rw [hconj] at hL
        have hR := hright ⟨t a₀, t_mem_BSub a₀⟩⁻¹
        change (T f₀).1 (w * (t a₀)⁻¹) = (χ (⟨t a₀, t_mem_BSub a₀⟩⁻¹) : ℂ) * (T f₀).1 w at hR
        rw [map_inv, Units.val_inv_eq_inv_val] at hR
        have heq : (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) * (T f₀).1 w =
            (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ)⁻¹ * (T f₀).1 w := hL.symm.trans hR
        have hne : (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) ^ 2 ≠ 1 := by
          intro h; apply hta; ext; simpa [Units.val_pow_eq_pow_val] using h
        have hne2 : (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) ≠ (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ)⁻¹ := by
          intro h; apply hne
          calc (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) ^ 2 =
                (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) * (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) := sq _
            _ = (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) * (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ)⁻¹ := by rw [← h]
            _ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
        exact (mul_eq_zero.mp (by linear_combination heq :
          ((χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ) - (χ ⟨t a₀, t_mem_BSub a₀⟩ : ℂ)⁻¹) * _ = 0)).resolve_left
          (sub_ne_zero.mpr hne2)
      dsimp only [eval2, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hzero T₁, hzero T₂]
    have hle := LinearMap.finrank_le_finrank_of_injective heval1_inj
    simpa using hle

/-- Every `G`-invariant subrepresentation of `IndB χ` has a `G`-invariant Hermitian orthogonal complement. -/
private lemma exists_orth_compl_IndB (χ : BSub p n →* ℂˣ) (L : Subrepresentation (IndB χ)) :
    ∃ L' : Subrepresentation (IndB χ), IsCompl L.toSubmodule L'.toSubmodule := by
  classical
  let ip (f₁ f₂ : IndSpace χ) : ℂ := ∑ x : G p n, star (f₁.1 x) * f₂.1 x
  have hip_inv : ∀ g f₁ f₂, ip (IndB χ g f₁) (IndB χ g f₂) = ip f₁ f₂ := fun g f₁ f₂ =>
    Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
  have hip_self_zero : ∀ f : IndSpace χ, ip f f = 0 → f = 0 := by
    intro f hf
    have hre := congrArg Complex.re hf
    simp only [ip, Complex.re_sum, Complex.zero_re] at hre
    have hnn : ∀ x : G p n, 0 ≤ (star (f.1 x) * f.1 x).re := fun x => by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add]
      nlinarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hre
    ext x
    have hx := hall x (Finset.mem_univ x)
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add] at hx
    have h1 : (f.1 x).re = 0 := by nlinarith
    have h2 : (f.1 x).im = 0 := by nlinarith
    exact Complex.ext h1 h2
  let L' : Subrepresentation (IndB χ) :=
    { toSubmodule :=
        { carrier := {f | ∀ k ∈ L.toSubmodule, ip k f = 0}
          add_mem' := fun {a b} ha hb k hk => by
            have h1 : ip k a = 0 := ha k hk
            have h2 : ip k b = 0 := hb k hk
            simp only [ip] at h1 h2 ⊢
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
              h1, h2, add_zero]
          zero_mem' := fun k _ => by simp [ip]
          smul_mem' := fun c {a} ha k hk => by
            have : ip k (c • a) = c * ip k a := by
              simp only [ip, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [this, ha k hk, mul_zero] }
      apply_mem_toSubmodule := fun g f hf k hk => by
        have hk' : IndB χ g⁻¹ k ∈ L.toSubmodule := L.apply_mem_toSubmodule g⁻¹ hk
        have := hf (IndB χ g⁻¹ k) hk'
        have hinv := hip_inv g (IndB χ g⁻¹ k) f
        have hgk : IndB χ g (IndB χ g⁻¹ k) = k := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [hgk] at hinv
        exact hinv.trans this }
  refine ⟨L', ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro f ⟨hfL, hfL'⟩
    exact hip_self_zero f (hfL' f hfL)
  · rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hdisj : Disjoint L.toSubmodule L'.toSubmodule := by
      rw [disjoint_iff, eq_bot_iff]
      intro f ⟨hfL, hfL'⟩; exact hip_self_zero f (hfL' f hfL)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L.toSubmodule L'.toSubmodule
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
    have : Module.Free ℂ ↥L.toSubmodule := Module.Free.of_divisionRing ℂ ↥L.toSubmodule
    let bL := Module.finBasis ℂ L.toSubmodule
    let ΦL : IndSpace χ →ₗ[ℂ] (Fin (Module.finrank ℂ L.toSubmodule) → ℂ) :=
      { toFun := fun f i => ip (bL i).1 f
        map_add' := fun a b => by
          funext i; simp [ip, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ip,
            SetLike.val_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring }
    have hkerΦ : LinearMap.ker ΦL ≤ L'.toSubmodule := by
      intro f hf k hk
      have hk_eq : (⟨k, hk⟩ : L.toSubmodule) = ∑ i, bL.repr ⟨k, hk⟩ i • bL i :=
        (bL.sum_repr ⟨k, hk⟩).symm
      have hk_val : k = ∑ i, bL.repr ⟨k, hk⟩ i • (bL i).1 :=
        calc k = (⟨k, hk⟩ : L.toSubmodule).1 := rfl
          _ = (∑ i, bL.repr ⟨k, hk⟩ i • bL i).1 := congrArg Subtype.val hk_eq
          _ = ∑ i, bL.repr ⟨k, hk⟩ i • (bL i).1 := by
            rw [AddSubmonoidClass.coe_finsetSum]; rfl
      have hsum : ip k f = ∑ i, star (bL.repr ⟨k, hk⟩ i) * ip (bL i).1 f := by
        dsimp only [ip]
        conv_lhs => rw [hk_val]
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hfi : ip (bL i).1 f = 0 := congrFun (LinearMap.mem_ker.mp hf) i
      rw [hfi, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker ΦL
    have hle_rng : Module.finrank ℂ (LinearMap.range ΦL) ≤ Module.finrank ℂ L.toSubmodule := by
      calc Module.finrank ℂ (LinearMap.range ΦL) ≤
            Module.finrank ℂ (Fin (Module.finrank ℂ L.toSubmodule) → ℂ) :=
          Submodule.finrank_le _
        _ = Module.finrank ℂ L.toSubmodule := by simp
    have hle_ker : Module.finrank ℂ (LinearMap.ker ΦL) ≤ Module.finrank ℂ L'.toSubmodule :=
      Submodule.finrank_mono hkerΦ
    have hle_top : Module.finrank ℂ (L.toSubmodule ⊔ L'.toSubmodule : Submodule ℂ (IndSpace χ)) ≤
        Module.finrank ℂ (IndSpace χ) := Submodule.finrank_le _
    omega

/-- Helper for Case 3a: a nonzero `U`-fixed vector in an irreducible `ρ` yields a Borel character `χ`
trivial on `U` and a surjective `G`-intertwiner `IndB χ → ρ`. -/
private lemma exists_borel_char_and_surj {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hn : 0 < n) (ρ : Representation ℂ (G p n) V) [ρ.IsIrreducible]
    (hfix : unipSpace hn ρ 0 ≠ ⊥) :
    ∃ (χ : BSub p n →* ℂˣ),
      (∀ x : F p n, χ ⟨u x, u_mem_BSub x⟩ = 1) ∧
      ∃ Ψ : Representation.IntertwiningMap (IndB χ) ρ, Function.Surjective Ψ := by
  classical
  -- T = range t is cyclic and preserves unipSpace hn ρ 0
  have ht_pres : ∀ (a : (F p n)ˣ) (v : V),
      v ∈ unipSpace hn ρ 0 → ρ (t a) v ∈ unipSpace hn ρ 0 := by
    intro a v hv
    rw [mem_unipSpace_iff] at hv ⊢
    intro x
    have hconj : u x * t a = t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x) := by
      have h := t_conj_u a⁻¹ x
      simp only [map_inv, inv_inv] at h
      calc u x * t a = t a * ((t a)⁻¹ * u x * t a) := by group
        _ = t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x) := by rw [h]
    calc ρ (u x) (ρ (t a) v) = ρ (u x * t a) v := by rw [map_mul]; rfl
      _ = ρ (t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x)) v := by rw [hconj]
      _ = ρ (t a) (ρ (u _) v) := by rw [map_mul]; rfl
      _ = ρ (t a) (psi p n hn 0 _ • v) := by rw [hv]
      _ = psi p n hn 0 x • ρ (t a) v := by simp [psi_zero_left]
  -- Pick a generator g₀ of (F p n)ˣ; its image ρ (t g₀) on unipSpace hn ρ 0 has an eigenvalue
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (F p n)ˣ)
  let T0 : unipSpace hn ρ 0 →ₗ[ℂ] unipSpace hn ρ 0 :=
    (ρ (t g₀)).restrict (fun v hv => ht_pres g₀ v hv)
  have : Nontrivial (unipSpace hn ρ 0) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T0
  obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_eig, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hv₀_ne0 : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hT0v₀ : ρ (t g₀) v₀ = μ • v₀ := congrArg Subtype.val ((Module.End.mem_eigenspace_iff).mp hv₀_eig)
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hT0v₀
    have h1 : ρ (t g₀)⁻¹ (ρ (t g₀) v₀) = v₀ := by
      calc ρ (t g₀)⁻¹ (ρ (t g₀) v₀) = ρ ((t g₀)⁻¹ * t g₀) v₀ := by rw [map_mul]; rfl
        _ = v₀ := by simp
    rw [hT0v₀, map_zero] at h1
    exact hv₀_ne0 h1.symm
  -- Every b ∈ B acts on v₀ by a nonzero scalar
  have hB_eig : ∀ b : BSub p n, ∃ c : ℂˣ, ρ b.1 v₀ = (c : ℂ) • v₀ := by
    intro b
    obtain ⟨x, a, hb_eq⟩ := mem_BSub_eq_u_mul_t b.2
    obtain ⟨k, hk⟩ := hg₀ a
    have htk : ρ (t (g₀ ^ k)) v₀ = ((Units.mk0 μ hμ_ne ^ k : ℂˣ) : ℂ) • v₀ := by
      have hzpow : ∀ m : ℤ, ρ (t g₀ ^ m) v₀ = ((Units.mk0 μ hμ_ne ^ m : ℂˣ) : ℂ) • v₀ := by
        intro m
        cases m with
        | ofNat m =>
          induction m with
          | zero => simp
          | succ m ih =>
            simp only [Int.ofNat_eq_natCast] at ih ⊢
            rw [Nat.cast_succ, zpow_add, zpow_one, map_mul,
              Module.End.mul_apply, hT0v₀, map_smul, ih, smul_smul]
            congr 1
            simp [zpow_add, mul_comm]
        | negSucc m =>
          have hpos : ∀ r : ℕ, ρ (t g₀ ^ (r : ℤ)) v₀ = ((Units.mk0 μ hμ_ne ^ (r : ℤ) : ℂˣ) : ℂ) • v₀ := by
            intro r; induction r with
            | zero => simp
            | succ r ih =>
              rw [Nat.cast_succ, zpow_add, zpow_one, map_mul, Module.End.mul_apply,
                hT0v₀, map_smul, ih, smul_smul]
              congr 1
              simp [zpow_add, mul_comm]
          have hinv := hpos (m + 1)
          have h1 : ρ (t g₀ ^ (-((m + 1 : ℕ) : ℤ))) (ρ (t g₀ ^ ((m + 1 : ℕ) : ℤ)) v₀) = v₀ := by
            rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one]; rfl
          rw [hinv, map_smul] at h1
          have h2 : (((Units.mk0 μ hμ_ne ^ ((m + 1 : ℕ) : ℤ) : ℂˣ) : ℂ)⁻¹) •
              (((Units.mk0 μ hμ_ne ^ ((m + 1 : ℕ) : ℤ) : ℂˣ) : ℂ) • ρ (t g₀ ^ (-((m + 1 : ℕ) : ℤ))) v₀) =
              (((Units.mk0 μ hμ_ne ^ ((m + 1 : ℕ) : ℤ) : ℂˣ) : ℂ)⁻¹) • v₀ := congrArg _ h1
          rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at h2
          simp only [Int.negSucc_eq, ← Nat.cast_succ]
          have h3 : (((Units.mk0 μ hμ_ne ^ (-((m + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)) =
              (((Units.mk0 μ hμ_ne ^ ((m + 1 : ℕ) : ℤ) : ℂˣ) : ℂ))⁻¹ := by
            rw [zpow_neg, Units.val_inv_eq_inv_val]
          rw [h3]
          exact h2
      rw [map_zpow]
      exact hzpow k
    refine ⟨Units.mk0 μ hμ_ne ^ k, ?_⟩
    rw [hb_eq, map_mul, Module.End.mul_apply, ← hk, htk, map_smul,
      (mem_unipSpace_iff hn ρ 0 v₀).mp hv₀_mem x, psi_zero_left, one_smul]
  -- Extract canonical homomorphism χ : BSub p n →* ℂˣ
  let χFun : BSub p n → ℂˣ := fun b => Classical.choose (hB_eig b)
  have hχ_spec : ∀ b : BSub p n, ρ b.1 v₀ = (χFun b : ℂ) • v₀ :=
    fun b => Classical.choose_spec (hB_eig b)
  let χ : BSub p n →* ℂˣ :=
    { toFun := χFun
      map_one' := by
        ext
        have h1 := hχ_spec 1
        simp only [Subgroup.coe_one, map_one, Module.End.one_apply] at h1
        exact smul_left_injective ℂ hv₀_ne0 (h1.symm.trans (one_smul ℂ v₀).symm)
      map_mul' := fun b₁ b₂ => by
        ext
        have h12 := hχ_spec (b₁ * b₂)
        have h1 := hχ_spec b₁
        have h2 := hχ_spec b₂
        simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, h2, map_smul, h1, smul_smul,
          mul_comm] at h12
        exact smul_left_injective ℂ hv₀_ne0 h12.symm }
  have hχ_apply : ∀ b : BSub p n, ρ b.1 v₀ = (χ b : ℂ) • v₀ := hχ_spec
  have hχU : ∀ x : F p n, χ ⟨u x, u_mem_BSub x⟩ = 1 := by
    intro x; ext
    have h1 := hχ_apply ⟨u x, u_mem_BSub x⟩
    have h2 := (mem_unipSpace_iff hn ρ 0 v₀).mp hv₀_mem x
    simp only [psi_zero_left, one_smul] at h2
    exact smul_left_injective ℂ hv₀_ne0 (h1.symm.trans (h2.trans (one_smul ℂ v₀).symm))
  -- Build nonzero G-intertwiner Ψ : IndB χ → ρ
  let Ψ : Representation.IntertwiningMap (IndB χ) ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap (IndB χ) ρ
      { toFun := fun f => ∑ g : G p n, f.1 g⁻¹ • ρ g v₀
        map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [Finset.smul_sum, smul_smul] }
      (fun h f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
        simp only [Equiv.coe_mulLeft, IndB, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv,
          mul_inv_cancel_left])
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    let f₀ : IndSpace χ :=
      ⟨fun g => if hg : g ∈ BSub p n then (χ ⟨g, hg⟩ : ℂ) else 0, fun b g => by
        dsimp only
        by_cases hg : g ∈ BSub p n
        · have hbg : b.1 * g ∈ BSub p n := (BSub p n).mul_mem b.2 hg
          rw [dif_pos hbg, dif_pos hg]
          have : (⟨b.1 * g, hbg⟩ : BSub p n) = b * ⟨g, hg⟩ := rfl
          rw [this, map_mul, Units.val_mul]
        · have hbg : b.1 * g ∉ BSub p n := fun h => hg (by
            have := (BSub p n).mul_mem ((BSub p n).inv_mem b.2) h; simpa using this)
          rw [dif_neg hbg, dif_neg hg, mul_zero]⟩
    have hval : Ψ f₀ = 0 := by rw [h0]; rfl
    have hcalc : Ψ f₀ = (Fintype.card (BSub p n) : ℂ) • v₀ := by
      change ∑ g : G p n, (if hg : g⁻¹ ∈ BSub p n then (χ ⟨g⁻¹, hg⟩ : ℂ) else 0) • ρ g v₀ = _
      have hfilt : ∀ g : G p n,
          (if hg : g⁻¹ ∈ BSub p n then (χ ⟨g⁻¹, hg⟩ : ℂ) else 0) • ρ g v₀ =
          if g ∈ BSub p n then v₀ else 0 := by
        intro g
        by_cases hg : g ∈ BSub p n
        · have hgi : g⁻¹ ∈ BSub p n := (BSub p n).inv_mem hg
          rw [dif_pos hgi, if_pos hg]
          have h1 := hχ_apply ⟨g, hg⟩
          have h2 : (⟨g⁻¹, hgi⟩ : BSub p n) = ⟨g, hg⟩⁻¹ := rfl
          rw [h1, h2, map_inv, Units.val_inv_eq_inv_val, smul_smul,
            inv_mul_cancel₀ (Units.ne_zero _), one_smul]
        · have hgi : g⁻¹ ∉ BSub p n := fun h => hg (by
            have := (BSub p n).inv_mem h; rwa [inv_inv] at this)
          rw [dif_neg hgi, if_neg hg, zero_smul]
      simp_rw [hfilt, ← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun g : G p n => g ∈ BSub p n)).card =
          Fintype.card (BSub p n) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun ⟨g, hg⟩ => ⟨g, (Finset.mem_filter.mp hg).2⟩,
           fun ⟨g, hg⟩ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩,
           fun _ => rfl, fun _ => rfl⟩
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hcalc] at hval
    have hBne : (Fintype.card (BSub p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact hv₀_ne0 ((smul_eq_zero.mp hval).resolve_left hBne)
  exact ⟨χ, hχU, Ψ, (Representation.IsIrreducible.surjective_or_eq_zero Ψ).resolve_right hΨ_ne⟩

/-- Thin wrapper around `↥K.toSubmodule` with canonical `AddCommGroup`/`Module ℂ` instances,
avoiding the nested-`Submodule` `AddCommMonoid` diamond. -/
private structure SubVec {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) where
  val : ↥K.toSubmodule

private lemma SubVec.ext {χ : BSub p n →* ℂˣ} {K : Subrepresentation (IndB χ)}
    {x y : SubVec K} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instAddCommGroupSubVec {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) :
    AddCommGroup (SubVec K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := SubVec.ext (add_assoc a.val b.val c.val)
  zero_add a := SubVec.ext (zero_add a.val)
  add_zero a := SubVec.ext (add_zero a.val)
  nsmul_zero a := SubVec.ext (zero_nsmul a.val)
  nsmul_succ n a := SubVec.ext (succ_nsmul a.val n)
  zsmul_zero' a := SubVec.ext (zero_zsmul a.val)
  zsmul_succ' n a := SubVec.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := SubVec.ext (negSucc_zsmul a.val n)
  neg_add_cancel a := SubVec.ext (neg_add_cancel a.val)
  add_comm a b := SubVec.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := SubVec.ext (sub_eq_add_neg a.val b.val)

private instance instModuleSubVec {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) :
    Module ℂ (SubVec K) where
  smul c x := ⟨c • x.val⟩
  one_smul x := SubVec.ext (one_smul ℂ x.val)
  mul_smul c d x := SubVec.ext (mul_smul c d x.val)
  smul_zero c := SubVec.ext (smul_zero c)
  smul_add c x y := SubVec.ext (smul_add c x.val y.val)
  add_smul c d x := SubVec.ext (add_smul c d x.val)
  zero_smul x := SubVec.ext (zero_smul ℂ x.val)

private def subVecEquiv {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) :
    SubVec K ≃ₗ[ℂ] ↥K.toSubmodule where
  toFun := SubVec.val
  invFun := SubVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instFiniteSubVec {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) :
    Module.Finite ℂ (SubVec K) :=
  Module.Finite.of_injective
    (((IndSpace χ).subtype.comp K.toSubmodule.subtype).comp (subVecEquiv K).toLinearMap)
    (fun _ _ h => SubVec.ext (Subtype.ext (Subtype.ext h)))

private instance instFreeSubVec {χ : BSub p n →* ℂˣ} (K : Subrepresentation (IndB χ)) :
    Module.Free ℂ (SubVec K) :=
  Module.Free.of_divisionRing ℂ (SubVec K)

/-- Canonical `Representation` on `SubVec K`. -/
private def subRep (χ : BSub p n →* ℂˣ) (K : Subrepresentation (IndB χ)) :
    Representation ℂ (G p n) (SubVec K) where
  toFun g :=
    { toFun := fun x => ⟨K.toRepresentation g x.val⟩
      map_add' := fun x y => SubVec.ext (map_add (K.toRepresentation g) x.val y.val)
      map_smul' := fun c x => SubVec.ext (map_smul (K.toRepresentation g) c x.val) }
  map_one' := by
    ext x; apply SubVec.ext; exact congrArg (fun T => T x.val) (map_one K.toRepresentation)
  map_mul' g₁ g₂ := by
    ext x; apply SubVec.ext; exact congrArg (fun T => T x.val) (map_mul K.toRepresentation g₁ g₂)

/-- Endomorphism-ring dimension superadditivity for a direct-sum split of `IndB χ`. -/
private lemma finrank_end_split_IndB (χ : BSub p n →* ℂˣ)
    (K K' : Subrepresentation (IndB χ)) (hKK' : IsCompl K.toSubmodule K'.toSubmodule) :
    Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) +
    Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K') (subRep χ K')) ≤
    Module.finrank ℂ (Representation.IntertwiningMap (IndB χ) (IndB χ)) := by
  let eSplit : IndSpace χ ≃ₗ[ℂ] SubVec K × SubVec K' :=
    (Submodule.prodEquivOfIsCompl K.toSubmodule K'.toSubmodule hKK').symm.trans
      (LinearEquiv.prodCongr (subVecEquiv K).symm (subVecEquiv K').symm)
  let embEnd :
      (Representation.IntertwiningMap (subRep χ K) (subRep χ K) ×
       Representation.IntertwiningMap (subRep χ K') (subRep χ K')) →ₗ[ℂ]
      Representation.IntertwiningMap (IndB χ) (IndB χ) :=
    { toFun := fun ⟨A, B⟩ =>
        LinearMap.intertwiningMap_of_isIntertwiningMap (IndB χ) (IndB χ)
          (eSplit.symm.toLinearMap.comp ((LinearMap.prodMap A.toLinearMap B.toLinearMap).comp eSplit.toLinearMap))
          (fun g f => by
            simp only [LinearMap.comp_apply]
            rcases h : eSplit f with ⟨u, v⟩
            have hf : f = u.val.1 + v.val.1 := by
              have := congrArg eSplit.symm h
              rw [eSplit.symm_apply_apply] at this
              exact this
            have hgf : eSplit (IndB χ g f) = (subRep χ K g u, subRep χ K' g v) := by
              apply eSplit.symm.injective
              rw [eSplit.symm_apply_apply, hf, map_add]; rfl
            change eSplit.symm ((LinearMap.prodMap A.toLinearMap B.toLinearMap) (eSplit (IndB χ g f))) =
              IndB χ g (eSplit.symm ((LinearMap.prodMap A.toLinearMap B.toLinearMap) (u, v)))
            rw [hgf, LinearMap.prodMap_apply, LinearMap.prodMap_apply]
            have hA := congrArg (fun T => T u) (A.isIntertwining' g)
            have hB := congrArg (fun T => T v) (B.isIntertwining' g)
            simp only [LinearMap.comp_apply] at hA hB
            rw [hA, hB]
            change (subRep χ K g (A u)).val.1 + (subRep χ K' g (B v)).val.1 =
              IndB χ g ((A u).val.1 + (B v).val.1)
            rw [map_add]; rfl)
      map_add' := fun ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro f
        change eSplit.symm (A₁ (eSplit f).1 + A₂ (eSplit f).1, B₁ (eSplit f).2 + B₂ (eSplit f).2) =
          eSplit.symm (A₁ (eSplit f).1, B₁ (eSplit f).2) + eSplit.symm (A₂ (eSplit f).1, B₂ (eSplit f).2)
        rw [← map_add]; rfl
      map_smul' := fun c ⟨A, B⟩ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro f
        change eSplit.symm (c • A (eSplit f).1, c • B (eSplit f).2) =
          c • eSplit.symm (A (eSplit f).1, B (eSplit f).2)
        rw [← map_smul eSplit.symm]; rfl }
  have hemb_inj : Function.Injective embEnd := by
    intro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
    have hK : A₁ = A₂ := by
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro u
      apply SubVec.ext
      apply Subtype.ext
      have heu : eSplit u.val.1 = (u, 0) := by
        apply eSplit.symm.injective; rw [eSplit.symm_apply_apply]
        change u.val.1 = u.val.1 + 0; rw [add_zero]
      have h1 : (embEnd (A₁, B₁)) u.val.1 = (A₁ u).val.1 := by
        change eSplit.symm (LinearMap.prodMap A₁.toLinearMap B₁.toLinearMap (eSplit u.val.1)) = _
        rw [heu]; change (A₁ u).val.1 + (B₁ 0).val.1 = (A₁ u).val.1
        rw [map_zero]; exact add_zero _
      have h2 : (embEnd (A₂, B₂)) u.val.1 = (A₂ u).val.1 := by
        change eSplit.symm (LinearMap.prodMap A₂.toLinearMap B₂.toLinearMap (eSplit u.val.1)) = _
        rw [heu]; change (A₂ u).val.1 + (B₂ 0).val.1 = (A₂ u).val.1
        rw [map_zero]; exact add_zero _
      have h12 : (embEnd (A₁, B₁)) u.val.1 = (embEnd (A₂, B₂)) u.val.1 := congrArg (fun T => T u.val.1) h
      rw [h1, h2] at h12; exact h12
    have hK' : B₁ = B₂ := by
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      apply SubVec.ext
      apply Subtype.ext
      have hev : eSplit v.val.1 = (0, v) := by
        apply eSplit.symm.injective; rw [eSplit.symm_apply_apply]
        change v.val.1 = 0 + v.val.1; rw [zero_add]
      have h1 : (embEnd (A₁, B₁)) v.val.1 = (B₁ v).val.1 := by
        change eSplit.symm (LinearMap.prodMap A₁.toLinearMap B₁.toLinearMap (eSplit v.val.1)) = _
        rw [hev]; change (A₁ 0).val.1 + (B₁ v).val.1 = (B₁ v).val.1
        rw [map_zero]; exact zero_add _
      have h2 : (embEnd (A₂, B₂)) v.val.1 = (B₂ v).val.1 := by
        change eSplit.symm (LinearMap.prodMap A₂.toLinearMap B₂.toLinearMap (eSplit v.val.1)) = _
        rw [hev]; change (A₂ 0).val.1 + (B₂ v).val.1 = (B₂ v).val.1
        rw [map_zero]; exact zero_add _
      have h12 : (embEnd (A₁, B₁)) v.val.1 = (embEnd (A₂, B₂)) v.val.1 := congrArg (fun T => T v.val.1) h
      rw [h1, h2] at h12; exact h12
    exact Prod.ext hK hK'
  have : Module.Finite ℂ ↥(IndSpace χ) :=
    Module.Finite.of_injective (IndSpace χ).subtype Subtype.val_injective
  have : Module.Free ℂ ↥(IndSpace χ) := Module.Free.of_divisionRing ℂ ↥(IndSpace χ)
  have : Module.Finite ℂ (Representation.IntertwiningMap (IndB χ) (IndB χ)) :=
    Module.Finite.of_injective
      ({ toFun := fun T => T.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Representation.IntertwiningMap (IndB χ) (IndB χ) →ₗ[ℂ] (IndSpace χ →ₗ[ℂ] IndSpace χ))
      (fun _ _ h => Representation.IntertwiningMap.ext h)
  have : Module.Free ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) :=
    Module.Free.of_divisionRing ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K))
  have : Module.Free ℂ (Representation.IntertwiningMap (subRep χ K') (subRep χ K')) :=
    Module.Free.of_divisionRing ℂ (Representation.IntertwiningMap (subRep χ K') (subRep χ K'))
  have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
  rw [Module.finrank_prod] at hle
  exact hle

/-- A nonzero subrepresentation of `IndB χ` with 1-dimensional endomorphism ring is irreducible. -/
private lemma isIrreducible_of_finrank_end_eq_one_IndB (χ : BSub p n →* ℂˣ)
    (K : Subrepresentation (IndB χ)) (hKbot : K.toSubmodule ≠ ⊥)
    (hK_end_one : Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) = 1) :
    (subRep χ K).IsIrreducible := by
  have hntK : Nontrivial (SubVec K) := by
    have : Nontrivial K.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hKbot
    obtain ⟨u, hu⟩ := exists_ne (0 : K.toSubmodule)
    exact ⟨⟨⟨u⟩, 0, fun h => hu (congrArg SubVec.val h)⟩⟩
  have : Nontrivial (Subrepresentation (subRep χ K)) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    obtain ⟨u, hu⟩ := exists_ne (0 : SubVec K)
    have hmem : u ∈ (⊤ : Subrepresentation (subRep χ K)).toSubmodule := trivial
    rw [← h] at hmem
    exact hu hmem
  rw [Representation.IsIrreducible]
  refine ⟨fun L => ?_⟩
  by_cases hLbot : L = ⊥
  · left; exact hLbot
  · right
    by_contra hLtop
    let embK : SubVec K →ₗ[ℂ] IndSpace χ := K.toSubmodule.subtype.comp (subVecEquiv K).toLinearMap
    let L_ind : Subrepresentation (IndB χ) :=
      { toSubmodule := L.toSubmodule.map embK
        apply_mem_toSubmodule := fun g x hx => by
          rcases hx with ⟨u, hu, rfl⟩
          exact ⟨subRep χ K g u, L.apply_mem_toSubmodule g hu, rfl⟩ }
    obtain ⟨L'_ind, hLL'⟩ := exists_orth_compl_IndB χ L_ind
    let L' : Subrepresentation (subRep χ K) :=
      { toSubmodule := L'_ind.toSubmodule.comap embK
        apply_mem_toSubmodule := fun g u hu => L'_ind.apply_mem_toSubmodule g hu }
    have hcomplK : IsCompl L.toSubmodule L'.toSubmodule := by
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro u ⟨huL, huL'⟩
        have h1 : embK u ∈ L_ind.toSubmodule := ⟨u, huL, rfl⟩
        have h2 : embK u ∈ L'_ind.toSubmodule := huL'
        have h0 : embK u ∈ L_ind.toSubmodule ⊓ L'_ind.toSubmodule := ⟨h1, h2⟩
        rw [hLL'.inf_eq_bot] at h0
        exact SubVec.ext (Subtype.ext h0)
      · rw [codisjoint_iff, eq_top_iff]
        intro u _
        have hmem : embK u ∈ L_ind.toSubmodule ⊔ L'_ind.toSubmodule := by
          rw [hLL'.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem
        obtain ⟨x, ⟨a, haL, rfl⟩, y, hyL', hxy⟩ := hmem
        have hyK : y ∈ K.toSubmodule := by
          have : y = u.val.1 - a.val.1 := eq_sub_of_add_eq' hxy
          rw [this]; exact Submodule.sub_mem _ u.val.2 a.val.2
        rw [Submodule.mem_sup]
        exact ⟨a, haL, ⟨⟨y, hyK⟩⟩, hyL', SubVec.ext (Subtype.ext hxy)⟩
    let eK := (Submodule.prodEquivOfIsCompl L.toSubmodule L'.toSubmodule hcomplK).symm
    let projL : Representation.IntertwiningMap (subRep χ K) (subRep χ K) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap (subRep χ K) (subRep χ K)
        { toFun := fun u => (eK u).1.1
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
        (fun g u => by
          rcases h : eK u with ⟨a, b⟩
          have hu : u = a.1 + b.1 := by
            have := congrArg eK.symm h
            rw [eK.symm_apply_apply] at this
            exact this
          have hgu : eK (subRep χ K g u) =
              (⟨subRep χ K g a.1, L.apply_mem_toSubmodule g a.2⟩,
               ⟨subRep χ K g b.1, L'.apply_mem_toSubmodule g b.2⟩) := by
            apply eK.symm.injective
            rw [eK.symm_apply_apply, hu, map_add]; rfl
          change (eK (subRep χ K g u)).1.1 = subRep χ K g (eK u).1.1
          rw [hgu, h])
    let idK : Representation.IntertwiningMap (subRep χ K) (subRep χ K) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap (subRep χ K) (subRep χ K)
        LinearMap.id (fun _ _ => rfl)
    have hL_ne_bot : L.toSubmodule ≠ ⊥ := fun h => hLbot (Subrepresentation.toSubmodule_injective h)
    have hL'_ne_bot : L'.toSubmodule ≠ ⊥ := by
      intro h
      apply hLtop; apply Subrepresentation.toSubmodule_injective
      have := hcomplK.sup_eq_top
      rwa [h, sup_bot_eq] at this
    obtain ⟨a, haL, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne_bot
    obtain ⟨b, hbL', hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL'_ne_bot
    have hpa : projL a = a := by
      have he : eK a = (⟨a, haL⟩, 0) := by
        apply eK.symm.injective; rw [eK.symm_apply_apply]
        change a = a + 0; rw [add_zero]
      change (eK a).1.1 = a; rw [he]
    have hpb : projL b = 0 := by
      have he : eK b = (0, ⟨b, hbL'⟩) := by
        apply eK.symm.injective; rw [eK.symm_apply_apply]
        change b = 0 + b; rw [zero_add]
      change (eK b).1.1 = 0; rw [he]; rfl
    have hli : LinearIndependent ℂ ![projL, idK] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcb := congrArg (fun T => T b) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcb
      have hcb' : c 0 • projL b + c 1 • idK b = 0 := hcb
      rw [hpb, smul_zero, zero_add] at hcb'
      have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [idK] using hcb')).resolve_right hb0
      have hca := congrArg (fun T => T a) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hca
      have hca' : c 0 • projL a + c 1 • idK a = 0 := hca
      rw [hc1, zero_smul, add_zero, hpa] at hca'
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hca').resolve_right ha0
      intro i; fin_cases i <;> assumption
    have h2 : 2 ≤ Module.finrank ℂ
        (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) := by
      simpa using hli.fintype_card_le_finrank
    omega

/-- Case 3a: `p ≠ 2` and `unipSpace hn ρ 0 ≠ ⊥`. -/
private lemma case_odd_unip_fixed {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hn : 0 < n) (hp2 : p ≠ 2) (ρ : Representation ℂ (G p n) V) [ρ.IsIrreducible]
    (hfs : fsIndicator ρ = -1) (hfix : unipSpace hn ρ 0 ≠ ⊥) : False := by
  classical
  obtain ⟨χ, hχU, Ψ, hΨ_surj⟩ := exists_borel_char_and_surj hn ρ hfix
  let K : Subrepresentation (IndB χ) :=
    { toSubmodule := LinearMap.ker Ψ.toLinearMap
      apply_mem_toSubmodule := fun g f hf => by
        rw [LinearMap.mem_ker] at hf ⊢
        have h := congrArg (fun T => T f) (Ψ.isIntertwining' g)
        simp only [LinearMap.comp_apply] at h
        rw [h, hf, map_zero] }
  obtain ⟨K', hKK'⟩ := exists_orth_compl_IndB χ K
  let eSplit : IndSpace χ ≃ₗ[ℂ] SubVec K × SubVec K' :=
    (Submodule.prodEquivOfIsCompl K.toSubmodule K'.toSubmodule hKK').symm.trans
      (LinearEquiv.prodCongr (subVecEquiv K).symm (subVecEquiv K').symm)
  have hchar_add : ∀ g : G p n,
      (IndB χ).character g =
        (subRep χ K).character g + (subRep χ K').character g := by
    intro g
    have hconj : eSplit.conj (IndB χ g) =
        LinearMap.prodMap (subRep χ K g) (subRep χ K' g) := by
      apply LinearMap.ext; rintro ⟨⟨⟨u, hu⟩⟩, ⟨⟨v, hv⟩⟩⟩
      have h1 : eSplit.symm (⟨⟨u, hu⟩⟩, ⟨⟨v, hv⟩⟩) = u + v := rfl
      have h2 : IndB χ g (u + v) = IndB χ g u + IndB χ g v := map_add _ _ _
      have h3 : eSplit (IndB χ g u + IndB χ g v) =
          (⟨⟨IndB χ g u, K.apply_mem_toSubmodule g hu⟩⟩,
           ⟨⟨IndB χ g v, K'.apply_mem_toSubmodule g hv⟩⟩) := by
        apply eSplit.symm.injective
        rw [eSplit.symm_apply_apply]; rfl
      change eSplit (IndB χ g (eSplit.symm (⟨⟨u, hu⟩⟩, ⟨⟨v, hv⟩⟩))) =
        (subRep χ K g ⟨⟨u, hu⟩⟩, subRep χ K' g ⟨⟨v, hv⟩⟩)
      rw [h1, h2, h3]
      rfl
    rw [Representation.character,
      ← LinearMap.trace_conj' (M := IndSpace χ) (N := SubVec K × SubVec K') (IndB χ g) eSplit,
      hconj, LinearMap.trace_prodMap']
    rfl
  have hK'_iso : Representation.Equiv (subRep χ K') ρ := by
    let φ : Representation.IntertwiningMap (subRep χ K') ρ :=
      LinearMap.intertwiningMap_of_isIntertwiningMap (subRep χ K') ρ
        (Ψ.toLinearMap.comp (K'.toSubmodule.subtype.comp (subVecEquiv K').toLinearMap))
        (fun g v => congrArg (fun T => T v.val.1) (Ψ.isIntertwining' g))
    refine Representation.IntertwiningMap.ofBijective φ ⟨?_, ?_⟩
    · intro v₁ v₂ hv
      have hker : v₁.val.1 - v₂.val.1 ∈ K.toSubmodule := by
        rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hv
      have hK'mem : v₁.val.1 - v₂.val.1 ∈ K'.toSubmodule := Submodule.sub_mem _ v₁.val.2 v₂.val.2
      have h0 : v₁.val.1 - v₂.val.1 = 0 := by
        have hmem : v₁.val.1 - v₂.val.1 ∈ K.toSubmodule ⊓ K'.toSubmodule := ⟨hker, hK'mem⟩
        rw [hKK'.inf_eq_bot] at hmem; exact hmem
      exact SubVec.ext (Subtype.ext (sub_eq_zero.mp h0))
    · intro w
      obtain ⟨f, rfl⟩ := hΨ_surj w
      have hmem : f ∈ K.toSubmodule ⊔ K'.toSubmodule := by rw [hKK'.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, hu, v, hv, rfl⟩ := hmem
      refine ⟨⟨⟨v, hv⟩⟩, ?_⟩
      change Ψ.toLinearMap v = Ψ.toLinearMap (u + v)
      rw [map_add, LinearMap.mem_ker.mp hu, zero_add]
  have hfs_add : fsIndicator (IndB χ) = fsIndicator (subRep χ K) + fsIndicator ρ := by
    simp only [fsIndicator, finsum_eq_sum_of_fintype, hchar_add, Finset.sum_add_distrib, mul_add]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    exact congrFun (Representation.char_iso hK'_iso) (g ^ 2)
  have hfin_K' : Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K') (subRep χ K')) = 1 := by
    let eEnd : Representation.IntertwiningMap (subRep χ K') (subRep χ K') ≃ₗ[ℂ]
        Representation.IntertwiningMap ρ ρ :=
      { toFun := fun T =>
          LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ
            (hK'_iso.toLinearEquiv.toLinearMap.comp (T.toLinearMap.comp hK'_iso.toLinearEquiv.symm.toLinearMap))
            (fun g v => by
              simp only [LinearMap.comp_apply]
              have h1 : hK'_iso.toLinearEquiv.symm (ρ g v) = subRep χ K' g (hK'_iso.toLinearEquiv.symm v) :=
                congrArg (fun h => h v) (hK'_iso.symm.toIntertwiningMap.isIntertwining' g)
              have h2 : T.toLinearMap (subRep χ K' g (hK'_iso.toLinearEquiv.symm v)) =
                  subRep χ K' g (T.toLinearMap (hK'_iso.toLinearEquiv.symm v)) :=
                congrArg (fun h => h (hK'_iso.toLinearEquiv.symm v)) (T.isIntertwining' g)
              have h3 : hK'_iso.toLinearEquiv (subRep χ K' g (T.toLinearMap (hK'_iso.toLinearEquiv.symm v))) =
                  ρ g (hK'_iso.toLinearEquiv (T.toLinearMap (hK'_iso.toLinearEquiv.symm v))) :=
                congrArg (fun h => h (T (hK'_iso.toLinearEquiv.symm v))) (hK'_iso.toIntertwiningMap.isIntertwining' g)
              change hK'_iso.toLinearEquiv (T.toLinearMap (hK'_iso.toLinearEquiv.symm (ρ g v))) =
                ρ g (hK'_iso.toLinearEquiv (T.toLinearMap (hK'_iso.toLinearEquiv.symm v)))
              rw [h1, h2, h3])
        invFun := fun S =>
          LinearMap.intertwiningMap_of_isIntertwiningMap (subRep χ K') (subRep χ K')
            (hK'_iso.toLinearEquiv.symm.toLinearMap.comp (S.toLinearMap.comp hK'_iso.toLinearEquiv.toLinearMap))
            (fun g v => by
              simp only [LinearMap.comp_apply]
              have h1 : hK'_iso.toLinearEquiv (subRep χ K' g v) = ρ g (hK'_iso.toLinearEquiv v) :=
                congrArg (fun h => h v) (hK'_iso.toIntertwiningMap.isIntertwining' g)
              have h2 : S.toLinearMap (ρ g (hK'_iso.toLinearEquiv v)) = ρ g (S.toLinearMap (hK'_iso.toLinearEquiv v)) :=
                congrArg (fun h => h (hK'_iso.toLinearEquiv v)) (S.isIntertwining' g)
              have h3 : hK'_iso.toLinearEquiv.symm (ρ g (S.toLinearMap (hK'_iso.toLinearEquiv v))) =
                  subRep χ K' g (hK'_iso.toLinearEquiv.symm (S.toLinearMap (hK'_iso.toLinearEquiv v))) :=
                congrArg (fun h => h (S (hK'_iso.toLinearEquiv v))) (hK'_iso.symm.toIntertwiningMap.isIntertwining' g)
              change hK'_iso.toLinearEquiv.symm (S.toLinearMap (hK'_iso.toLinearEquiv (subRep χ K' g v))) =
                subRep χ K' g (hK'_iso.toLinearEquiv.symm (S.toLinearMap (hK'_iso.toLinearEquiv v)))
              rw [h1, h2, h3])
        map_add' := fun _ _ => by ext v; simp
        map_smul' := fun _ _ => by ext v; simp
        left_inv := fun T => by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
          change hK'_iso.toLinearEquiv.symm (hK'_iso.toLinearEquiv (T.toLinearMap (hK'_iso.toLinearEquiv.symm (hK'_iso.toLinearEquiv v)))) = T.toLinearMap v
          simp only [LinearEquiv.symm_apply_apply]
        right_inv := fun S => by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
          change hK'_iso.toLinearEquiv (hK'_iso.toLinearEquiv.symm (S.toLinearMap (hK'_iso.toLinearEquiv (hK'_iso.toLinearEquiv.symm v)))) = S.toLinearMap v
          simp only [LinearEquiv.apply_symm_apply] }
    rw [eEnd.finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]
  have hdim_sum : Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) + 1 ≤
      Module.finrank ℂ (Representation.IntertwiningMap (IndB χ) (IndB χ)) := by
    have hle := finrank_end_split_IndB χ K K' hKK'
    omega
  have hfs_Ind := fsIndicator_IndB_odd hn hp2 χ
  have hdim_Ind := finrank_end_IndB_le χ hχU
  by_cases hKbot : K.toSubmodule = ⊥
  · have hfsK0 : fsIndicator (subRep χ K) = 0 := by
      have : Subsingleton (SubVec K) :=
        ⟨fun x y => SubVec.ext (by
          have : Subsingleton K.toSubmodule := (Submodule.subsingleton_iff_eq_bot).mpr hKbot
          exact Subsingleton.elim _ _)⟩
      have hzero : ∀ f : SubVec K →ₗ[ℂ] SubVec K, f = 0 :=
        fun f => LinearMap.ext fun x => Subsingleton.elim _ _
      simp [fsIndicator, Representation.character, hzero]
    rw [hfs_Ind, hfsK0, zero_add, hfs] at hfs_add
    split_ifs at hfs_add <;> norm_num at hfs_add
  · have hntK : Nontrivial (SubVec K) := by
      have : Nontrivial K.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hKbot
      obtain ⟨u, hu⟩ := exists_ne (0 : K.toSubmodule)
      exact ⟨⟨⟨u⟩, 0, fun h => hu (congrArg SubVec.val h)⟩⟩
    have hK_end_pos : 1 ≤ Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) := by
      have hid_ne : (LinearMap.intertwiningMap_of_isIntertwiningMap (subRep χ K) (subRep χ K)
          LinearMap.id (fun _ _ => rfl)) ≠ 0 := by
        intro h0
        obtain ⟨u, hu⟩ := exists_ne (0 : SubVec K)
        have := congrArg (fun T => T u) h0
        exact hu this
      exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr ⟨⟨_, 0, hid_ne⟩⟩)
    have hall : ∀ b : BSub p n, χ b ^ 2 = 1 := by
      by_contra hnot
      rw [if_neg hnot] at hdim_Ind
      omega
    rw [if_pos hall] at hfs_Ind hdim_Ind
    have hK_end_one : Module.finrank ℂ (Representation.IntertwiningMap (subRep χ K) (subRep χ K)) = 1 := by
      omega
    have : (subRep χ K).IsIrreducible :=
      isIrreducible_of_finrank_end_eq_one_IndB χ K hKbot hK_end_one
    have hre_le := fsIndicator_re_le_one (subRep χ K)
    have hre_eq := congrArg Complex.re hfs_add
    rw [hfs_Ind, hfs] at hre_eq
    simp at hre_eq
    linarith

end CaseMod4Eq3_Fixed

section CaseMod4Eq3_Cuspidal

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- Every element of a finite field is a sum of two squares (pigeonhole on squares). -/
private lemma exists_sum_sq_eq (r : F p n) : ∃ x y : F p n, x ^ 2 + y ^ 2 = r := by
  classical
  by_cases hp2 : p = 2
  · have h2 : (2 : F p n) = 0 := by
      have h : ((2 : ℕ) : F p n) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero (F p n) p
      simpa using h
    -- In char 2, x ↦ x^2 is injective hence surjective on finite F
    have hinj : Function.Injective (fun x : F p n => x ^ 2) := fun x y hxy => by
      have hdiff : (x - y) ^ 2 = 0 := by
        have : (x - y) ^ 2 = x ^ 2 - y ^ 2 + (2 : F p n) * (y ^ 2 - x * y) := by ring
        rw [this, h2]; simp [hxy]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) r
    exact ⟨x, 0, by simp [hx]⟩
  · have h2ne : (2 : F p n) ≠ 0 := by
      intro h2
      have hchar : CharP (F p n) p := inferInstance
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp.out.two_le
      exact hp2 (by omega)
    let S₁ : Finset (F p n) := Finset.univ.image (fun x : F p n => x ^ 2)
    let S₂ : Finset (F p n) := Finset.univ.image (fun y : F p n => r - y ^ 2)
    have hcardS₁ : 2 * S₁.card ≥ Fintype.card (F p n) + 1 := by
      -- Map x ↦ x² has fiber size 1 at 0 and ≤ 2 elsewhere
      have hsum : ∑ s ∈ S₁, (Finset.univ.filter (fun x : F p n => x ^ 2 = s)).card =
          Fintype.card (F p n) := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : F p n => x ^ 2)
          (s := Finset.univ) (t := S₁) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)),
          Finset.card_univ]
      have h0in : (0 : F p n) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have hfib0 : (Finset.univ.filter (fun x : F p n => x ^ 2 = 0)).card = 1 := by
        have : Finset.univ.filter (fun x : F p n => x ^ 2 = 0) = {0} := by
          ext x; simp
        rw [this, Finset.card_singleton]
      have hfib_le : ∀ s ∈ S₁, (Finset.univ.filter (fun x : F p n => x ^ 2 = s)).card ≤ 2 := by
        intro s hs
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hs
        have hsub : Finset.univ.filter (fun x : F p n => x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
          intro x hx
          have hsq : (x - x₀) * (x + x₀) = 0 := by
            have := (Finset.mem_filter.mp hx).2; linear_combination this
          rcases mul_eq_zero.mp hsq with h1 | h2
          · simp [sub_eq_zero.mp h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hle : ∑ s ∈ S₁, (Finset.univ.filter (fun x : F p n => x ^ 2 = s)).card ≤
          1 + 2 * (S₁.card - 1) := by
        rw [← Finset.add_sum_erase _ _ h0in, hfib0]
        have hrest : ∑ s ∈ S₁.erase 0, (Finset.univ.filter (fun x : F p n => x ^ 2 = s)).card ≤
            ∑ _s ∈ S₁.erase 0, 2 :=
          Finset.sum_le_sum fun s hs => hfib_le s (Finset.mem_of_mem_erase hs)
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0in, mul_comm] at hrest
        omega
      have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0in⟩
      omega
    have hcardS₂ : S₂.card = S₁.card := by
      have : S₂ = S₁.image (fun z => r - z) := by
        ext z; simp [S₁, S₂]
      rw [this, Finset.card_image_of_injective _ (fun a b h => by linear_combination -h)]
    have hnot_disj : ¬ Disjoint S₁ S₂ := by
      intro hdisj
      have hu := Finset.card_union_of_disjoint hdisj
      have hle : (S₁ ∪ S₂).card ≤ Fintype.card (F p n) := Finset.card_le_univ _
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨z, hz1, hz2⟩ := hnot_disj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
    exact ⟨x, y, by linear_combination -hy⟩

/-- Non-split torus `KSL ≤ SL(2, F)` of matrices `[x, -y; y, x]` with `x^2 + y^2 = 1`. -/
private def KSL (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (SL2 p n) where
  carrier := {A : SL2 p n |
    (A : Matrix (Fin 2) (Fin 2) (F p n)) 0 0 = (A : Matrix (Fin 2) (Fin 2) (F p n)) 1 1 ∧
    (A : Matrix (Fin 2) (Fin 2) (F p n)) 0 1 = -((A : Matrix (Fin 2) (Fin 2) (F p n)) 1 0)}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    obtain ⟨a₁, b₁, c₁, d₁, hd₁, rfl⟩ := sl2_eq_mkSL A
    obtain ⟨a₂, b₂, c₂, d₂, hd₂, rfl⟩ := sl2_eq_mkSL B
    simp only [Set.mem_ofPred_eq, mkSL_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hA hB
    rcases hA with ⟨rfl, rfl⟩; rcases hB with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  inv_mem' {A} hA := by
    obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
    simp only [Set.mem_ofPred_eq, mkSL_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hA
    rcases hA with ⟨rfl, rfl⟩
    have hinv : (mkSL a (-c) c a hdet)⁻¹ = mkSL a c (-c) a (by linear_combination hdet) := by
      apply inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    show ((mkSL a (-c) c a hdet)⁻¹ : SL2 p n).1 0 0 =
        ((mkSL a (-c) c a hdet)⁻¹ : SL2 p n).1 1 1 ∧
      ((mkSL a (-c) c a hdet)⁻¹ : SL2 p n).1 0 1 =
        -(((mkSL a (-c) c a hdet)⁻¹ : SL2 p n).1 1 0)
    rw [hinv]; simp

private lemma KSL_comm (A B : KSL p n) : A * B = B * A := by
  ext i j
  obtain ⟨a₁, b₁, c₁, d₁, hd₁, hA⟩ := sl2_eq_mkSL A.1
  obtain ⟨a₂, b₂, c₂, d₂, hd₂, hB⟩ := sl2_eq_mkSL B.1
  have h1 := A.2; have h2 := B.2
  rw [hA] at h1; rw [hB] at h2
  simp only [KSL, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
    mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
  change (A.1 * B.1).1 i j = (B.1 * A.1).1 i j
  rw [hA, hB]
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Non-split torus `KSub ≤ PSL(2, F)`. -/
private def KSub (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (G p n) :=
  (KSL p n).map (proj p n)

private lemma proj_mem_KSub_iff (A : SL2 p n) :
    proj p n A ∈ KSub p n ↔ A ∈ KSL p n := by
  simp only [KSub, Subgroup.mem_map]
  constructor
  · rintro ⟨M, hM, hproj⟩
    rw [proj_eq_iff] at hproj
    rcases hproj with rfl | hneg
    · exact hM
    · rw [hneg] at hM
      rcases hM with ⟨h1, h2⟩
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_inj, neg_neg] at h1 h2
      exact ⟨h1, by linear_combination -h2⟩
  · intro hA; exact ⟨A, hA, rfl⟩

/-- When `q % 4 = 3`, `Fintype.card (KSL p n) = q + 1` via stereographic projection. -/
private lemma card_KSL_mod4_eq3 (hq3 : Fintype.card (F p n) % 4 = 3) :
    Fintype.card (KSL p n) = Fintype.card (F p n) + 1 := by
  classical
  have hnsq : ¬ IsSquare (-1 : F p n) := by
    rw [FiniteField.isSquare_neg_one_iff]; omega
  have h1s2 : ∀ s : F p n, 1 + s ^ 2 ≠ 0 := fun s h =>
    hnsq ⟨s, by linear_combination -h⟩
  have h2ne : (2 : F p n) ≠ 0 := by
    intro h2
    apply hnsq
    exact ⟨1, by linear_combination -h2⟩
  let e : Option (F p n) ≃ KSL p n :=
    { toFun := fun o =>
        match o with
        | none => ⟨-1, ⟨by simp, by simp⟩⟩
        | some s =>
          let x : F p n := (1 - s ^ 2) / (1 + s ^ 2)
          let y : F p n := 2 * s / (1 + s ^ 2)
          have hdet : x * x - (-y) * y = 1 := by
            have hd := h1s2 s; dsimp only [x, y]; field_simp [hd]; ring
          ⟨mkSL x (-y) y x hdet, ⟨by simp, by simp⟩⟩
      invFun := fun A =>
        if A.1.1 0 0 = -1 then none else some (A.1.1 1 0 / (1 + A.1.1 0 0))
      left_inv := fun o => by
        cases o with
        | none => simp
        | some s =>
          have hd := h1s2 s
          have hne : (1 - s ^ 2) / (1 + s ^ 2) ≠ -1 := by
            intro h
            have h1 : 1 - s ^ 2 = -1 * (1 + s ^ 2) := (div_eq_iff hd).mp h
            exact h2ne (by linear_combination h1)
          dsimp only
          simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, hne, ↓reduceIte, Option.some.injEq]
          have h1x : 1 + (1 - s ^ 2) / (1 + s ^ 2) = 2 / (1 + s ^ 2) := by field_simp [hd]; ring
          rw [h1x]; field_simp [hd]
      right_inv := fun A => by
        rcases A with ⟨A, hA⟩
        obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
        change a = d ∧ b = -c at hA
        rcases hA with ⟨rfl, rfl⟩
        by_cases ha : a = -1
        · subst ha
          have hc : c = 0 := by
            have : c ^ 2 = 0 := by linear_combination hdet
            exact sq_eq_zero_iff.mp this
          subst hc
          dsimp only
          simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            ↓reduceIte]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        · dsimp only
          simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, ha, ↓reduceIte]
          have h1a : (1 : F p n) + a ≠ 0 := by intro h; apply ha; linear_combination h
          have hden : 1 + (c / (1 + a)) ^ 2 = 2 / (1 + a) := by
            field_simp [h1a]; linear_combination hdet
          have hx : (1 - (c / (1 + a)) ^ 2) / (1 + (c / (1 + a)) ^ 2) = a := by
            rw [hden]; field_simp [h1a]; linear_combination -hdet
          have hy : 2 * (c / (1 + a)) / (1 + (c / (1 + a)) ^ 2) = c := by
            rw [hden]; field_simp [h1a]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy] }
  rw [← Fintype.card_congr e, Fintype.card_option]

private lemma card_KSub_mod4_eq3 (hq3 : Fintype.card (F p n) % 4 = 3) :
    Fintype.card (KSub p n) = (Fintype.card (F p n) + 1) / 2 := by
  classical
  have h2ne : (2 : F p n) ≠ 0 := by
    intro h2
    have hnsq : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
    exact hnsq ⟨1, by linear_combination -h2⟩
  have hneg_ne : (-1 : SL2 p n) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL2 p n => M.1 0 0) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    exact h2ne (by linear_combination -h00)
  let φ : KSL p n →* KSub p n := (proj p n).subgroupMap (KSL p n)
  have hsurj : Function.Surjective φ := by rintro ⟨g, ⟨A, hA, rfl⟩⟩; exact ⟨⟨A, hA⟩, rfl⟩
  have hker : Fintype.card φ.ker = 2 := by
    have hset : (Finset.univ : Finset φ.ker).map ⟨fun x => x.1.1, fun x y h =>
        Subtype.ext (Subtype.ext h)⟩ = {1, -1} := by
      ext A
      simp only [Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨A, hA⟩, hkerA⟩, rfl⟩
        have h1 : proj p n A = proj p n 1 := by
          change φ ⟨A, hA⟩ = 1 at hkerA
          have hval : proj p n A = 1 := congrArg Subtype.val hkerA
          rw [map_one]; exact hval
        exact (proj_eq_iff A 1).mp h1
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨1, (KSL p n).one_mem⟩, φ.ker.one_mem⟩, rfl⟩
        · refine ⟨⟨⟨-1, ⟨by simp, by simp⟩⟩, ?_⟩, rfl⟩
          ext; change proj p n (-1) = 1
          rw [← map_one (proj p n), proj_eq_iff]; right; simp
    have h1 := congrArg Finset.card hset
    rw [Finset.card_map, Finset.card_univ, Finset.card_pair (Ne.symm hneg_ne)] at h1
    exact h1
  have hq : Fintype.card (KSL p n) = Fintype.card (KSub p n) * Fintype.card φ.ker := by
    let : Fintype (KSL p n ⧸ φ.ker) := Fintype.ofFinite _
    have he := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [Fintype.card_congr he.toEquiv] at hlag
    exact hlag
  rw [card_KSL_mod4_eq3 hq3, hker] at hq
  omega

/-- Auxiliary quadratic extension field `F[i]` (when `¬ IsSquare (-1)`) to show `KSub` is cyclic. -/
private structure QuadExt (p : ℕ) [Fact p.Prime] (n : ℕ) where
  re : F p n
  im : F p n
  deriving DecidableEq

private lemma QuadExt.ext {p : ℕ} [Fact p.Prime] {n : ℕ} {a b : QuadExt p n}
    (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private instance instZeroQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : Zero (QuadExt p n) := ⟨⟨0, 0⟩⟩
private instance instOneQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : One (QuadExt p n) := ⟨⟨1, 0⟩⟩
private instance instAddQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : Add (QuadExt p n) :=
  ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance instNegQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : Neg (QuadExt p n) :=
  ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance instSubQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : Sub (QuadExt p n) :=
  ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance instMulQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : Mul (QuadExt p n) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] private lemma QuadExt.zero_re : (0 : QuadExt p n).re = 0 := rfl
@[simp] private lemma QuadExt.zero_im : (0 : QuadExt p n).im = 0 := rfl
@[simp] private lemma QuadExt.one_re : (1 : QuadExt p n).re = 1 := rfl
@[simp] private lemma QuadExt.one_im : (1 : QuadExt p n).im = 0 := rfl
@[simp] private lemma QuadExt.add_re (a b : QuadExt p n) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma QuadExt.add_im (a b : QuadExt p n) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma QuadExt.neg_re (a : QuadExt p n) : (-a).re = -a.re := rfl
@[simp] private lemma QuadExt.neg_im (a : QuadExt p n) : (-a).im = -a.im := rfl
@[simp] private lemma QuadExt.sub_re (a b : QuadExt p n) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma QuadExt.sub_im (a b : QuadExt p n) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma QuadExt.mul_re (a b : QuadExt p n) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma QuadExt.mul_im (a b : QuadExt p n) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance instCommRingQuadExt {p : ℕ} [Fact p.Prime] {n : ℕ} : CommRing (QuadExt p n) where
  add_assoc a b c := by apply QuadExt.ext <;> simp [add_assoc]
  zero_add a := by apply QuadExt.ext <;> simp
  add_zero a := by apply QuadExt.ext <;> simp
  add_comm a b := by apply QuadExt.ext <;> simp [add_comm]
  neg_add_cancel a := by apply QuadExt.ext <;> simp
  sub_eq_add_neg a b := by apply QuadExt.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply QuadExt.ext <;> simp <;> ring
  one_mul a := by apply QuadExt.ext <;> simp
  mul_one a := by apply QuadExt.ext <;> simp
  mul_comm a b := by apply QuadExt.ext <;> simp <;> ring
  left_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  zero_mul a := by apply QuadExt.ext <;> simp
  mul_zero a := by apply QuadExt.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private lemma isCyclic_KSub_mod4_eq3 (hq3 : Fintype.card (F p n) % 4 = 3) :
    IsCyclic (KSub p n) := by
  classical
  have hnsq : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have hnorm_zero : ∀ x y : F p n, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    by_cases hy : y = 0
    · subst hy; simp at h; exact ⟨h, rfl⟩
    · exfalso; apply hnsq; exact ⟨x / y, by field_simp; linear_combination -h⟩
  let : Fintype (QuadExt p n) :=
    Fintype.ofEquiv (F p n × F p n)
      ⟨fun z => ⟨z.1, z.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
  let : Field (QuadExt p n) :=
    { (inferInstance : CommRing (QuadExt p n)) with
      exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
      inv := fun a =>
        let d := a.re ^ 2 + a.im ^ 2
        ⟨a.re / d, -a.im / d⟩
      mul_inv_cancel := fun a ha => by
        have hd : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
          intro h0
          rcases hnorm_zero a.re a.im h0 with ⟨h1, h2⟩
          exact ha (QuadExt.ext h1 h2)
        apply QuadExt.ext
        · change a.re * (a.re / (a.re ^ 2 + a.im ^ 2)) - a.im * (-a.im / (a.re ^ 2 + a.im ^ 2)) = 1
          field_simp; ring
        · change a.re * (-a.im / (a.re ^ 2 + a.im ^ 2)) + a.im * (a.re / (a.re ^ 2 + a.im ^ 2)) = 0
          field_simp; ring
      inv_zero := by
        apply QuadExt.ext
        · change (0 : F p n) / (0 ^ 2 + 0 ^ 2) = 0; simp
        · change -(0 : F p n) / (0 ^ 2 + 0 ^ 2) = 0; simp
      nnqsmul := _
      qsmul := _ }
  -- Embed KSL injectively into (QuadExt p n)ˣ
  let emb : KSL p n →* (QuadExt p n)ˣ :=
    { toFun := fun A =>
        Units.mkOfMulEqOne ⟨A.1.1 0 0, A.1.1 1 0⟩ ⟨A.1.1 0 0, -(A.1.1 1 0)⟩ (by
          have hdet := A.1.2; have hA := A.2
          simp only [Matrix.det_fin_two, ← hA.1, hA.2] at hdet
          show QuadExt.mk (A.1.1 0 0 * A.1.1 0 0 - A.1.1 1 0 * -(A.1.1 1 0))
            (A.1.1 0 0 * -(A.1.1 1 0) + A.1.1 1 0 * A.1.1 0 0) = QuadExt.mk 1 0
          congr 1
          · linear_combination hdet
          · ring)
      map_one' := by apply Units.ext; apply QuadExt.ext <;> rfl
      map_mul' := fun A B => by
        obtain ⟨a₁, b₁, c₁, d₁, hd₁, hA⟩ := sl2_eq_mkSL A.1
        obtain ⟨a₂, b₂, c₂, d₂, hd₂, hB⟩ := sl2_eq_mkSL B.1
        have h1 := A.2; have h2 := B.2
        rw [hA] at h1; rw [hB] at h2
        simp only [KSL, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
          mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        apply Units.ext; apply QuadExt.ext
        · change (A.1 * B.1).1 0 0 = A.1.1 0 0 * B.1.1 0 0 - A.1.1 1 0 * B.1.1 1 0
          rw [hA, hB]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
        · change (A.1 * B.1).1 1 0 = A.1.1 0 0 * B.1.1 1 0 + A.1.1 1 0 * B.1.1 0 0
          rw [hA, hB]; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring }
  have hemb_inj : Function.Injective emb := by
    intro A B h
    have h00 : A.1.1 0 0 = B.1.1 0 0 := congrArg (fun u : (QuadExt p n)ˣ => u.1.re) h
    have h10 : A.1.1 1 0 = B.1.1 1 0 := congrArg (fun u : (QuadExt p n)ˣ => u.1.im) h
    ext i j
    have hA := A.2; have hB := B.2
    fin_cases i <;> fin_cases j
    · exact h00
    · change A.1.1 0 1 = B.1.1 0 1; rw [hA.2, hB.2, h10]
    · exact h10
    · change A.1.1 1 1 = B.1.1 1 1; rw [← hA.1, ← hB.1, h00]
  have : IsCyclic (KSL p n) :=
    isCyclic_of_surjective (MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩).symm
      (MulEquiv.surjective _)
  let φ : KSL p n →* KSub p n := (proj p n).subgroupMap (KSL p n)
  exact isCyclic_of_surjective φ (by rintro ⟨g, ⟨A, hA, rfl⟩⟩; exact ⟨⟨A, hA⟩, rfl⟩)

/-- Discriminant `disc g = tr(A)^2 - 4` on `PSL(2, F)`. -/
private def disc {p : ℕ} [Fact p.Prime] {n : ℕ} : G p n → F p n :=
  Quotient.lift (fun A => (A.1 0 0 + A.1 1 1) ^ 2 - 4) (fun A B h => by
    have h' : proj p n A = proj p n B := Quotient.sound h
    rw [proj_eq_iff] at h'
    rcases h' with rfl | rfl
    · rfl
    · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; ring)

@[simp] private lemma disc_proj (A : SL2 p n) :
    disc (proj p n A) = (A.1 0 0 + A.1 1 1) ^ 2 - 4 := rfl

private lemma disc_conj (g h : G p n) : disc (h * g * h⁻¹) = disc g := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨P, rfl⟩ := proj_surjective h
  change disc (proj p n (P * A * P⁻¹)) = disc (proj p n A)
  rw [disc_proj, disc_proj]
  have htr : (P * A * P⁻¹).1 0 0 + (P * A * P⁻¹).1 1 1 = A.1 0 0 + A.1 1 1 := by
    have h1 := Matrix.trace_mul_comm (P.1 * A.1) P⁻¹.1
    have h2 : P⁻¹.1 * (P.1 * A.1) = A.1 := by
      rw [← Matrix.mul_assoc]; change (P⁻¹ * P).1 * A.1 = A.1; simp
    rw [h2] at h1
    simpa [Matrix.trace, Fin.sum_univ_two] using h1
  rw [htr]

/-- Every non-identity unipotent element (`disc g = 0, g ≠ 1`) is conjugate to some `u x` (`x ≠ 0`),
and its square is also unipotent ≠ 1 when `p ≠ 2`. -/
private lemma unip_conj_u (hp2 : p ≠ 2) {g : G p n} (hg1 : g ≠ 1) (hd : disc g = 0) :
    ∃ (h : G p n) (x : F p n), x ≠ 0 ∧ g = h * u x * h⁻¹ := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  rw [disc_proj] at hd
  have htr2 : (A.1 0 0 + A.1 1 1 - 2) * (A.1 0 0 + A.1 1 1 + 2) = 0 := by linear_combination hd
  -- Replace A by -A if trace = -2 so we have trace = 2
  suffices hpos : ∀ M : SL2 p n, proj p n M ≠ 1 → M.1 0 0 + M.1 1 1 = 2 →
      ∃ (h : G p n) (x : F p n), x ≠ 0 ∧ proj p n M = h * u x * h⁻¹ by
    rcases mul_eq_zero.mp htr2 with h1 | h2
    · exact hpos A hg1 (sub_eq_zero.mp h1)
    · have hproj : proj p n (-A) = proj p n A := (proj_eq_iff (-A) A).mpr (Or.inr rfl)
      rw [← hproj] at hg1 ⊢
      refine hpos (-A) hg1 ?_
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      linear_combination -h2
  intro M hM1 htr
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL M
  simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at htr
  have h2ne : (2 : F p n) ≠ 0 := by
    intro h2
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  by_cases hc : c = 0
  · subst hc
    have ha : (a - 1) ^ 2 = 0 := by linear_combination -hdet + a * htr
    have ha1 : a = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hd1 : d = 1 := by linear_combination htr - ha1
    subst ha1 hd1
    have hb : b ≠ 0 := by
      intro hb0; subst hb0; apply hM1
      rw [← map_one (proj p n)]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact ⟨1, b, hb, by simp [u, uSL]⟩
  · -- c ≠ 0: eigenvector of M is (1 - d, c) = (a - 1, c); P = [a - 1, -1/c; c, 0] has det = 1!
    let P : SL2 p n := mkSL (a - 1) (-(c⁻¹)) c 0 (by field_simp; ring)
    have hPinv : P⁻¹ = mkSL 0 (c⁻¹) (-c) (a - 1) (by field_simp; ring) := by
      apply inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      ring
    have hconj : P⁻¹ * mkSL a b c d hdet * P = uSL (-(c⁻¹)) := by
      rw [hPinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp; linear_combination htr
      · field_simp
      · field_simp; linear_combination c * hdet - c * htr
      · field_simp; ring
    refine ⟨proj p n P, -(c⁻¹), neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
    have h1 := congrArg (proj p n) hconj
    simp only [map_mul, map_inv] at h1
    change proj p n (mkSL a b c d hdet) = proj p n P * proj p n (uSL (-(c⁻¹))) * (proj p n P)⁻¹
    rw [← h1]; group

/-- Exact count of `{g : G | g ≠ 1 ∧ disc g = 0}` for odd `p`: `q^2 - 1`. -/
private lemma card_unip_odd (hp2 : p ≠ 2) :
    (Finset.univ.filter (fun g : G p n => g ≠ 1 ∧ disc g = 0)).card =
      Fintype.card (F p n) * Fintype.card (F p n) - 1 := by
  classical
  have h2ne : (2 : F p n) ≠ 0 := by
    intro h2
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  let USL : Finset (SL2 p n) :=
    Finset.univ.filter (fun A : SL2 p n => A ≠ 1 ∧ A.1 0 0 + A.1 1 1 = 2)
  let UG : Finset (G p n) :=
    Finset.univ.filter (fun g : G p n => g ≠ 1 ∧ disc g = 0)
  have hbij : USL.card = UG.card := by
    refine Finset.card_bij (fun A _ => proj p n A) ?_ ?_ ?_
    · intro A hA
      have h' := (Finset.mem_filter.mp hA).2
      simp only [UG, Finset.mem_filter, Finset.mem_univ, true_and, disc_proj, h'.2]
      refine ⟨?_, by norm_num⟩
      intro h1
      rw [← map_one (proj p n), proj_eq_iff] at h1
      rcases h1 with rfl | rfl
      · exact h'.1 rfl
      · have htr := h'.2
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at htr
        have : (4 : F p n) = 0 := by linear_combination -htr
        have h4 : (2 : F p n) * 2 = 0 := by linear_combination this
        exact h2ne (mul_self_eq_zero.mp h4)
    · intro A hA B hB hproj
      rw [proj_eq_iff] at hproj
      rcases hproj with rfl | rfl
      · rfl
      · exfalso
        have hA2 := (Finset.mem_filter.mp hA).2.2
        have hB2 := (Finset.mem_filter.mp hB).2.2
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hA2
        have : (4 : F p n) = 0 := by linear_combination -hA2 - hB2
        exact h2ne (mul_self_eq_zero.mp (by linear_combination this))
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      obtain ⟨A, rfl⟩ := proj_surjective g
      rw [disc_proj] at hg'
      have hfac : (A.1 0 0 + A.1 1 1 - 2) * (A.1 0 0 + A.1 1 1 + 2) = 0 := by
        linear_combination hg'.2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, sub_eq_zero.mp h1⟩, rfl⟩
        intro hA1; exact hg'.1 (by rw [hA1, map_one])
      · refine ⟨-A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          (proj_eq_iff (-A) A).mpr (Or.inr rfl)⟩
        · intro hA1
          apply hg'.1
          rw [← map_one (proj p n), proj_eq_iff]
          right; exact neg_eq_iff_eq_neg.mp hA1
        · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
          linear_combination -h2
  -- Bijection USL ≃ { (x, z) ∈ F × F | (x, z) ≠ (0, 0) }
  -- Wait: if z ≠ 0, x ∈ F gives y = -x^2 / z (q*(q-1) choices); if z = 0, x = 0, y ≠ 0 (q-1 choices)
  let eU : {A : SL2 p n // A ∈ USL} ≃ {p : F p n × F p n // p ≠ (0, 0)} :=
    { toFun := fun ⟨A, hA⟩ =>
        let c := A.1 1 0
        if hc : c = 0 then
          ⟨(A.1 0 1, 0), fun h => by
            have hb : A.1 0 1 = 0 := congrArg Prod.fst h
            have htr := (Finset.mem_filter.mp hA).2.2
            have hdet := A.2
            dsimp only [c] at hc
            simp only [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
            have ha1 : (A.1 0 0 - 1) ^ 2 = 0 := by linear_combination -hdet + A.1 0 0 * htr
            have ha : A.1 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha1)
            have hd : A.1 1 1 = 1 := by linear_combination htr - ha
            apply (Finset.mem_filter.mp hA).2.1
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]⟩
        else
          ⟨(A.1 0 0 - 1, c), fun h => hc (congrArg Prod.snd h)⟩
      invFun := fun ⟨⟨x, z⟩, hxz⟩ =>
        if hz : z = 0 then
          have hx : x ≠ 0 := fun hx0 => hxz (Prod.ext hx0 hz)
          ⟨uSL x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => hx (by
            have := congrArg (fun M : SL2 p n => M.1 0 1) h1; simpa [uSL] using this),
            by simp [uSL]; ring⟩⟩
        else
          ⟨mkSL (1 + x) (-(x ^ 2) / z) z (1 - x) (by field_simp; ring),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => hz (by
              have := congrArg (fun M : SL2 p n => M.1 1 0) h1; simpa using this),
              by simp; ring⟩⟩
      left_inv := fun ⟨A, hA⟩ => by
        obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
        have htr := (Finset.mem_filter.mp hA).2.2
        simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one] at htr
        by_cases hc : c = 0
        · subst hc
          have ha1 : (a - 1) ^ 2 = 0 := by linear_combination -hdet + a * htr
          have ha : a = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha1)
          have hd : d = 1 := by linear_combination htr - ha
          subst ha hd
          ext i j; fin_cases i <;> fin_cases j <;> simp [uSL]
        · simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, hc, ↓reduceDIte]
          have hd : d = 1 - (a - 1) := by linear_combination htr
          have hb : b = -((a - 1) ^ 2) / c := by
            field_simp; linear_combination -hdet + a * htr
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd, hb]
      right_inv := fun ⟨⟨x, z⟩, hxz⟩ => by
        by_cases hz : z = 0
        · subst hz; simp [uSL]
        · simp [hz] }
  have hcard_compl : Fintype.card {p : F p n × F p n // p ≠ (0, 0)} =
      Fintype.card (F p n) * Fintype.card (F p n) - 1 := by
    have h1 := Fintype.card_subtype_compl (fun p : F p n × F p n => p = (0, 0))
    have h2 : Fintype.card {p : F p n × F p n // p = (0, 0)} = 1 := Fintype.card_unique
    rw [h2, Fintype.card_prod] at h1
    exact h1
  rw [← hbij, ← Fintype.card_coe, Fintype.card_congr eU, hcard_compl]

/-- Every split semisimple element (`disc g ≠ 0` and `IsSquare (disc g)`) is conjugate to
some `t a` with `t a ≠ 1`. -/
private lemma split_conj_t (hp2 : p ≠ 2) {g : G p n} (hd0 : disc g ≠ 0) (hsq : IsSquare (disc g)) :
    ∃ (h : G p n) (a : (F p n)ˣ), t a ≠ 1 ∧ g = h * t a * h⁻¹ := by
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
  rw [disc_proj] at hd0 hsq
  simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at hd0 hsq
  obtain ⟨δ, hδ⟩ := hsq
  have hδ0 : δ ≠ 0 := by intro h; rw [h, mul_zero] at hδ; exact hd0 hδ
  have h2ne : (2 : F p n) ≠ 0 := by
    intro h2
    have hchar : CharP (F p n) p := inferInstance
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (F p n) p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (by omega)
  let lam : F p n := (a + d + δ) / 2
  let mu : F p n := (a + d - δ) / 2
  have hsum : lam + mu = a + d := by simp only [lam, mu]; field_simp; ring
  have hmul : lam * mu = 1 := by
    simp only [lam, mu]; field_simp; linear_combination hδ
  have hlam0 : lam ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  have hmu_eq : mu = lam⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hne_lm : lam ≠ mu := by
    intro h
    apply hδ0
    simp only [lam, mu] at h
    have : a + d + δ = a + d - δ := by
      have := congrArg (· * 2) h; field_simp at this; exact this
    have : 2 * δ = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2ne
  let au : (F p n)ˣ := Units.mk0 lam hlam0
  have hta_ne : t au ≠ 1 := by
    rw [ne_eq, t_eq_one_iff]
    rintro (h1 | h1)
    · have hl1 : lam = 1 := congrArg Units.val h1
      apply hne_lm; rw [hmu_eq, hl1, inv_one]
    · have hl1 : lam = -1 := congrArg Units.val h1
      apply hne_lm; rw [hmu_eq, hl1, inv_neg, inv_one]
  -- Find P ∈ SL2 with P⁻¹ * A * P = tSL au
  suffices hP : ∃ P : SL2 p n, P⁻¹ * mkSL a b c d hdet * P = tSL au by
    obtain ⟨P, hP⟩ := hP
    refine ⟨proj p n P, au, hta_ne, ?_⟩
    have h1 := congrArg (proj p n) hP
    simp only [map_mul, map_inv] at h1
    change proj p n (mkSL a b c d hdet) = proj p n P * proj p n (tSL au) * (proj p n P)⁻¹
    rw [← h1]; group
  by_cases hc : c ≠ 0
  · -- Eigenvectors (lam - d, c) and (mu - d, c); det = c*(lam - mu) ≠ 0
    let s : F p n := c * (lam - mu)
    have hs0 : s ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hne_lm)
    let P : SL2 p n := mkSL (lam - d) ((mu - d) / s) c (c / s) (by
      simp only [s]; field_simp; ring)
    refine ⟨P, ?_⟩
    have hbc : b * c = a * d - 1 := by linear_combination -hdet
    have hquad_lam : (a - lam) * (d - lam) = b * c := by
      rw [hbc]; linear_combination lam * hsum - hmul
    have hquad_mu : (a - mu) * (d - mu) = b * c := by
      rw [hbc]; linear_combination mu * hsum - hmul
    have hMP : mkSL a b c d hdet * P = P * tSL au := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, tSL, au, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ← hmu_eq]
      · linear_combination -hquad_lam
      · field_simp; linear_combination -hquad_mu
      · ring
      · field_simp; ring
    rw [mul_assoc, hMP, ← mul_assoc, inv_mul_cancel, one_mul]
  · push Not at hc; subst hc
    -- Upper triangular: a*d = 1, so {a, d} = {lam, mu}
    have hfac : (a - lam) * (a - mu) = 0 := by linear_combination -a * hsum + hmul - hdet
    rcases mul_eq_zero.mp hfac with hal | ham
    · have ha : a = lam := sub_eq_zero.mp hal
      have hd : d = mu := by linear_combination -hsum - ha
      let P : SL2 p n := mkSL 1 (b / (mu - lam)) 0 1 (by ring)
      have hne' : mu - lam ≠ 0 := sub_ne_zero.mpr hne_lm.symm
      have hMP : mkSL a b 0 d hdet * P = P * tSL au := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, tSL, au, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, ← hmu_eq]
        field_simp; ring
      exact ⟨P, by rw [mul_assoc, hMP, ← mul_assoc, inv_mul_cancel, one_mul]⟩
    · have ha : a = mu := sub_eq_zero.mp ham
      have hd : d = lam := by linear_combination -hsum - ha
      let P : SL2 p n := mkSL (b / (lam - mu)) (-1) 1 0 (by ring)
      have hne' : lam - mu ≠ 0 := sub_ne_zero.mpr hne_lm
      have hMP : mkSL a b 0 d hdet * P = P * tSL au := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, tSL, au, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, ← hmu_eq]
        field_simp; ring
      exact ⟨P, by rw [mul_assoc, hMP, ← mul_assoc, inv_mul_cancel, one_mul]⟩

/-- Every non-split element (`¬ IsSquare (disc g)`) is conjugate to some `k ∈ KSub \ {1}` when `q % 4 = 3`. -/
private lemma nonsplit_conj_KSub (hq3 : Fintype.card (F p n) % 4 = 3)
    {g : G p n} (hns : ¬ IsSquare (disc g)) :
    ∃ (h : G p n) (k : KSub p n), k ≠ 1 ∧ g = h * k.1 * h⁻¹ := by
  have hnsq_neg1 : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have h2ne : (2 : F p n) ≠ 0 := fun h2 => hnsq_neg1 ⟨1, by linear_combination -h2⟩
  obtain ⟨A, rfl⟩ := proj_surjective g
  obtain ⟨a, b, c, d, hdet, rfl⟩ := sl2_eq_mkSL A
  rw [disc_proj] at hns
  simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at hns
  have hc : c ≠ 0 := by
    intro hc0; subst hc0
    apply hns
    exact ⟨a - d, by linear_combination 4 * hdet⟩
  -- Product of two non-squares in Fˣ is a square: -(disc) = 4 - (a+d)^2 is a nonzero square!
  have hd_ne0 : (a + d) ^ 2 - 4 ≠ 0 := fun h => hns (h ▸ ⟨0, by simp⟩)
  have hneg_sq : IsSquare (-((a + d) ^ 2 - 4)) := by
    -- In cyclic Fˣ, non-squares are odd powers of a generator, so product of two is even power (square)
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (F p n)ˣ)
    have h1 := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 (-1) (by simp)))
    have h2 := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 ((a + d) ^ 2 - 4) hd_ne0))
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    have hk₁_odd : k₁ % 2 ≠ 0 := by
      intro hev
      apply hnsq_neg1
      refine ⟨(ζ ^ (k₁ / 2) : (F p n)ˣ).1, ?_⟩
      have h2k : 2 * (k₁ / 2) = k₁ := by omega
      have : (ζ ^ (k₁ / 2)) * (ζ ^ (k₁ / 2)) = Units.mk0 (-1) (by simp) := by
        rw [← zpow_add, show k₁ / 2 + k₁ / 2 = k₁ by omega, hk₁]
      exact (congrArg Units.val this).symm
    have hk₂_odd : k₂ % 2 ≠ 0 := by
      intro hev
      apply hns
      refine ⟨(ζ ^ (k₂ / 2) : (F p n)ˣ).1, ?_⟩
      have : (ζ ^ (k₂ / 2)) * (ζ ^ (k₂ / 2)) = Units.mk0 ((a + d) ^ 2 - 4) hd_ne0 := by
        rw [← zpow_add, show k₂ / 2 + k₂ / 2 = k₂ by omega, hk₂]
      exact (congrArg Units.val this).symm
    refine ⟨(ζ ^ ((k₁ + k₂) / 2) : (F p n)ˣ).1, ?_⟩
    have hsum_ev : (k₁ + k₂) / 2 + (k₁ + k₂) / 2 = k₁ + k₂ := by omega
    have hprod : (ζ ^ ((k₁ + k₂) / 2)) * (ζ ^ ((k₁ + k₂) / 2)) =
        Units.mk0 (-1) (by simp) * Units.mk0 ((a + d) ^ 2 - 4) hd_ne0 := by
      rw [← zpow_add, hsum_ev, zpow_add, hk₁, hk₂]
    have hval := congrArg Units.val hprod
    simpa using hval.symm
  obtain ⟨s, hs⟩ := hneg_sq
  have hs0 : s ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact hd_ne0 (neg_eq_zero.mp hs)
  let x : F p n := (a + d) / 2
  let y : F p n := s / 2
  have hy0 : y ≠ 0 := div_ne_zero hs0 h2ne
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    simp only [x, y]; field_simp; linear_combination -hs
  let K₀ : SL2 p n := mkSL x (-y) y x (by linear_combination hxy)
  have hK₀_mem : K₀ ∈ KSL p n := by simp [KSL, K₀]
  have hK₀_ne1 : proj p n K₀ ≠ 1 := by
    rw [ne_eq, ← map_one (proj p n), proj_eq_iff]
    rintro (h | h)
    · have h10 := congrArg (fun M : SL2 p n => M.1 1 0) h
      simp [K₀] at h10; exact hy0 h10
    · have h10 := congrArg (fun M : SL2 p n => M.1 1 0) h
      simp [K₀] at h10; exact hy0 h10
  -- Scale P = [y, a - x; 0, c] (det = y*c ≠ 0) by R = [u, -v; v, u] with u^2 + v^2 = (y*c)⁻¹
  obtain ⟨u₀, v₀, huv⟩ := exists_sum_sq_eq ((y * c)⁻¹)
  let Pmat : Matrix (Fin 2) (Fin 2) (F p n) := !![y, a - x; 0, c]
  let Rmat : Matrix (Fin 2) (Fin 2) (F p n) := !![u₀, -v₀; v₀, u₀]
  have hQdet : (Pmat * Rmat).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Pmat, Rmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : y * c - (a - x) * 0 = y * c := by ring
    have h2 : u₀ * u₀ - -v₀ * v₀ = (y * c)⁻¹ := by linear_combination huv
    rw [h1, h2, mul_inv_cancel₀ (mul_ne_zero hy0 hc)]
  let Q : SL2 p n := ⟨Pmat * Rmat, hQdet⟩
  have hAP : (mkSL a b c d hdet).1 * Pmat = Pmat * K₀.1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pmat, K₀, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · have h2x : a + d = 2 * x := by simp only [x]; field_simp
      linear_combination a * h2x - hdet + hxy
    · have h2x : a + d = 2 * x := by simp only [x]; field_simp
      linear_combination c * h2x
  have hRK : Rmat * K₀.1 = K₀.1 * Rmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rmat, K₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hAQ : mkSL a b c d hdet * Q = Q * K₀ := by
    ext i j
    change ((mkSL a b c d hdet).1 * (Pmat * Rmat)) i j = ((Pmat * Rmat) * K₀.1) i j
    rw [← Matrix.mul_assoc, hAP, Matrix.mul_assoc, ← hRK, Matrix.mul_assoc]
  refine ⟨proj p n Q, ⟨proj p n K₀, ⟨K₀, hK₀_mem, rfl⟩⟩, fun h => hK₀_ne1 (congrArg Subtype.val h), ?_⟩
  have h1 := congrArg (proj p n) hAQ
  simp only [map_mul] at h1
  calc proj p n (mkSL a b c d hdet)
      = proj p n (mkSL a b c d hdet) * proj p n Q * (proj p n Q)⁻¹ := by group
    _ = proj p n Q * proj p n K₀ * (proj p n Q)⁻¹ := by rw [h1]

/-- Helper: fiber size of conjugation `G × (KSub \ {1}) → NonSplit` is `2 * |KSub|`. -/
private lemma card_fiber_nonsplit (hq3 : Fintype.card (F p n) % 4 = 3)
    (g : G p n) (hg : ¬ IsSquare (disc g)) :
    ((Finset.univ ×ˢ (Finset.univ.filter (fun k : KSub p n => k ≠ 1))).filter
      (fun x : G p n × KSub p n => x.1 * x.2.1 * x.1⁻¹ = g)).card =
      2 * Fintype.card (KSub p n) := by
  classical
  have hnsq_neg1 : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have h2ne : (2 : F p n) ≠ 0 := fun h2 => hnsq_neg1 ⟨1, by linear_combination -h2⟩
  -- Pick M₀ = [u₀, s₀; s₀, -u₀] ∈ SL2 with u₀^2 + s₀^2 = -1
  obtain ⟨u₀, s₀, hus₀⟩ := exists_sum_sq_eq (-1 : F p n)
  let M₀ : SL2 p n := mkSL u₀ s₀ s₀ (-u₀) (by linear_combination -hus₀)
  let m₀ : G p n := proj p n M₀
  have hm₀_not_K : m₀ ∉ KSub p n := by
    rw [proj_mem_KSub_iff]
    intro hM
    have h00 : u₀ = -u₀ := hM.1
    have h01 : s₀ = -s₀ := hM.2
    have hu : u₀ = 0 := (mul_eq_zero.mp (by linear_combination h00 : (2 : F p n) * u₀ = 0)).resolve_left h2ne
    have hs : s₀ = 0 := (mul_eq_zero.mp (by linear_combination h01 : (2 : F p n) * s₀ = 0)).resolve_left h2ne
    simp [hu, hs] at hus₀
  have hm₀_conj_K : ∀ k : KSub p n, m₀ * k.1 * m₀⁻¹ = k.1⁻¹ := by
    rintro ⟨g', ⟨A, hA, rfl⟩⟩
    obtain ⟨x, b, y, d, hdet, rfl⟩ := sl2_eq_mkSL A
    change x = d ∧ b = -y at hA
    rcases hA with ⟨rfl, rfl⟩
    have hM₀inv : M₀⁻¹ = -M₀ := by
      apply inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₀, Matrix.SpecialLinearGroup.coe_mul]
      · linear_combination -hus₀
      · ring
      · ring
      · linear_combination -hus₀
    have hAinv : (mkSL x (-y) y x hdet)⁻¹ = mkSL x y (-y) x (by linear_combination hdet) := by
      apply inv_eq_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    change proj p n M₀ * proj p n (mkSL x (-y) y x hdet) * (proj p n M₀)⁻¹ =
      (proj p n (mkSL x (-y) y x hdet))⁻¹
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, hM₀inv, hAinv]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₀, Matrix.SpecialLinearGroup.coe_mul]
    · linear_combination -x * hus₀
    · linear_combination -y * hus₀
    · linear_combination y * hus₀
    · linear_combination -x * hus₀
  let Kstar : Finset (KSub p n) := Finset.univ.filter (fun k : KSub p n => k ≠ 1)
  let Φ : G p n × KSub p n → G p n := fun p => p.1 * p.2.1 * p.1⁻¹
  obtain ⟨h₀, k₀, hk₀_ne1, rfl⟩ := nonsplit_conj_KSub hq3 hg
  -- Shift h by h₀⁻¹ to reduce to g = k₀.1
  have hshift : ((Finset.univ ×ˢ Kstar).filter (fun x => Φ x = h₀ * k₀.1 * h₀⁻¹)).card =
      ((Finset.univ ×ˢ Kstar).filter (fun x => Φ x = k₀.1)).card := by
    refine Finset.card_bij (fun x _ => (h₀⁻¹ * x.1, x.2)) ?_ ?_ ?_
    · rintro ⟨h, k⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Φ] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [mul_inv_rev, inv_inv]
      calc h₀⁻¹ * h * k.1 * (h⁻¹ * h₀) = h₀⁻¹ * (h * k.1 * h⁻¹) * h₀ := by group
        _ = h₀⁻¹ * (h₀ * k₀.1 * h₀⁻¹) * h₀ := by rw [hx.2]
        _ = k₀.1 := by group
    · rintro ⟨h₁, k₁⟩ _ ⟨h₂, k₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) h2
    · rintro ⟨h, k⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Φ] at hx
      refine ⟨(h₀ * h, k), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Φ]
      refine ⟨hx.1, ?_⟩
      rw [mul_inv_rev]
      calc h₀ * h * k.1 * (h⁻¹ * h₀⁻¹) = h₀ * (h * k.1 * h⁻¹) * h₀⁻¹ := by group
        _ = h₀ * k₀.1 * h₀⁻¹ := by rw [hx.2]
  change ((Finset.univ ×ˢ Kstar).filter (fun x => Φ x = h₀ * k₀.1 * h₀⁻¹)).card = _
  rw [hshift]
  have hdisj_coset : ∀ a b : KSub p n, a.1 ≠ m₀ * b.1 := by
    intro a b hab
    apply hm₀_not_K
    have : m₀ = a.1 * b.1⁻¹ := eq_mul_inv_of_mul_eq hab.symm
    rw [this]; exact (KSub p n).mul_mem a.2 ((KSub p n).inv_mem b.2)
  have hchar_fiber : ∀ h : G p n, ∀ k : KSub p n,
    (k ≠ 1 ∧ h * k.1 * h⁻¹ = k₀.1) ↔
    (h ∈ KSub p n ∧ k = k₀) ∨ (m₀⁻¹ * h ∈ KSub p n ∧ k = k₀⁻¹) := by
    intro h k
    constructor
    · rintro ⟨hk1, hconj⟩
      obtain ⟨A, hA, hk_eq⟩ := k.2
      obtain ⟨A₀, hA₀, hk₀_eq⟩ := k₀.2
      obtain ⟨H, rfl⟩ := proj_surjective h
      obtain ⟨x, b, y, d, hd, rfl⟩ := sl2_eq_mkSL A
      obtain ⟨x₀, b₀, y₀, d₀, hd₀, rfl⟩ := sl2_eq_mkSL A₀
      obtain ⟨r₁, r₂, r₃, r₄, hHdet, rfl⟩ := sl2_eq_mkSL H
      change x = d ∧ b = -y at hA; rcases hA with ⟨rfl, rfl⟩
      change x₀ = d₀ ∧ b₀ = -y₀ at hA₀; rcases hA₀ with ⟨rfl, rfl⟩
      have hy0 : y ≠ 0 := by
        intro hy; subst hy
        have hx2 : (x - 1) * (x + 1) = 0 := by linear_combination hd
        apply hk1; ext; rw [← hk_eq]; change proj p n (mkSL x (-0) 0 x hd) = proj p n 1
        rw [proj_eq_iff]
        rcases mul_eq_zero.mp hx2 with h1 | h2
        · left; ext i j; have := sub_eq_zero.mp h1; fin_cases i <;> fin_cases j <;> simp [this]
        · right; ext i j; have := eq_neg_of_add_eq_zero_left h2; fin_cases i <;> fin_cases j <;> simp [this]
      have hy₀0 : y₀ ≠ 0 := by
        intro hy; subst hy
        have hx2 : (x₀ - 1) * (x₀ + 1) = 0 := by linear_combination hd₀
        apply hk₀_ne1; ext; rw [← hk₀_eq]; change proj p n (mkSL x₀ (-0) 0 x₀ hd₀) = proj p n 1
        rw [proj_eq_iff]
        rcases mul_eq_zero.mp hx2 with h1 | h2
        · left; ext i j; have := sub_eq_zero.mp h1; fin_cases i <;> fin_cases j <;> simp [this]
        · right; ext i j; have := eq_neg_of_add_eq_zero_left h2; fin_cases i <;> fin_cases j <;> simp [this]
      rw [← hk_eq, ← hk₀_eq, ← map_inv, ← map_mul, ← map_mul, proj_eq_iff] at hconj
      -- Replace A by -A in the second case; in both cases H * A' = A₀ * H with A' = ±A ∈ KSL
      have hstep : ∀ (x' y' : F p n) (hd' : x' * x' - -y' * y' = 1),
          y' ≠ 0 → proj p n (mkSL x' (-y') y' x' hd') = k.1 →
          mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x' (-y') y' x' hd' =
            mkSL x₀ (-y₀) y₀ x₀ hd₀ * mkSL r₁ r₂ r₃ r₄ hHdet →
          (proj p n (mkSL r₁ r₂ r₃ r₄ hHdet) ∈ KSub p n ∧ k = k₀) ∨
          (m₀⁻¹ * proj p n (mkSL r₁ r₂ r₃ r₄ hHdet) ∈ KSub p n ∧ k = k₀⁻¹) := by
        intro x' y' hd' hy' hk' hmul
        -- From trace equality: x' = x₀, so y'^2 = y₀^2, hence y' = y₀ or y' = -y₀
        have htr_eq : x' + x' = x₀ + x₀ := by
          have h1 := Matrix.trace_mul_comm (mkSL r₁ r₂ r₃ r₄ hHdet).1
            ((mkSL x' (-y') y' x' hd').1 * (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹.1)
          have hconj' : mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x' (-y') y' x' hd' *
              (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹ = mkSL x₀ (-y₀) y₀ x₀ hd₀ := by
            rw [hmul]; group
          have htr' : (mkSL x₀ (-y₀) y₀ x₀ hd₀).1.trace = (mkSL x' (-y') y' x' hd').1.trace := by
            rw [← hconj']
            change ((mkSL r₁ r₂ r₃ r₄ hHdet).1 * (mkSL x' (-y') y' x' hd').1 *
              (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹.1).trace = _
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
            have hinv1 : (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹.1 * (mkSL r₁ r₂ r₃ r₄ hHdet).1 = 1 := by
              change ((mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹ * mkSL r₁ r₂ r₃ r₄ hHdet).1 = 1; simp
            rw [hinv1, Matrix.one_mul]
          simpa [Matrix.trace, Fin.sum_univ_two] using htr'.symm
        have hx_eq : x' = x₀ :=
          (mul_eq_zero.mp (by linear_combination htr_eq : (2 : F p n) * (x' - x₀) = 0)).resolve_left h2ne |>
            sub_eq_zero.mp
        subst hx_eq
        have hy_sq : (y' - y₀) * (y' + y₀) = 0 := by linear_combination hd' - hd₀
        have h00 := congrArg (fun M : SL2 p n => M.1 0 0) hmul
        have h01 := congrArg (fun M : SL2 p n => M.1 0 1) hmul
        have h10 := congrArg (fun M : SL2 p n => M.1 1 0) hmul
        have h11 := congrArg (fun M : SL2 p n => M.1 1 1) hmul
        simp only [Matrix.SpecialLinearGroup.coe_mul, mkSL_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one] at h00 h01 h10 h11
        rcases mul_eq_zero.mp hy_sq with hy1 | hy2
        · have hy_eq : y' = y₀ := sub_eq_zero.mp hy1
          subst hy_eq
          left
          have hr23 : r₂ = -r₃ := by
            have : y' * (r₂ + r₃) = 0 := by linear_combination h00
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hy')
          have hr14 : r₁ = r₄ := by
            have : y' * (r₁ - r₄) = 0 := by linear_combination -h01
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hy')
          refine ⟨?_, ?_⟩
          · rw [proj_mem_KSub_iff]; exact ⟨by simp [hr14], by simp [hr23]⟩
          · ext; rw [← hk', ← hk₀_eq]
        · have hy_eq : y' = -y₀ := eq_neg_of_add_eq_zero_left hy2
          subst hy_eq
          right
          have hr23 : r₂ = r₃ := by
            have : y₀ * (r₃ - r₂) = 0 := by linear_combination h00
            exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hy₀0)).symm
          have hr14 : r₄ = -r₁ := by
            have : y₀ * (r₁ + r₄) = 0 := by linear_combination h01
            exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp this).resolve_left hy₀0)
          refine ⟨?_, ?_⟩
          · have hM₀inv : M₀⁻¹ = -M₀ := by
              apply inv_eq_of_mul_eq_one_right
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [M₀, Matrix.SpecialLinearGroup.coe_mul]
              · linear_combination -hus₀
              · ring
              · ring
              · linear_combination -hus₀
            change (proj p n M₀)⁻¹ * proj p n (mkSL r₁ r₂ r₃ r₄ hHdet) ∈ KSub p n
            rw [← map_inv, ← map_mul, hM₀inv, proj_mem_KSub_iff]
            refine ⟨?_, ?_⟩
            · simp only [M₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
                Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, mkSL_val, Matrix.of_apply,
                Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hr23, hr14]
              ring
            · simp only [M₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
                Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, mkSL_val, Matrix.of_apply,
                Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hr23, hr14]
              ring
          · ext
            have hA₀inv : (mkSL x' (-y₀) y₀ x' hd₀)⁻¹ = mkSL x' y₀ (-y₀) x' (by linear_combination hd₀) := by
              apply inv_eq_of_mul_eq_one_right
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
              · linear_combination hd₀
              · ring
              · ring
              · linear_combination hd₀
            change k.1 = k₀.1⁻¹
            rw [← hk', ← hk₀_eq, ← map_inv, hA₀inv]
            congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      rcases hconj with h1 | h2
      · refine hstep x y hd hy0 hk_eq ?_
        calc mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x (-y) y x hd
            = mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x (-y) y x hd * (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹ *
                mkSL r₁ r₂ r₃ r₄ hHdet := by group
          _ = mkSL x₀ (-y₀) y₀ x₀ hd₀ * mkSL r₁ r₂ r₃ r₄ hHdet := by rw [h1]
      · refine hstep (-x) (-y) (by linear_combination hd) (neg_ne_zero.mpr hy0) ?_ ?_
        · rw [← hk_eq, proj_eq_iff]; right
          ext i j; fin_cases i <;> fin_cases j <;> simp
        · have hneg : mkSL (-x) (-(-y)) (-y) (-x) (by linear_combination hd) =
              -(mkSL x (-y) y x hd) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hneg, mul_neg]
          calc -(mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x (-y) y x hd)
              = -(mkSL r₁ r₂ r₃ r₄ hHdet * mkSL x (-y) y x hd * (mkSL r₁ r₂ r₃ r₄ hHdet)⁻¹) *
                  mkSL r₁ r₂ r₃ r₄ hHdet := by simp [mul_assoc]
            _ = mkSL x₀ (-y₀) y₀ x₀ hd₀ * mkSL r₁ r₂ r₃ r₄ hHdet := by rw [h2, neg_neg]
    · rintro (⟨hK, hk_eq⟩ | ⟨hK, hk_eq⟩)
      · rw [hk_eq]
        refine ⟨hk₀_ne1, ?_⟩
        have hcomm : (⟨h, hK⟩ : KSub p n) * k₀ = k₀ * ⟨h, hK⟩ := by
          rcases hK with ⟨A, hA, rfl⟩
          rcases k₀.2 with ⟨B, hB, hk₀_eq⟩
          ext; change proj p n A * k₀.1 = k₀.1 * proj p n A
          rw [← hk₀_eq, ← map_mul, ← map_mul]
          congr 1; exact congrArg Subtype.val (KSL_comm ⟨A, hA⟩ ⟨B, hB⟩)
        have hcomm' : h * k₀.1 = k₀.1 * h := congrArg Subtype.val hcomm
        rw [hcomm']; group
      · rw [hk_eq]
        refine ⟨fun h1 => hk₀_ne1 (inv_eq_one.mp h1), ?_⟩
        let a : KSub p n := ⟨m₀⁻¹ * h, hK⟩
        have hh : h = m₀ * a.1 := by simp [a]
        have hcomm : a * k₀⁻¹ = k₀⁻¹ * a := by
          rcases a.2 with ⟨A, hA, ha_eq⟩
          rcases k₀⁻¹.2 with ⟨B, hB, hb_eq⟩
          ext; change a.1 * (k₀⁻¹ : KSub p n).1 = (k₀⁻¹ : KSub p n).1 * a.1
          rw [← ha_eq, ← hb_eq, ← map_mul, ← map_mul]
          congr 1; exact congrArg Subtype.val (KSL_comm ⟨A, hA⟩ ⟨B, hB⟩)
        have hcomm' : a.1 * k₀.1⁻¹ = k₀.1⁻¹ * a.1 := congrArg Subtype.val hcomm
        rw [hh, mul_inv_rev]
        calc m₀ * a.1 * k₀.1⁻¹ * (a.1⁻¹ * m₀⁻¹)
            = m₀ * (a.1 * k₀.1⁻¹ * a.1⁻¹) * m₀⁻¹ := by group
          _ = m₀ * k₀.1⁻¹ * m₀⁻¹ := by rw [hcomm']; group
          _ = (k₀.1⁻¹)⁻¹ := hm₀_conj_K k₀⁻¹
          _ = k₀.1 := inv_inv _
  -- Now count the fiber via bijection with Bool × KSub p n
  have hbij_fib : ((Finset.univ ×ˢ Kstar).filter (fun x => Φ x = k₀.1)).card =
      Fintype.card (Bool × KSub p n) := by
    refine (Finset.card_bij (fun (p : Bool × KSub p n) _ =>
        if p.1 then (m₀ * p.2.1, k₀⁻¹) else (p.2.1, k₀)) ?_ ?_ ?_).symm
    · rintro ⟨b, a⟩ _
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Kstar, Φ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hchar_fiber a.1 k₀).mpr (Or.inl ⟨a.2, rfl⟩)
      · simp only [↓reduceIte]
        exact (hchar_fiber (m₀ * a.1) k₀⁻¹).mpr (Or.inr ⟨by simp [a.2], rfl⟩)
    · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        exact Prod.ext rfl (Subtype.ext heq.1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        exact absurd heq.1 (hdisj_coset a₁ a₂)
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        exact absurd heq.1.symm (hdisj_coset a₂ a₁)
      · simp only [↓reduceIte, Prod.mk.injEq] at heq
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq.1))
    · rintro ⟨h, k⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Kstar, Φ] at hx
      rcases (hchar_fiber h k).mp hx with ⟨hK, rfl⟩ | ⟨hK, rfl⟩
      · exact ⟨(false, ⟨h, hK⟩), Finset.mem_univ _, by simp⟩
      · exact ⟨(true, ⟨m₀⁻¹ * h, hK⟩), Finset.mem_univ _, by simp⟩
  rw [hbij_fib, Fintype.card_prod, Fintype.card_bool]

/-- Constant-fiber summation over `NonSplit = {g : G | ¬ IsSquare (disc g)}` for `q % 4 = 3`:
for any class function `f : G → ℂ`,
`∑ g ∈ NonSplit, f g = (q * (q - 1) / 2 : ℂ) * ∑ k ∈ KSub \ {1}, f k`. -/
private lemma sum_nonsplit_eq (hn : 0 < n) (hq3 : Fintype.card (F p n) % 4 = 3)
    (f : G p n → ℂ) (hf_conj : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∑ g ∈ Finset.univ.filter (fun g : G p n => ¬ IsSquare (disc g)), f g =
      (((Fintype.card (F p n) * (Fintype.card (F p n) - 1) / 2 : ℕ) : ℂ)) *
        ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1), f k.1 := by
  classical
  have hnsq_neg1 : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have h2ne : (2 : F p n) ≠ 0 := fun h2 => hnsq_neg1 ⟨1, by linear_combination -h2⟩
  have hp2 : p ≠ 2 := by
    intro hp2
    have h : ((2 : ℕ) : F p n) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero (F p n) p
    exact h2ne (by simpa using h)
  have hK_nonsplit : ∀ k : KSub p n, k ≠ 1 → ¬ IsSquare (disc k.1) := by
    rintro ⟨g, ⟨A, hA, rfl⟩⟩ hk1
    obtain ⟨x, b, y, d, hdet, rfl⟩ := sl2_eq_mkSL A
    change x = d ∧ b = -y at hA
    rcases hA with ⟨rfl, rfl⟩
    have hy0 : y ≠ 0 := by
      intro hy; subst hy
      have hx2 : (x - 1) * (x + 1) = 0 := by linear_combination hdet
      apply hk1; ext
      change proj p n (mkSL x (-0) 0 x hdet) = proj p n 1
      rw [proj_eq_iff]
      rcases mul_eq_zero.mp hx2 with h1 | h2
      · left; ext i j; have := sub_eq_zero.mp h1; fin_cases i <;> fin_cases j <;> simp [this]
      · right; ext i j; have := eq_neg_of_add_eq_zero_left h2; fin_cases i <;> fin_cases j <;> simp [this]
    rw [disc_proj]
    have hd_eq : ((mkSL x (-y) y x hdet).1 0 0 + (mkSL x (-y) y x hdet).1 1 1) ^ 2 - 4 =
        -((2 * y) ^ 2) := by
      simp only [mkSL_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination 4 * hdet
    rw [hd_eq]
    rintro ⟨r, hr⟩
    apply hnsq_neg1
    refine ⟨r / (2 * y), ?_⟩
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2ne hy0
    field_simp; linear_combination hr
  let Kstar : Finset (KSub p n) := Finset.univ.filter (fun k : KSub p n => k ≠ 1)
  let NS : Finset (G p n) := Finset.univ.filter (fun g : G p n => ¬ IsSquare (disc g))
  let Φ : G p n × KSub p n → G p n := fun p => p.1 * p.2.1 * p.1⁻¹
  have hmaps : ∀ x ∈ (Finset.univ ×ˢ Kstar), Φ x ∈ NS := by
    rintro ⟨h, k⟩ hx
    have hk := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
    simp only [NS, Finset.mem_filter, Finset.mem_univ, true_and, Φ, disc_conj]
    exact hK_nonsplit k hk
  have hfiber : ∀ g ∈ NS,
      ((Finset.univ ×ˢ Kstar).filter (fun x => Φ x = g)).card = 2 * Fintype.card (KSub p n) :=
    fun g hg => card_fiber_nonsplit hq3 g (Finset.mem_filter.mp hg).2
  -- Sum f ∘ Φ over G × Kstar in two ways!
  have hsum1 : ∑ x ∈ (Finset.univ ×ˢ Kstar), f (Φ x) =
      (Fintype.card (G p n) : ℂ) * ∑ k ∈ Kstar, f k.1 := by
    rw [Finset.sum_product]
    simp_rw [Φ, hf_conj]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum2 : ∑ x ∈ (Finset.univ ×ˢ Kstar), f (Φ x) =
      ((2 * Fintype.card (KSub p n) : ℕ) : ℂ) * ∑ g ∈ NS, f g := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ ×ˢ Kstar) (t := NS)
      (g := Φ) (f := fun x => f (Φ x)) hmaps
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hconst : ∀ x ∈ (Finset.univ ×ˢ Kstar).filter (fun x => Φ x = g), f (Φ x) = f g :=
      fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber g hg, nsmul_eq_mul]
  have heq : ((2 * Fintype.card (KSub p n) : ℕ) : ℂ) * ∑ g ∈ NS, f g =
      (Fintype.card (G p n) : ℂ) * ∑ k ∈ Kstar, f k.1 := hsum2.symm.trans hsum1
  have h2K_ne : ((2 * Fintype.card (KSub p n) : ℕ) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero Fintype.card_ne_zero)
  have hcard_rel : Fintype.card (G p n) =
      (2 * Fintype.card (KSub p n)) * (Fintype.card (F p n) * (Fintype.card (F p n) - 1) / 2) := by
    have hG := card_PSL2_odd hn hp2
    have hK := card_KSub_mod4_eq3 hq3
    rw [Nat.card_eq_fintype_card] at hG
    set q := Fintype.card (F p n)
    have hq_odd : q % 2 = 1 := by omega
    have h2K : 2 * Fintype.card (KSub p n) = q + 1 := by omega
    rw [h2K, hG]
    have hdiv : 2 ∣ q * (q - 1) := by
      have : 2 ∣ (q - 1) := by omega
      exact dvd_mul_of_dvd_right this q
    obtain ⟨k, hk⟩ := hdiv
    rw [hk]
    calc (2 * k * (q + 1)) / 2
        = (2 * (k * (q + 1))) / 2 := by ring_nf
      _ = k * (q + 1) := Nat.mul_div_cancel_left _ (by omega)
      _ = (q + 1) * (2 * k / 2) := by rw [Nat.mul_div_cancel_left _ (by omega)]; ring
  apply mul_left_cancel₀ h2K_ne
  rw [heq, hcard_rel]
  push_cast
  ring

/-- Step 4 of cuspidal contradiction: on cyclic `KSub` of even order `m ≥ 2`,
the three character identities give `∑_{j ≠ 0, m/2} (a_j - 2)^2 = -6 < 0`. -/
private lemma cyclic_torus_contradiction {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hq3 : Fintype.card (F p n) % 4 = 3)
    (ρ : Representation ℂ (G p n) V)
    (m : ℕ) (hm_def : m = Fintype.card (KSub p n)) (hm_even : m % 2 = 0) (hm_ge2 : 2 ≤ m)
    (hdimV : Module.finrank ℂ V = 2 * m - 2)
    (hK_orth : ∑ k : KSub p n, ρ.character k.1 * ρ.character k.1⁻¹ = (m : ℂ) * (4 * (m : ℂ) - 6))
    (hK_sq : ∑ k : KSub p n, ρ.character (k.1 ^ 2) = 0) : False := by
  classical
  have : IsCyclic (KSub p n) := isCyclic_KSub_mod4_eq3 hq3
  obtain ⟨k₀, hk₀_gen⟩ := IsCyclic.exists_generator (α := KSub p n)
  have hord_k₀ : orderOf k₀ = m := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hk₀_gen
    rw [Nat.card_eq_fintype_card, ← hm_def] at h1
    exact h1
  have hinj_eK : Function.Injective (fun r : Fin m => k₀ ^ r.val) := fun r₁ r₂ h => Fin.ext (by
    have h' : k₀ ^ r₁.val = k₀ ^ r₂.val := h
    exact (pow_injOn_Iio_orderOf (x := k₀))
      (by rw [hord_k₀]; exact r₁.isLt) (by rw [hord_k₀]; exact r₂.isLt) h')
  let eK : Fin m ≃ KSub p n :=
    Equiv.ofBijective (fun r : Fin m => k₀ ^ r.val)
      ((Fintype.bijective_iff_injective_and_card (fun r : Fin m => k₀ ^ r.val)).mpr
        ⟨hinj_eK, by simp [hm_def]⟩)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ (j : Fin m) (r : ℕ) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((j.val * r : ℕ) : ℂ) / (m : ℂ))
  have hζ_add : ∀ j r₁ r₂, ζ j (r₁ + r₂) = ζ j r₁ * ζ j r₂ := by
    intro j r₁ r₂
    simp only [ζ, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hζ_mod : ∀ j r, ζ j (r % m) = ζ j r := by
    intro j r
    simp only [ζ]
    set q₁ := r / m
    have hdiv : ((r : ℕ) : ℂ) = ((r % m : ℕ) : ℂ) + (m : ℂ) * (q₁ : ℂ) := by
      have hnat := Nat.mod_add_div r m
      have hc : (((r % m + m * q₁ : ℕ) : ℂ)) = (r : ℂ) := by exact_mod_cast hnat
      push_cast at hc; linear_combination -hc
    have hexp : 2 * Real.pi * Complex.I * ((j.val * r : ℕ) : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I * ((j.val * (r % m) : ℕ) : ℂ) / (m : ℂ) +
        ((j.val * q₁ : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; rw [hdiv]; field_simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hζ_ne1 : ∀ (d : ℕ), 0 < d → d < m →
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) ≠ 1 := by
    intro d hd0 hdm h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨t, ht⟩ := h1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht' : (d : ℂ) = (t : ℂ) * (m : ℂ) := by
      have h2 : (d : ℂ) / (m : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (m : ℂ))
            = 2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
          _ = (2 * Real.pi * Complex.I) * (t : ℂ) := by ring
      exact (div_eq_iff hm_ne).mp h2
    have ht_int : (d : ℤ) = t * (m : ℤ) := by exact_mod_cast ht'
    have hle : (0 : ℤ) < t * (m : ℤ) := by omega
    have ht_pos : 1 ≤ t := by nlinarith
    nlinarith
  have hsum_ζ : ∀ (d : ℕ),
      ∑ r : Fin m, Complex.exp (2 * Real.pi * Complex.I * ((d * r.val : ℕ) : ℂ) / (m : ℂ)) =
      if d % m = 0 then (m : ℂ) else 0 := by
    intro d
    split_ifs with hd
    · have hterm : ∀ r : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * ((d * r.val : ℕ) : ℂ) / (m : ℂ)) = 1 := by
        intro r
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd
        have hexp : 2 * Real.pi * Complex.I * ((d * r.val : ℕ) : ℂ) / (m : ℂ) =
            ((t * r.val : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
          rw [ht]; push_cast; field_simp
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · set r₁ := d % m
      let ωd := Complex.exp (2 * Real.pi * Complex.I * (r₁ : ℂ) / (m : ℂ))
      have hωd_ne1 : ωd ≠ 1 := hζ_ne1 r₁ (Nat.pos_of_ne_zero hd) (Nat.mod_lt d (by omega))
      have hpow : ∀ r : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * ((d * r.val : ℕ) : ℂ) / (m : ℂ)) = ωd ^ r.val := by
        intro r
        rw [← Complex.exp_nat_mul]
        set q₁ := d / m
        have hdiv : (d : ℂ) = (r₁ : ℂ) + (m : ℂ) * (q₁ : ℂ) := by
          have hnat := Nat.mod_add_div d m
          have hc : (((r₁ + m * q₁ : ℕ) : ℂ)) = (d : ℂ) := by exact_mod_cast hnat
          push_cast at hc; linear_combination -hc
        have hexp : 2 * Real.pi * Complex.I * ((d * r.val : ℕ) : ℂ) / (m : ℂ) =
            (r.val : ℂ) * (2 * Real.pi * Complex.I * (r₁ : ℂ) / (m : ℂ)) +
            ((q₁ * r.val : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; rw [hdiv]; field_simp
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hωdm : ωd ^ m = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (m : ℂ) * (2 * Real.pi * Complex.I * (r₁ : ℂ) / (m : ℂ)) =
            ((r₁ : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [hpow]
      have hgeom : (ωd - 1) * ∑ r : Fin m, ωd ^ r.val = ωd ^ m - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ωd ^ r) m, mul_comm, geom_sum_mul]
      rw [hωdm, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hωd_ne1)
  -- Projections P_j onto the ζ j eigenspace of ρ k₀
  let projK (j : Fin m) : V →ₗ[ℂ] V :=
    (m : ℂ)⁻¹ • ∑ r : Fin m, (ζ j r.val)⁻¹ • ρ (k₀.1 ^ r.val)
  have hρk₀_projK : ∀ j : Fin m, (ρ k₀.1).comp (projK j) = ζ j 1 • projK j := by
    intro j
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, projK, LinearMap.sum_apply,
      map_smul, map_sum, smul_comm (ζ j 1)]
    congr 1
    rw [Finset.smul_sum]
    let eShift : Fin m ≃ Fin m :=
      ⟨fun r => ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
       fun r => ⟨(r.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩,
       fun r => Fin.ext (by
         dsimp only; have hr := r.isLt
         by_cases h : r.val + 1 < m
         · rw [Nat.mod_eq_of_lt h, show r.val + 1 + m - 1 = r.val + m by omega,
             Nat.add_mod_right, Nat.mod_eq_of_lt hr]
         · have hr1 : r.val + 1 = m := by omega
           rw [hr1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega),
       fun r => Fin.ext (by
         dsimp only; have hr := r.isLt
         by_cases h : r.val = 0
         · rw [h, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
             show m - 1 + 1 = m by omega, Nat.mod_self]
         · rw [show r.val + m - 1 = (r.val - 1) + m by omega, Nat.add_mod_right,
             Nat.mod_eq_of_lt (show r.val - 1 < m by omega),
             show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr])⟩
    refine Fintype.sum_equiv eShift _ _ fun r => ?_
    simp only [eShift, Equiv.coe_fn_mk, ← Module.End.mul_apply, ← map_mul, ← pow_succ', smul_smul]
    have hpow_mod : k₀.1 ^ ((r.val + 1) % m) = k₀.1 ^ (r.val + 1) := by
      have hk : k₀ ^ ((r.val + 1) % orderOf k₀) = k₀ ^ (r.val + 1) := pow_mod_orderOf k₀ (r.val + 1)
      rw [hord_k₀] at hk
      exact congrArg Subtype.val hk
    rw [hpow_mod, hζ_mod, hζ_add j r.val 1, mul_inv]
    congr 1
    have hne : ζ j 1 ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hρk₀pow_projK : ∀ (j : Fin m) (s : ℕ),
      (ρ (k₀.1 ^ s)).comp (projK j) = ζ j s • projK j := by
    intro j s
    induction s with
    | zero => ext v; simp [ζ]
    | succ s ih =>
      rw [pow_succ', map_mul]
      change (ρ k₀.1).comp ((ρ (k₀.1 ^ s)).comp (projK j)) = _
      rw [ih, LinearMap.comp_smul, hρk₀_projK, smul_smul, ← hζ_add, add_comm]
  have hprojK_idemp : ∀ j : Fin m, (projK j).comp (projK j) = projK j := by
    intro j
    ext v
    simp only [LinearMap.comp_apply]
    rw [show (projK j) (projK j v) =
      ((m : ℂ)⁻¹ • ∑ r : Fin m, (ζ j r.val)⁻¹ • ρ (k₀.1 ^ r.val)) (projK j v) from rfl]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ r : Fin m, (ρ (k₀.1 ^ r.val)) (projK j v) = ζ j r.val • projK j v :=
      fun r => congrArg (fun T => T v) (hρk₀pow_projK j r.val)
    have hζne : ∀ r : Fin m, ζ j r.val ≠ 0 := fun _ => Complex.exp_ne_zero _
    simp_rw [hterm, smul_smul, inv_mul_cancel₀ (hζne _), one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul]
  have hsum_projK : ∑ j : Fin m, projK j = LinearMap.id := by
    ext v
    simp only [LinearMap.sum_apply, projK, LinearMap.smul_apply, LinearMap.id_apply, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hinner : ∀ r : Fin m, ∑ j : Fin m, (ζ j r.val)⁻¹ = if r.val = 0 then (m : ℂ) else 0 := by
      intro r
      have hterm : ∀ j : Fin m, (ζ j r.val)⁻¹ =
          Complex.exp (2 * Real.pi * Complex.I * (((m - r.val) * j.val : ℕ) : ℂ) / (m : ℂ)) := by
        intro j
        simp only [ζ, ← Complex.exp_neg]
        have h1 : - (2 * Real.pi * Complex.I * ((j.val * r.val : ℕ) : ℂ) / (m : ℂ)) =
            2 * Real.pi * Complex.I * (((m - r.val) * j.val : ℕ) : ℂ) / (m : ℂ) +
            ((-(j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hr : r.val ≤ m := r.isLt.le
          push_cast [Nat.cast_sub hr]; field_simp; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(j.val : ℤ)), mul_one]
      simp_rw [hterm, hsum_ζ (m - r.val)]
      congr 1
      have hr := r.isLt
      rw [propext_iff]
      constructor
      · intro h
        by_contra hr0
        rw [Nat.mod_eq_of_lt (show m - r.val < m by omega)] at h
        omega
      · intro hr0; rw [hr0, Nat.sub_zero, Nat.mod_self]
    simp_rw [hinner]
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hm_ne]
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [hr0]
    · intro h; exact absurd h0 h
  let a (j : Fin m) : ℕ := Module.finrank ℂ (LinearMap.range (projK j))
  have htr_projK : ∀ j : Fin m, LinearMap.trace ℂ V (projK j) = (a j : ℂ) := by
    intro j
    have hproj : LinearMap.IsProj (LinearMap.range (projK j)) (projK j) :=
      ⟨fun v => ⟨v, rfl⟩, fun v ⟨w, hw⟩ => by
        rw [← hw]; exact congrArg (fun T => T w) (hprojK_idemp j)⟩
    exact hproj.trace
  have hchar_kpow : ∀ r : ℕ, ρ.character (k₀.1 ^ r) = ∑ j : Fin m, (a j : ℂ) * ζ j r := by
    intro r
    rw [Representation.character]
    have hcomp : ρ (k₀.1 ^ r) = ∑ j : Fin m, ζ j r • projK j := by
      ext v
      have h1 : v = ∑ j : Fin m, projK j v := by
        have h := congrArg (fun T => T v) hsum_projK
        simpa [LinearMap.sum_apply] using h.symm
      conv_lhs => rw [h1]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun T => T v) (hρk₀pow_projK j r)
    rw [hcomp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, htr_projK, mul_comm]
  -- Equation 1: ∑ j, a j = 2 * m - 2
  have hsum_a : ∑ j : Fin m, a j = 2 * m - 2 := by
    have h1 := hchar_kpow 0
    simp only [pow_zero, Representation.char_one, hdimV, ζ, mul_zero, Nat.cast_zero, zero_div,
      Complex.exp_zero, mul_one] at h1
    have h2 : ((2 * m - 2 : ℕ) : ℂ) = ((∑ j : Fin m, a j : ℕ) : ℂ) := by simpa using h1
    exact (Nat.cast_injective h2).symm
  -- Equation 2: ∑ j, (a j)^2 = 4 * m - 6
  have hsum_a2 : ∑ j : Fin m, a j ^ 2 = 4 * m - 6 := by
    have hK_re : ∑ r : Fin m, ρ.character (k₀.1 ^ r.val) * ρ.character (k₀.1 ^ r.val)⁻¹ =
        (m : ℂ) * (4 * (m : ℂ) - 6) := by
      rw [← hK_orth]
      exact Fintype.sum_equiv eK _ _ fun r => rfl
    have hinv_pow : ∀ r : Fin m, (k₀.1 ^ r.val)⁻¹ = k₀.1 ^ (m - r.val) := by
      intro r
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, Nat.add_sub_of_le r.isLt.le]
      have hk : k₀ ^ m = 1 := by rw [← hord_k₀, pow_orderOf_eq_one]
      exact congrArg Subtype.val hk
    have hcalc : ∑ r : Fin m, ρ.character (k₀.1 ^ r.val) * ρ.character (k₀.1 ^ r.val)⁻¹ =
        (m : ℂ) * ∑ j : Fin m, (a j : ℂ) ^ 2 := by
      simp_rw [hinv_pow, hchar_kpow, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin m,
          ∑ r : Fin m, ∑ l : Fin m, (a j : ℂ) * ζ j r.val * ((a l : ℂ) * ζ l (m - r.val)) =
          (m : ℂ) * (a j : ℂ) ^ 2 := by
        intro j
        rw [Finset.sum_comm]
        have h2 : ∀ l : Fin m,
            ∑ r : Fin m, (a j : ℂ) * ζ j r.val * ((a l : ℂ) * ζ l (m - r.val)) =
            if j = l then (m : ℂ) * (a j : ℂ) ^ 2 else 0 := by
          intro l
          have hfac : ∀ r : Fin m,
              (a j : ℂ) * ζ j r.val * ((a l : ℂ) * ζ l (m - r.val)) =
              ((a j : ℂ) * (a l : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (((j.val + m - l.val) * r.val : ℕ) : ℂ) / (m : ℂ)) := by
            intro r
            have hzl : ζ j r.val * ζ l (m - r.val) =
                Complex.exp (2 * Real.pi * Complex.I * (((j.val + m - l.val) * r.val : ℕ) : ℂ) / (m : ℂ)) := by
              simp only [ζ, ← Complex.exp_add]
              have hr : r.val ≤ m := r.isLt.le
              have hl : l.val ≤ j.val + m := by have := l.isLt; omega
              have hexp : 2 * Real.pi * Complex.I * ((j.val * r.val : ℕ) : ℂ) / (m : ℂ) +
                  2 * Real.pi * Complex.I * ((l.val * (m - r.val) : ℕ) : ℂ) / (m : ℂ) =
                  2 * Real.pi * Complex.I * (((j.val + m - l.val) * r.val : ℕ) : ℂ) / (m : ℂ) +
                  ((((l.val : ℤ) - (r.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
                push_cast [Nat.cast_sub hr, Nat.cast_sub hl]; field_simp; ring
              rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I ((l.val : ℤ) - (r.val : ℤ)), mul_one]
            calc (a j : ℂ) * ζ j r.val * ((a l : ℂ) * ζ l (m - r.val))
                = (a j : ℂ) * (a l : ℂ) * (ζ j r.val * ζ l (m - r.val)) := by ring
              _ = _ := by rw [hzl]
          simp_rw [hfac, ← Finset.mul_sum, hsum_ζ (j.val + m - l.val)]
          have hmod : (j.val + m - l.val) % m = 0 ↔ j = l := by
            have hj := j.isLt; have hl := l.isLt
            constructor
            · intro h
              by_cases hlt : j.val < l.val
              · rw [Nat.mod_eq_of_lt (show j.val + m - l.val < m by omega)] at h; omega
              · by_cases hgt : l.val < j.val
                · rw [show j.val + m - l.val = (j.val - l.val) + m by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - l.val < m by omega)] at h
                  omega
                · exact Fin.ext (by omega)
            · rintro rfl; simp
          rw [if_congr hmod rfl rfl]
          split_ifs with h1
          · subst h1; ring
          · ring
        simp_rw [h2]; simp
      simp_rw [h1]
    rw [hcalc] at hK_re
    have heq := mul_left_cancel₀ hm_ne hK_re
    have hcast : ((∑ j : Fin m, a j ^ 2 : ℕ) : ℂ) = ((4 * m - 6 : ℕ) : ℂ) := by
      have : ((4 * m - 6 : ℕ) : ℂ) = 4 * (m : ℂ) - 6 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; simpa using heq
    exact Nat.cast_injective hcast
  -- Equation 3: a ⟨0, _⟩ = 0 and a ⟨m / 2, _⟩ = 0
  have hsum_sq0 : a ⟨0, by omega⟩ + a ⟨m / 2, by omega⟩ = 0 := by
    have hK_re : ∑ r : Fin m, ρ.character (k₀.1 ^ (2 * r.val)) = 0 := by
      rw [← hK_sq]
      refine Fintype.sum_equiv eK _ _ fun r => ?_
      change ρ.character (k₀.1 ^ (2 * r.val)) = ρ.character ((k₀.1 ^ r.val) ^ 2)
      rw [← pow_mul, mul_comm]
    have hcalc : ∑ r : Fin m, ρ.character (k₀.1 ^ (2 * r.val)) =
        (m : ℂ) * ((a ⟨0, by omega⟩ : ℂ) + (a ⟨m / 2, by omega⟩ : ℂ)) := by
      simp_rw [hchar_kpow]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin m, ∑ r : Fin m, (a j : ℂ) * ζ j (2 * r.val) =
          if j = ⟨0, by omega⟩ ∨ j = ⟨m / 2, by omega⟩ then (m : ℂ) * (a j : ℂ) else 0 := by
        intro j
        have heq : ∀ r : Fin m, ζ j (2 * r.val) =
            Complex.exp (2 * Real.pi * Complex.I * (((2 * j.val) * r.val : ℕ) : ℂ) / (m : ℂ)) := by
          intro r; simp only [ζ]; congr 3; ring
        simp_rw [heq, ← Finset.mul_sum, hsum_ζ (2 * j.val)]
        have hmod : (2 * j.val) % m = 0 ↔ j = ⟨0, by omega⟩ ∨ j = ⟨m / 2, by omega⟩ := by
          have hj := j.isLt
          constructor
          · intro h
            by_cases h0 : j.val = 0
            · left; exact Fin.ext h0
            · by_cases hlt : 2 * j.val < m
              · rw [Nat.mod_eq_of_lt hlt] at h; omega
              · by_cases heq' : 2 * j.val = m
                · right; exact Fin.ext (by dsimp only; omega)
                · rw [show 2 * j.val = (2 * j.val - m) + m by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (show 2 * j.val - m < m by omega)] at h
                  omega
          · rintro (rfl | rfl)
            · simp
            · change (2 * (m / 2)) % m = 0
              rw [show 2 * (m / 2) = m by omega, Nat.mod_self]
        rw [if_congr hmod rfl rfl]
        split_ifs <;> ring
      simp_rw [hterm]
      have hne_0m : (⟨0, by omega⟩ : Fin m) ≠ ⟨m / 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin m => j = ⟨0, by omega⟩ ∨ j = ⟨m / 2, by omega⟩) =
          {⟨0, by omega⟩, ⟨m / 2, by omega⟩} := by ext j; simp
      rw [hfilt, Finset.sum_pair hne_0m, mul_add]
    rw [hcalc] at hK_re
    have h0 : (a ⟨0, by omega⟩ : ℂ) + (a ⟨m / 2, by omega⟩ : ℂ) = 0 :=
      (mul_eq_zero.mp hK_re).resolve_left hm_ne
    have hcast : ((a ⟨0, by omega⟩ + a ⟨m / 2, by omega⟩ : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
      simpa using h0
    exact Nat.cast_injective hcast
  -- Final sum-of-squares contradiction: ∑_{j ∈ S} (a j - 2)^2 = -6 < 0!
  let j0 : Fin m := ⟨0, by omega⟩
  let jh : Fin m := ⟨m / 2, by omega⟩
  have ha0 : a j0 = 0 := by dsimp only [j0]; omega
  have hah : a jh = 0 := by dsimp only [jh]; omega
  have hj0_ne : j0 ≠ jh := by intro h; have := congrArg Fin.val h; dsimp only [j0, jh] at this; omega
  let S : Finset (Fin m) := (Finset.univ.erase j0).erase jh
  have hS_card : S.card = m - 2 := by
    have hjh_in : jh ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hjh_in, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hS_sum1 : ∑ j ∈ S, (a j : ℤ) = 2 * (m : ℤ) - 2 := by
    have hjh_in : jh ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩
    have h1 : ∑ j : Fin m, (a j : ℤ) = (a j0 : ℤ) + (a jh : ℤ) + ∑ j ∈ S, (a j : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← Finset.add_sum_erase _ _ hjh_in, add_assoc]
    have h2 : ∑ j : Fin m, (a j : ℤ) = 2 * (m : ℤ) - 2 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hsum_a
      push_cast [show 2 ≤ 2 * m by omega] at this
      exact this
    rw [ha0, hah] at h1
    simp only [Nat.cast_zero, zero_add] at h1
    linarith
  have hS_sum2 : ∑ j ∈ S, (a j : ℤ) ^ 2 = 4 * (m : ℤ) - 6 := by
    have hjh_in : jh ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj0_ne.symm, Finset.mem_univ _⟩
    have h1 : ∑ j : Fin m, (a j : ℤ) ^ 2 = (a j0 : ℤ) ^ 2 + (a jh : ℤ) ^ 2 + ∑ j ∈ S, (a j : ℤ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← Finset.add_sum_erase _ _ hjh_in, add_assoc]
    have h2 : ∑ j : Fin m, (a j : ℤ) ^ 2 = 4 * (m : ℤ) - 6 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hsum_a2
      push_cast [show 6 ≤ 4 * m by omega] at this
      exact this
    rw [ha0, hah] at h1
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_add] at h1
    linarith
  have hnonneg : (0 : ℤ) ≤ ∑ j ∈ S, ((a j : ℤ) - 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ j ∈ S, ((a j : ℤ) - 2) ^ 2 =
      (∑ j ∈ S, (a j : ℤ) ^ 2) - 4 * (∑ j ∈ S, (a j : ℤ)) + 4 * (S.card : ℤ) := by
    have hterm : ∀ j : Fin m, ((a j : ℤ) - 2) ^ 2 = (a j : ℤ) ^ 2 - 4 * (a j : ℤ) + 4 :=
      fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSc : (S.card : ℤ) = (m : ℤ) - 2 := by
    rw [hS_card]; exact Nat.cast_sub hm_ge2
  rw [hexpand, hS_sum1, hS_sum2, hSc] at hnonneg
  linarith

/-- Case 3b: `q % 4 = 3` and `unipSpace hn ρ 0 = ⊥` (cuspidal representation). -/
private lemma case_mod4_eq3_cuspidal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hn : 0 < n) (hq3 : Fintype.card (F p n) % 4 = 3)
    (ρ : Representation ℂ (G p n) V) [ρ.IsIrreducible]
    (hfs : fsIndicator ρ = -1) (hV0 : unipSpace hn ρ 0 = ⊥) : False := by
  classical
  have hnsq_neg1 : ¬ IsSquare (-1 : F p n) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  set q := Fintype.card (F p n)
  have h2ne : (2 : F p n) ≠ 0 := fun h2 => hnsq_neg1 ⟨1, by linear_combination -h2⟩
  have hp2 : p ≠ 2 := by
    intro hp2
    have h : ((2 : ℕ) : F p n) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero (F p n) p
    exact h2ne (by simpa using h)
  have hq3_ge : 3 ≤ q := by
    have hq2 : 2 ≤ q := by
      have hc : q = p ^ n := by dsimp only [q]; rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn.ne'
      calc 2 ≤ p ^ 1 := by simpa using hp.out.two_le
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
        _ = q := hc.symm
    have hq3' : q % 4 = 3 := hq3
    omega
  obtain ⟨ω, hinv, halt, hnondeg, hdim2, hchar_inv⟩ :=
    exists_nondeg_alt_of_fsIndicator_eq_neg_one ρ hfs
  -- Step 1: Every c ≠ 0 has finrank (unipSpace hn ρ c) = 1
  -- (a) t a maps V_c isomorphically onto V_{a² * c} (Wait: check sign!)
  have ht_maps : ∀ (a : (F p n)ˣ) (c : F p n) (v : V),
      v ∈ unipSpace hn ρ c → ρ (t a) v ∈ unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) := by
    intro a c v hv
    rw [mem_unipSpace_iff] at hv ⊢
    intro x
    have hconj : u x * t a = t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x) := by
      have h := t_conj_u a⁻¹ x
      simp only [map_inv, inv_inv] at h
      calc u x * t a = t a * ((t a)⁻¹ * u x * t a) := by group
        _ = t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x) := by rw [h]
    calc ρ (u x) (ρ (t a) v) = ρ (u x * t a) v := by rw [map_mul]; rfl
      _ = ρ (t a * u (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * x)) v := by rw [hconj]
      _ = ρ (t a) (ρ (u _) v) := by rw [map_mul]; rfl
      _ = ρ (t a) (psi p n hn c _ • v) := by rw [hv]
      _ = psi p n hn (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) x • ρ (t a) v := by
        rw [map_smul]; congr 1; simp only [psi]; congr 1; ring
  have hfin_eq_sq : ∀ (a : (F p n)ˣ) (c : F p n),
      Module.finrank ℂ (unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c)) =
      Module.finrank ℂ (unipSpace hn ρ c) := by
    intro a c
    have h1 : Module.finrank ℂ (unipSpace hn ρ c) ≤
        Module.finrank ℂ (unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c)) := by
      let φ : unipSpace hn ρ c →ₗ[ℂ] unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) :=
        { toFun := fun v => ⟨ρ (t a) v.1, ht_maps a c v.1 v.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp }
      have hinj : Function.Injective φ := fun v₁ v₂ h => by
        ext
        have h' : ρ (t a) v₁.1 = ρ (t a) v₂.1 := congrArg Subtype.val h
        have h'' := congrArg (ρ (t a)⁻¹) h'
        simpa [← Module.End.mul_apply, ← map_mul] using h''
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have h2 : Module.finrank ℂ (unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c)) ≤
        Module.finrank ℂ (unipSpace hn ρ c) := by
      have hback : (((a : (F p n)ˣ) : F p n) ^ 2) * (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) = c := by
        rw [← mul_assoc, ← mul_pow]; simp
      let φ : unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) →ₗ[ℂ] unipSpace hn ρ c :=
        { toFun := fun v => ⟨ρ (t a⁻¹) v.1, by
            have := ht_maps a⁻¹ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) v.1 v.2
            simpa [inv_inv, hback] using this⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp }
      have hinj : Function.Injective φ := fun v₁ v₂ h => by
        ext
        have h' : ρ (t a⁻¹) v₁.1 = ρ (t a⁻¹) v₂.1 := congrArg Subtype.val h
        have h'' := congrArg (ρ (t a⁻¹)⁻¹) h'
        simpa [← Module.End.mul_apply, ← map_mul] using h''
      exact LinearMap.finrank_le_finrank_of_injective hinj
    omega
  -- (b) V_c ≠ ⊥ implies V_{-c} ≠ ⊥ (by nondegeneracy of ω and orthogonality)
  have hneg_ne_bot : ∀ c : F p n, unipSpace hn ρ c ≠ ⊥ → unipSpace hn ρ (-c) ≠ ⊥ := by
    intro c hc hneg
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    obtain ⟨w, hvw⟩ := hnondeg v hv_ne
    have hsum : w = ∑ d : F p n, projU hn ρ d w := by
      have h := congrArg (fun T => T w) (sum_projU hn ρ)
      simpa [LinearMap.sum_apply] using h.symm
    apply hvw
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hdc : d = -c
    · subst hdc
      have hmem : projU hn ρ (-c) w ∈ unipSpace hn ρ (-c) := ⟨w, rfl⟩
      rw [hneg] at hmem
      have h0 : projU hn ρ (-c) w = 0 := hmem
      rw [h0, map_zero]
    · refine bilin_eq_zero_of_unipSpace hn ρ hinv ?_ hv_mem ⟨w, rfl⟩
      intro h0; apply hdc; linear_combination h0
  -- (c) Since ¬ IsSquare (-1), every c ≠ 0 has finrank (unipSpace hn ρ c) = 1
  obtain ⟨c₀, hc₀_ne0, hc₀_ne⟩ := exists_nonzero_unipSpace hn ρ hdim2
  have hneg_c₀_ne : unipSpace hn ρ (-c₀) ≠ ⊥ := hneg_ne_bot c₀ hc₀_ne
  have hfin_one : ∀ c : F p n, c ≠ 0 → Module.finrank ℂ (unipSpace hn ρ c) = 1 := by
    intro c hc
    have hle1 := finrank_unipSpace_le_one hn ρ hc
    -- Ratio c / c₀ is either a square or -square!
    have hratio : IsSquare (c / c₀) ∨ IsSquare (-(c / c₀)) := by
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (F p n)ˣ)
      obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 (-1) (by simp)))
      obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 (c / c₀) (div_ne_zero hc hc₀_ne0)))
      have hk₁_odd : k₁ % 2 ≠ 0 := by
        intro hev; apply hnsq_neg1
        refine ⟨(ζ ^ (k₁ / 2) : (F p n)ˣ).1, ?_⟩
        have : (ζ ^ (k₁ / 2)) * (ζ ^ (k₁ / 2)) = Units.mk0 (-1) (by simp) := by
          rw [← zpow_add, show k₁ / 2 + k₁ / 2 = k₁ by omega, hk₁]
        exact (congrArg Units.val this).symm
      by_cases hev : k₂ % 2 = 0
      · left; refine ⟨(ζ ^ (k₂ / 2) : (F p n)ˣ).1, ?_⟩
        have : (ζ ^ (k₂ / 2)) * (ζ ^ (k₂ / 2)) = Units.mk0 (c / c₀) (div_ne_zero hc hc₀_ne0) := by
          rw [← zpow_add, show k₂ / 2 + k₂ / 2 = k₂ by omega, hk₂]
        exact (congrArg Units.val this).symm
      · right; refine ⟨(ζ ^ ((k₁ + k₂) / 2) : (F p n)ˣ).1, ?_⟩
        have : (ζ ^ ((k₁ + k₂) / 2)) * (ζ ^ ((k₁ + k₂) / 2)) =
            Units.mk0 (-1) (by simp) * Units.mk0 (c / c₀) (div_ne_zero hc hc₀_ne0) := by
          rw [← zpow_add, show (k₁ + k₂) / 2 + (k₁ + k₂) / 2 = k₁ + k₂ by omega, zpow_add, hk₁, hk₂]
        have hval := congrArg Units.val this
        simpa using hval.symm
    have hpos : 0 < Module.finrank ℂ (unipSpace hn ρ c) := by
      rcases hratio with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr0 : r ≠ 0 := by
          intro h; rw [h, mul_zero] at hr; exact div_ne_zero hc hc₀_ne0 hr
        let au : (F p n)ˣ := (Units.mk0 r hr0)⁻¹
        have heq : (((au⁻¹ : (F p n)ˣ) : F p n) ^ 2) * c₀ = c := by
          simp only [au, inv_inv, Units.val_mk0, sq, ← hr]; field_simp
        have hfr := hfin_eq_sq au c₀
        rw [heq] at hfr
        rw [hfr]
        exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hc₀_ne)
      · have hr0 : r ≠ 0 := by
          intro h; rw [h, mul_zero] at hr; exact neg_ne_zero.mpr (div_ne_zero hc hc₀_ne0) hr
        let au : (F p n)ˣ := (Units.mk0 r hr0)⁻¹
        have heq : (((au⁻¹ : (F p n)ˣ) : F p n) ^ 2) * (-c₀) = c := by
          simp only [au, inv_inv, Units.val_mk0, sq, ← hr]; field_simp
        have hfr := hfin_eq_sq au (-c₀)
        rw [heq] at hfr
        rw [hfr]
        exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hneg_c₀_ne)
    omega
  -- Step 2: Trace values on 1, u x (x ≠ 0), and t a (t a ≠ 1) via projU decomposition!
  have htr_projU : ∀ c : F p n, LinearMap.trace ℂ V (projU hn ρ c) =
      (Module.finrank ℂ (unipSpace hn ρ c) : ℂ) := by
    intro c
    have hproj : LinearMap.IsProj (unipSpace hn ρ c) (projU hn ρ c) :=
      ⟨fun v => ⟨v, rfl⟩, fun v ⟨w, hw⟩ => by
        rw [← hw]
        have := congrArg (fun T => T w) (projU_comp_projU hn ρ c c)
        simpa using this⟩
    exact hproj.trace
  have hdimV : Module.finrank ℂ V = q - 1 := by
    have h1 : (Module.finrank ℂ V : ℂ) = LinearMap.trace ℂ V (LinearMap.id) := by simp
    rw [← sum_projU hn ρ, map_sum] at h1
    simp_rw [htr_projU] at h1
    have hsum : ∑ c : F p n, (Module.finrank ℂ (unipSpace hn ρ c) : ℂ) = ((q - 1 : ℕ) : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F p n)), hV0, finrank_bot,
        Nat.cast_zero, zero_add]
      have hterm : ∀ c ∈ Finset.univ.erase (0 : F p n),
          (Module.finrank ℂ (unipSpace hn ρ c) : ℂ) = 1 := fun c hc => by
        rw [hfin_one c (Finset.ne_of_mem_erase hc), Nat.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum] at h1
    exact Nat.cast_injective h1
  have hchar_u : ∀ x : F p n, x ≠ 0 → ρ.character (u x) = -1 := by
    intro x hx
    rw [Representation.character]
    have hcomp : ρ (u x) = ∑ c : F p n, psi p n hn c x • projU hn ρ c := by
      ext v
      have h1 : v = ∑ c : F p n, projU hn ρ c v := by
        have h := congrArg (fun T => T v) (sum_projU hn ρ)
        simpa [LinearMap.sum_apply] using h.symm
      conv_lhs => rw [h1]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact congrArg (fun T => T v) (rho_u_comp_projU hn ρ c x)
    rw [hcomp, map_sum]
    simp_rw [map_smul, smul_eq_mul, htr_projU]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F p n)), hV0, finrank_bot,
      Nat.cast_zero, mul_zero, zero_add]
    have hterm : ∀ c ∈ Finset.univ.erase (0 : F p n),
        psi p n hn c x * (Module.finrank ℂ (unipSpace hn ρ c) : ℂ) = psi p n hn c x :=
      fun c hc => by rw [hfin_one c (Finset.ne_of_mem_erase hc), Nat.cast_one, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have htot := sum_psi_left hn x
    rw [if_neg hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F p n)), psi_zero_left] at htot
    linear_combination htot
  have hchar_t : ∀ a : (F p n)ˣ, t a ≠ 1 → ρ.character (t a) = 0 := by
    intro a hta
    have ha2 : ((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 ≠ 1 := by
      intro h1
      apply hta
      rw [t_eq_one_iff]
      have hfac : (a⁻¹.1 - 1) * (a⁻¹.1 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact inv_eq_one.mp (Units.ext (sub_eq_zero.mp h))
      · right
        have ha1 : a⁻¹ = -1 := Units.ext (by simpa using eq_neg_of_add_eq_zero_left h)
        rw [← inv_inv a, ha1]; simp
    rw [Representation.character]
    have hcomp : ρ (t a) = ∑ c : F p n, (ρ (t a)).comp (projU hn ρ c) := by
      ext v
      have h1 : v = ∑ c : F p n, projU hn ρ c v := by
        have h := congrArg (fun T => T v) (sum_projU hn ρ)
        simpa [LinearMap.sum_apply] using h.symm
      conv_lhs => rw [h1]
      rw [map_sum, LinearMap.sum_apply]; rfl
    rw [hcomp, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0
    · subst hc
      have hzero : projU hn ρ 0 = 0 := by
        ext v; have hmem : projU hn ρ 0 v ∈ unipSpace hn ρ 0 := ⟨v, rfl⟩
        rw [hV0] at hmem; exact hmem
      rw [hzero, LinearMap.comp_zero, map_zero]
    · -- Trace of ρ (t a) ∘ projU c = Trace of projU c ∘ ρ (t a) ∘ projU c = 0 since a⁻² * c ≠ c!
      have hpp : (ρ (t a)).comp (projU hn ρ c) =
          ((ρ (t a)).comp (projU hn ρ c)) * (projU hn ρ c) := by
        change (ρ (t a)).comp (projU hn ρ c) = ((ρ (t a)).comp (projU hn ρ c)).comp (projU hn ρ c)
        rw [LinearMap.comp_assoc, projU_comp_projU, if_pos rfl]
      rw [hpp, LinearMap.trace_mul_comm]
      have hvanish : (projU hn ρ c) * ((ρ (t a)).comp (projU hn ρ c)) = 0 := by
        ext v
        have hmem : ρ (t a) (projU hn ρ c v) ∈ unipSpace hn ρ (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c) :=
          ht_maps a c (projU hn ρ c v) ⟨v, rfl⟩
        rcases hmem with ⟨w, hw⟩
        change (projU hn ρ c) (ρ (t a) (projU hn ρ c v)) = 0
        rw [← hw]
        have hne : c ≠ ((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c := by
          intro h; apply ha2
          have : (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 - 1) * c = 0 := by linear_combination -h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc)
        have h0 := congrArg (fun T => T w) (projU_comp_projU hn ρ c (((a⁻¹ : (F p n)ˣ) : F p n) ^ 2 * c))
        rw [if_neg hne] at h0
        exact h0
      rw [hvanish, map_zero]
  -- Step 3: Evaluate ∑ g, χ(g) χ(g⁻¹) = |G| and ∑ g, χ(g^2) = -|G| using the 4-part partition of G!
  -- Partition Finset.univ of G into {1}, Unip, Split, NonSplit
  let S1 : Finset (G p n) := {1}
  let SUnip : Finset (G p n) := Finset.univ.filter (fun g : G p n => g ≠ 1 ∧ disc g = 0)
  let SSplit : Finset (G p n) := Finset.univ.filter (fun g : G p n => disc g ≠ 0 ∧ IsSquare (disc g))
  let SNonSplit : Finset (G p n) := Finset.univ.filter (fun g : G p n => ¬ IsSquare (disc g))
  have hpart : ∀ f : G p n → ℂ,
      ∑ g : G p n, f g = f 1 + ∑ g ∈ SUnip, f g + ∑ g ∈ SSplit, f g + ∑ g ∈ SNonSplit, f g := by
    intro f
    have hd1 : Disjoint S1 SUnip := by simp [S1, SUnip]
    have hd2 : Disjoint (S1 ∪ SUnip) SSplit := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [S1, SUnip, SSplit, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hg1 hg2
      rcases hg1 with rfl | ⟨_, hd⟩
      · exact hg2.1 (by change disc (proj p n 1) = 0; rw [disc_proj]; simp; ring)
      · exact hg2.1 hd
    have hd3 : Disjoint (S1 ∪ SUnip ∪ SSplit) SNonSplit := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [S1, SUnip, SSplit, SNonSplit, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
      rcases hg1 with (rfl | ⟨_, hd⟩) | ⟨_, hsq⟩
      · exact hg2 ⟨0, by change disc (proj p n 1) = 0 * 0; rw [disc_proj]; simp; ring⟩
      · exact hg2 ⟨0, by simp [hd]⟩
      · exact hg2 hsq
    have hunion : S1 ∪ SUnip ∪ SSplit ∪ SNonSplit = Finset.univ := by
      ext g
      simp only [S1, SUnip, SSplit, SNonSplit, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hsq : IsSquare (disc g)
      · by_cases hd : disc g = 0
        · by_cases hg1 : g = 1
          · exact Or.inl (Or.inl (Or.inl hg1))
          · exact Or.inl (Or.inl (Or.inr ⟨hg1, hd⟩))
        · exact Or.inl (Or.inr ⟨hd, hsq⟩)
      · exact Or.inr hsq
    rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_singleton]
  have hUnip_val : ∀ g ∈ SUnip, ρ.character g = -1 ∧ ρ.character (g ^ 2) = -1 := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    obtain ⟨h, x, hx, rfl⟩ := unip_conj_u hp2 hg'.1 hg'.2
    have hsq : (h * u x * h⁻¹) ^ 2 = h * u (2 * x) * h⁻¹ := by
      rw [sq, show (2 : F p n) * x = x + x by ring, u_add]; group
    rw [hsq, Representation.char_conj, Representation.char_conj]
    exact ⟨hchar_u x hx, hchar_u (2 * x) (mul_ne_zero h2ne hx)⟩
  have hSplit_val : ∀ g ∈ SSplit, ρ.character g = 0 ∧ ρ.character (g ^ 2) = 0 := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    obtain ⟨h, a, hta, rfl⟩ := split_conj_t hp2 hg'.1 hg'.2
    have hsq : (h * t a * h⁻¹) ^ 2 = h * t (a ^ 2) * h⁻¹ := by
      rw [sq, sq, map_mul]; group
    have hta2 : t (a ^ 2) ≠ 1 := by
      rw [ne_eq, t_eq_one_iff]
      rintro (h1 | h1)
      · have hval : (a : F p n) ^ 2 = 1 := by simpa [sq] using congrArg Units.val h1
        have hfac : (a.1 - 1) * (a.1 + 1) = 0 := by linear_combination hval
        apply hta; rw [t_eq_one_iff]
        rcases mul_eq_zero.mp hfac with h' | h'
        · left; exact Units.ext (sub_eq_zero.mp h')
        · right; exact Units.ext (eq_neg_of_add_eq_zero_left h')
      · have hval : (a : F p n) ^ 2 = -1 := by simpa [sq] using congrArg Units.val h1
        exact hnsq_neg1 ⟨a.1, by simpa [sq] using hval.symm⟩
    rw [hsq, Representation.char_conj, Representation.char_conj]
    exact ⟨hchar_t a hta, hchar_t (a ^ 2) hta2⟩
  -- Orthogonality: ∑ g, χ(g) * χ(g⁻¹) = |G|
  have hGne : (Nat.card (G p n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card (G p n) : ℂ) := invertibleOfNonzero hGne
  have horth : ∑ g : G p n, ρ.character g * ρ.character g⁻¹ = (Nat.card (G p n) : ℂ) := by
    have h := Representation.char_orthonormal ρ ρ
    have hrefl : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
    rw [if_pos hrefl] at h
    have h2 := congrArg ((Nat.card (G p n) : ℂ) * ·) h
    simpa [← mul_assoc, mul_inv_cancel₀ hGne] using h2
  have hfs_sum : ∑ g : G p n, ρ.character (g ^ 2) = -(Nat.card (G p n) : ℂ) := by
    rw [fsIndicator, finsum_eq_sum_of_fintype] at hfs
    have h2 := congrArg ((Nat.card (G p n) : ℂ) * ·) hfs
    simpa [← mul_assoc, mul_inv_cancel₀ hGne] using h2
  -- Compute both sums on KSub \ {1}
  set m := Fintype.card (KSub p n)
  have hm_eq : m = (q + 1) / 2 := card_KSub_mod4_eq3 hq3
  have hm_even : m % 2 = 0 := by omega
  have hm_ge2 : 2 ≤ m := by omega
  have hq_eq : q = 2 * m - 1 := by omega
  have hG_card : Nat.card (G p n) = q * (q - 1) * m := by
    rw [card_PSL2_odd hn hp2]
    have hq1 : Fintype.card (F p n) + 1 = 2 * m := by omega
    change Fintype.card (F p n) * (Fintype.card (F p n) - 1) * (Fintype.card (F p n) + 1) / 2 =
      q * (q - 1) * m
    rw [hq1]
    calc q * (q - 1) * (2 * m) / 2
        = (2 * (q * (q - 1) * m)) / 2 := by ring_nf
      _ = q * (q - 1) * m := Nat.mul_div_cancel_left _ (by omega)
  have hcoeff_K : q * (q - 1) / 2 * 2 = q * (q - 1) := by
    have : 2 ∣ (q - 1) := by omega
    have : 2 ∣ q * (q - 1) := dvd_mul_of_dvd_right this q
    omega
  have hqq_ne : ((q * (q - 1) / 2 : ℕ) : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have : 2 ≤ q * (q - 1) := by nlinarith
    omega
  -- Sum 1: ∑_{k ∈ KSub} χ(k) * χ(k⁻¹) = m * (4m - 6)
  have hK_orth : ∑ k : KSub p n, ρ.character k.1 * ρ.character k.1⁻¹ =
      (m : ℂ) * (4 * (m : ℂ) - 6) := by
    have h1 := hpart (fun g => ρ.character g * ρ.character g⁻¹)
    rw [horth] at h1
    have hUnip_sum : ∑ g ∈ SUnip, ρ.character g * ρ.character g⁻¹ = ((q * q - 1 : ℕ) : ℂ) := by
      have hterm : ∀ g ∈ SUnip, ρ.character g * ρ.character g⁻¹ = 1 := fun g hg => by
        rw [hchar_inv, (hUnip_val g hg).1]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_unip_odd hp2, nsmul_eq_mul, mul_one]
    have hSplit_sum : ∑ g ∈ SSplit, ρ.character g * ρ.character g⁻¹ = 0 := by
      refine Finset.sum_eq_zero fun g hg => by rw [(hSplit_val g hg).1, zero_mul]
    have hNS_sum : ∑ g ∈ SNonSplit, ρ.character g * ρ.character g⁻¹ =
        ((q * (q - 1) / 2 : ℕ) : ℂ) *
          ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1),
            ρ.character k.1 * ρ.character k.1⁻¹ :=
      sum_nonsplit_eq hn hq3 (fun g => ρ.character g * ρ.character g⁻¹) (fun g h => by
        have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
        rw [hinv, Representation.char_conj, Representation.char_conj])
    rw [hUnip_sum, hSplit_sum, hNS_sum, add_zero, inv_one, Representation.char_one, hdimV] at h1
    have hKstar : ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1),
        ρ.character k.1 * ρ.character k.1⁻¹ = 2 * (m : ℂ) - 4 := by
      apply mul_left_cancel₀ hqq_ne
      have hcast1 : ((q * (q - 1) / 2 : ℕ) : ℂ) * 2 = (q : ℂ) * ((q : ℂ) - 1) := by
        have := congrArg (fun x : ℕ => (x : ℂ)) hcoeff_K
        push_cast [show 1 ≤ q by omega] at this
        exact this
      have hcast2 : ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
      have hcast3 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hcastG : (Nat.card (G p n) : ℂ) = (q : ℂ) * ((q : ℂ) - 1) * (m : ℂ) := by
        rw [hG_card]; push_cast [show 1 ≤ q by omega]; ring
      have hq_c : (q : ℂ) = 2 * (m : ℂ) - 1 := by
        have := congrArg (fun x : ℕ => (x : ℂ)) hq_eq
        push_cast [show 1 ≤ 2 * m by omega] at this
        exact this
      rw [hcastG, hcast2, hcast3] at h1
      linear_combination -h1 - hcast1 * (m - 2)
    have hsplitK : ∑ k : KSub p n, ρ.character k.1 * ρ.character k.1⁻¹ =
        ρ.character 1 * ρ.character 1⁻¹ +
        ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1),
          ρ.character k.1 * ρ.character k.1⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : KSub p n))]
      congr 1; congr 1; ext k; simp
    rw [hsplitK, hKstar, inv_one, Representation.char_one, hdimV]
    have hcast3 : ((q - 1 : ℕ) : ℂ) = 2 * (m : ℂ) - 2 := by
      have : q - 1 = 2 * m - 2 := by omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast3]; ring
  -- Sum 2: ∑_{k ∈ KSub} χ(k^2) = 0
  have hK_sq : ∑ k : KSub p n, ρ.character (k.1 ^ 2) = 0 := by
    have h1 := hpart (fun g => ρ.character (g ^ 2))
    rw [hfs_sum] at h1
    have hUnip_sum : ∑ g ∈ SUnip, ρ.character (g ^ 2) = -((q * q - 1 : ℕ) : ℂ) := by
      have hterm : ∀ g ∈ SUnip, ρ.character (g ^ 2) = -1 := fun g hg => (hUnip_val g hg).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_unip_odd hp2, nsmul_eq_mul]; ring
    have hSplit_sum : ∑ g ∈ SSplit, ρ.character (g ^ 2) = 0 :=
      Finset.sum_eq_zero fun g hg => (hSplit_val g hg).2
    have hNS_sum : ∑ g ∈ SNonSplit, ρ.character (g ^ 2) =
        ((q * (q - 1) / 2 : ℕ) : ℂ) *
          ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1), ρ.character (k.1 ^ 2) :=
      sum_nonsplit_eq hn hq3 (fun g => ρ.character (g ^ 2)) (fun g h => by
        have hsq : (h * g * h⁻¹) ^ 2 = h * g ^ 2 * h⁻¹ := by rw [sq, sq]; group
        rw [hsq, Representation.char_conj])
    rw [hUnip_sum, hSplit_sum, hNS_sum, add_zero, one_pow, Representation.char_one, hdimV] at h1
    have hKstar : ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1),
        ρ.character (k.1 ^ 2) = -(2 * (m : ℂ) - 2) := by
      apply mul_left_cancel₀ hqq_ne
      have hcast1 : ((q * (q - 1) / 2 : ℕ) : ℂ) * 2 = (q : ℂ) * ((q : ℂ) - 1) := by
        have := congrArg (fun x : ℕ => (x : ℂ)) hcoeff_K
        push_cast [show 1 ≤ q by omega] at this
        exact this
      have hcast2 : ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
      have hcast3 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hcastG : (Nat.card (G p n) : ℂ) = (q : ℂ) * ((q : ℂ) - 1) * (m : ℂ) := by
        rw [hG_card]; push_cast [show 1 ≤ q by omega]; ring
      rw [hcastG, hcast2, hcast3] at h1
      linear_combination -h1 + hcast1 * (m - 1)
    have hsplitK : ∑ k : KSub p n, ρ.character (k.1 ^ 2) =
        ρ.character (1 ^ 2) +
        ∑ k ∈ Finset.univ.filter (fun k : KSub p n => k ≠ 1), ρ.character (k.1 ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : KSub p n))]
      congr 1; congr 1; ext k; simp
    rw [hsplitK, hKstar, one_pow, Representation.char_one, hdimV]
    have hcast3 : ((q - 1 : ℕ) : ℂ) = 2 * (m : ℂ) - 2 := by
      have : q - 1 = 2 * m - 2 := by omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast3]; ring
  -- Step 4: Cyclic character decomposition of Res_KSub(ρ) and sum-of-squares contradiction!
  exact cyclic_torus_contradiction hq3 ρ m rfl hm_even hm_ge2 (by omega) hK_orth hK_sq

end CaseMod4Eq3_Cuspidal

private theorem main_proof :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (PSL2 p n) V), ρ.IsIrreducible → fsIndicator ρ ≠ -1 := by
  intro p hp n hn V _ _ _ ρ hρ hfs
  have : ρ.IsIrreducible := hρ
  by_cases hp2 : p = 2
  · exact case_p_eq_two hn hp2 ρ hfs
  · have hq_odd : Fintype.card (F p n) % 2 = 1 := by
      have hc : Fintype.card (F p n) = p ^ n := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn.ne'
      have hp_odd : p % 2 = 1 := by
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp2
        · exact hodd
      rw [hc, Nat.pow_mod, hp_odd, one_pow]; norm_num
    have hmod4 : Fintype.card (F p n) % 4 = 1 ∨ Fintype.card (F p n) % 4 = 3 := by omega
    rcases hmod4 with hq1 | hq3
    · exact case_q_mod_4_eq_one hn hq1 ρ hfs
    · by_cases hV0 : unipSpace hn ρ 0 = ⊥
      · exact case_mod4_eq3_cuspidal hn hq3 ρ hfs hV0
      · exact case_odd_unip_fixed hn hp2 ρ hfs hV0

end

end OMA.P_mo_372068

theorem OMA.solution : type_of% @OMA.S_mo_372068.main :=
  OMA.P_mo_372068.main_proof

