import OMAStatements.S_mo_328391
import Mathlib

/-!
# Disproof for mo-328391: counterexample via alternatingGroup (Fin 4)

We refute `GroupEquality` on `G = alternatingGroup (Fin 4)` (order 12) at its 3-dimensional
irreducible representation `V0` (`{v : Fin 4 → ℂ // ∑ i, v i = 0}`) with `a = 2`.
- On the tensor side, `multiplicity V0.character (V0.character * V0.character) = 2`,
  so `(χ, χ)` witnesses nonemptiness of the tensor pair set.
- On the center side, for `g = 1` the centralizer is `A₄` itself, so `FDRep.char_orthonormal`
  gives `centerEntry χ l ∈ {0, 1}`. For `g ≠ 1`, the centralizer `H = central {g}` is abelian
  (`V₄` or `C₃`), so every simple `FDRep ℂ H` is 1-dimensional (`‖ψ h‖ = 1`), and triangle
  inequality gives `‖centerEntry χ l‖ ≤ (∑ h : H, |traceInt h|) / |H| < 2` (`6/4` and `3/3`).
Hence the center set for `a = 2` is empty, contradicting the existence of a bijection.
-/

open CategoryTheory
open OMA.S_mo_328391 (IrrChar representative central centralFintype CenterLabel centerEntry GroupEquality)

noncomputable section

abbrev A4 : Type := alternatingGroup (Fin 4)

private lemma card_A4 : Fintype.card A4 = 12 := by decide

private def V0Space : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∑ i : Fin 4, v i = 0}
  zero_mem' := by show ∑ i : Fin 4, (0 : ℂ) = 0; simp
  add_mem' {a b} ha hb := by
    have ha' : ∑ i : Fin 4, a i = 0 := ha
    have hb' : ∑ i : Fin 4, b i = 0 := hb
    show ∑ i : Fin 4, (a + b) i = 0
    simp [Finset.sum_add_distrib, ha', hb']
  smul_mem' c {x} ha := by
    have ha' : ∑ i : Fin 4, x i = 0 := ha
    show ∑ i : Fin 4, (c • x) i = 0
    simp [← Finset.mul_sum, ha']

private def v0Equiv : V0Space ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![(v.1 0 + v.1 1) / 2, (v.1 0 + v.1 2) / 2, (v.1 0 + v.1 3) / 2]
  invFun c := ⟨c 0 • ![1, 1, -1, -1] + c 1 • ![1, -1, 1, -1] + c 2 • ![1, -1, -1, 1], by
    show ∑ i : Fin 4, _ = 0
    simp [Fin.sum_univ_four]
    ring⟩
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    have hv0 : ∑ j : Fin 4, v.1 j = 0 := v.2
    have hv : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hv0
    fin_cases i
    · simp; linear_combination hv / 2
    · simp; linear_combination -hv / 2
    · simp; linear_combination -hv / 2
    · simp; linear_combination -hv / 2
  right_inv c := by
    ext i
    fin_cases i <;> simp <;> ring

private def v0Basis : Module.Basis (Fin 3) ℂ V0Space :=
  (Pi.basisFun ℂ (Fin 3)).map v0Equiv.symm

private def e0 : V0Space := v0Basis 0
private def e1 : V0Space := v0Basis 1
private def e2 : V0Space := v0Basis 2

private lemma e0_val : e0.1 = ![1, 1, -1, -1] := by
  ext i; fin_cases i <;> simp [e0, v0Basis, v0Equiv]

private lemma e1_val : e1.1 = ![1, -1, 1, -1] := by
  ext i; fin_cases i <;> simp [e1, v0Basis, v0Equiv]

private lemma e2_val : e2.1 = ![1, -1, -1, 1] := by
  ext i; fin_cases i <;> simp [e2, v0Basis, v0Equiv]

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun x : V0Space => x.1 0) h
  simp [e0_val] at this

private def ρ0 : Representation ℂ A4 V0Space where
  toFun g :=
    { toFun := fun v => ⟨fun i => v.1 (g⁻¹.1 i), by
        have hsum := Equiv.sum_comp (g⁻¹.1 : Equiv.Perm (Fin 4)) v.1
        have hv : ∑ i : Fin 4, v.1 i = 0 := v.2
        show ∑ i : Fin 4, v.1 (g⁻¹.1 i) = 0
        exact hsum.trans hv⟩
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
  map_one' := by ext v i; simp
  map_mul' g h := by
    ext v i
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

private def V0_of (H : Type) [Group H] (φ : H →* A4) : FDRep ℂ H :=
  FDRep.of (ρ0.comp φ)

private def V0 : FDRep ℂ A4 := V0_of A4 (MonoidHom.id A4)

private def g1 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def g2 : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def g3 : A4 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def c3 : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma v_add_g1 (v : V0Space) : v + ρ0 g1 v = (2 * v0Equiv v 0) • e0 := by
  ext i
  have hv0 : ∑ j : Fin 4, v.1 j = 0 := v.2
  have hv : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv0
  have h0 : (Equiv.symm g1.1) 0 = 1 := by decide
  have h1 : (Equiv.symm g1.1) 1 = 0 := by decide
  have h2 : (Equiv.symm g1.1) 2 = 3 := by decide
  have h3 : (Equiv.symm g1.1) 3 = 2 := by decide
  fin_cases i
  · simp [ρ0, h0, e0_val, v0Equiv]; ring
  · simp [ρ0, h1, e0_val, v0Equiv]; ring
  · simp [ρ0, h2, e0_val, v0Equiv]; linear_combination hv
  · simp [ρ0, h3, e0_val, v0Equiv]; linear_combination hv

private lemma v_add_g2 (v : V0Space) : v + ρ0 g2 v = (2 * v0Equiv v 1) • e1 := by
  ext i
  have hv0 : ∑ j : Fin 4, v.1 j = 0 := v.2
  have hv : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv0
  have h0 : (Equiv.symm g2.1) 0 = 2 := by decide
  have h1 : (Equiv.symm g2.1) 1 = 3 := by decide
  have h2 : (Equiv.symm g2.1) 2 = 0 := by decide
  have h3 : (Equiv.symm g2.1) 3 = 1 := by decide
  fin_cases i
  · simp [ρ0, h0, e1_val, v0Equiv]; ring
  · simp [ρ0, h1, e1_val, v0Equiv]; linear_combination hv
  · simp [ρ0, h2, e1_val, v0Equiv]; ring
  · simp [ρ0, h3, e1_val, v0Equiv]; linear_combination hv

private lemma v_add_g3 (v : V0Space) : v + ρ0 g3 v = (2 * v0Equiv v 2) • e2 := by
  ext i
  have hv0 : ∑ j : Fin 4, v.1 j = 0 := v.2
  have hv : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hv0
  have h0 : (Equiv.symm g3.1) 0 = 3 := by decide
  have h1 : (Equiv.symm g3.1) 1 = 2 := by decide
  have h2 : (Equiv.symm g3.1) 2 = 1 := by decide
  have h3 : (Equiv.symm g3.1) 3 = 0 := by decide
  fin_cases i
  · simp [ρ0, h0, e2_val, v0Equiv]; ring
  · simp [ρ0, h1, e2_val, v0Equiv]; linear_combination hv
  · simp [ρ0, h2, e2_val, v0Equiv]; linear_combination hv
  · simp [ρ0, h3, e2_val, v0Equiv]; ring

private lemma ρ0_c3_e0 : ρ0 c3 e0 = -e2 := by
  ext i
  have hc0 : (Equiv.symm c3.1) 0 = 2 := by decide
  have hc1 : (Equiv.symm c3.1) 1 = 0 := by decide
  have hc2 : (Equiv.symm c3.1) 2 = 1 := by decide
  have hc3 : (Equiv.symm c3.1) 3 = 3 := by decide
  fin_cases i <;> simp [ρ0, hc0, hc1, hc2, hc3, e0_val, e2_val]

private lemma ρ0_c3_e2 : ρ0 c3 e2 = -e1 := by
  ext i
  have hc0 : (Equiv.symm c3.1) 0 = 2 := by decide
  have hc1 : (Equiv.symm c3.1) 1 = 0 := by decide
  have hc2 : (Equiv.symm c3.1) 2 = 1 := by decide
  have hc3 : (Equiv.symm c3.1) 3 = 3 := by decide
  fin_cases i <;> simp [ρ0, hc0, hc1, hc2, hc3, e2_val, e1_val]

private lemma ρ0_c3_e1 : ρ0 c3 e1 = e0 := by
  ext i
  have hc0 : (Equiv.symm c3.1) 0 = 2 := by decide
  have hc1 : (Equiv.symm c3.1) 1 = 0 := by decide
  have hc2 : (Equiv.symm c3.1) 2 = 1 := by decide
  have hc3 : (Equiv.symm c3.1) 3 = 3 := by decide
  fin_cases i <;> simp [ρ0, hc0, hc1, hc2, hc3, e1_val, e0_val]

private lemma span_e0_e1_e2 (U : Submodule ℂ V0Space)
    (hinv : ∀ g : A4, ∀ v ∈ U, ρ0 g v ∈ U) {v : V0Space} (hvU : v ∈ U) (hv0 : v ≠ 0) :
    U = ⊤ := by
  have he0_or : e0 ∈ U ∨ e1 ∈ U ∨ e2 ∈ U := by
    by_cases h0 : v0Equiv v 0 ≠ 0
    · left
      have hmem : (2 * v0Equiv v 0) • e0 ∈ U := by
        rw [← v_add_g1 v]
        exact U.add_mem hvU (hinv g1 v hvU)
      have hne : (2 * v0Equiv v 0 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h0
      have hsmul := U.smul_mem (2 * v0Equiv v 0)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
    · by_cases h1 : v0Equiv v 1 ≠ 0
      · right; left
        have hmem : (2 * v0Equiv v 1) • e1 ∈ U := by
          rw [← v_add_g2 v]
          exact U.add_mem hvU (hinv g2 v hvU)
        have hne : (2 * v0Equiv v 1 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h1
        have hsmul := U.smul_mem (2 * v0Equiv v 1)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
      · right; right
        have h2 : v0Equiv v 2 ≠ 0 := by
          intro h2'
          apply hv0
          apply v0Equiv.injective
          ext k
          fin_cases k <;> simp_all
        have hmem : (2 * v0Equiv v 2) • e2 ∈ U := by
          rw [← v_add_g3 v]
          exact U.add_mem hvU (hinv g3 v hvU)
        have hne : (2 * v0Equiv v 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h2
        have hsmul := U.smul_mem (2 * v0Equiv v 2)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  have hall : e0 ∈ U ∧ e1 ∈ U ∧ e2 ∈ U := by
    rcases he0_or with he0 | he1 | he2
    · have he2 : e2 ∈ U := by simpa [ρ0_c3_e0] using U.neg_mem (hinv c3 e0 he0)
      have he1 : e1 ∈ U := by simpa [ρ0_c3_e2] using U.neg_mem (hinv c3 e2 he2)
      exact ⟨he0, he1, he2⟩
    · have he0 : e0 ∈ U := by simpa [ρ0_c3_e1] using hinv c3 e1 he1
      have he2 : e2 ∈ U := by simpa [ρ0_c3_e0] using U.neg_mem (hinv c3 e0 he0)
      exact ⟨he0, he1, he2⟩
    · have he1 : e1 ∈ U := by simpa [ρ0_c3_e2] using U.neg_mem (hinv c3 e2 he2)
      have he0 : e0 ∈ U := by simpa [ρ0_c3_e1] using hinv c3 e1 he1
      exact ⟨he0, he1, he2⟩
  rw [eq_top_iff]
  intro w _
  have hw : w = v0Equiv w 0 • e0 + v0Equiv w 1 • e1 + v0Equiv w 2 • e2 := by
    simpa [e0, e1, e2, v0Basis, v0Equiv] using (v0Equiv.symm_apply_apply w).symm
  rw [hw]
  exact U.add_mem (U.add_mem (U.smul_mem _ hall.1) (U.smul_mem _ hall.2.1))
    (U.smul_mem _ hall.2.2)

private lemma simple_V0_of {H : Type} [Group H] (φ : H →* A4) (hsurj : Function.Surjective φ) :
    Simple (V0_of H φ) := by
  apply Simple.mk
  intro Y f hf_mono
  constructor
  · intro hf_iso h0
    have h1 : inv f ≫ f = inv f ≫ 0 := congrArg (inv f ≫ ·) h0
    rw [IsIso.inv_hom_id, Limits.comp_zero] at h1
    have h2 : ((𝟙 (V0_of H φ) : V0_of H φ ⟶ V0_of H φ).hom.hom.hom e0) = e0 := rfl
    rw [h1] at h2
    exact e0_ne_zero h2.symm
  · intro hf_ne
    let flin : ↑Y.V.obj →ₗ[ℂ] V0Space := f.hom.hom.hom
    have hsurj_f : Function.Surjective flin := by
      have hne_lin : flin ≠ 0 := by
        intro h0
        apply hf_ne
        ext y
        exact LinearMap.congr_fun h0 y
      obtain ⟨y, hy⟩ : ∃ y, flin y ≠ 0 := by
        by_contra hc; push Not at hc; exact hne_lin (LinearMap.ext hc)
      have hinv_range : ∀ g : A4, ∀ v ∈ LinearMap.range flin, ρ0 g v ∈ LinearMap.range flin := by
        rintro g _ ⟨z, rfl⟩
        obtain ⟨h, rfl⟩ := hsurj g
        refine ⟨(Y.ρ h) z, ?_⟩
        have hc := f.comm h
        have hc_apply := LinearMap.congr_fun (congrArg (fun m : Y.V ⟶ (V0_of H φ).V => m.hom.hom) hc) z
        exact hc_apply
      have htop := span_e0_e1_e2 (LinearMap.range flin) hinv_range ⟨y, rfl⟩ hy
      intro w
      have hw : w ∈ LinearMap.range flin := by rw [htop]; trivial
      exact hw
    have hinj_f : Function.Injective flin := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      let K : Submodule ℂ ↑Y.V.obj := LinearMap.ker flin
      have hK_inv : ∀ h : H, ∀ z ∈ K, (Y.ρ h) z ∈ K := by
        intro h z hz
        rw [LinearMap.mem_ker] at hz ⊢
        have hc := f.comm h
        have hc_apply := LinearMap.congr_fun (congrArg (fun m : Y.V ⟶ (V0_of H φ).V => m.hom.hom) hc) z
        have hstep : flin ((Y.ρ h) z) = (ρ0 (φ h)) (flin z) := hc_apply
        change flin ((Y.ρ h) z) = 0
        rw [hstep, hz, map_zero]
      let ρK : Representation ℂ H K :=
        { toFun := fun h =>
            { toFun := fun z => ⟨(Y.ρ h) z.1, hK_inv h z.1 z.2⟩
              map_add' := fun a b => by ext; simp
              map_smul' := fun c a => by ext; simp }
          map_one' := by ext z; simp
          map_mul' := fun a b => by ext z; simp }
      let Krep : FDRep ℂ H := FDRep.of ρK
      let ι : Krep ⟶ Y :=
        { hom := FGModuleCat.ofHom K.subtype
          comm := fun h => by
            ext z
            change ((Y.ρ h) z.1) = (Y.ρ h) z.1
            rfl }
      have hιf : ι ≫ f = 0 := by
        ext z
        exact z.2
      have hι0 : ι = 0 := by
        rw [← Limits.zero_comp (f := f)] at hιf
        exact hf_mono.right_cancellation _ _ hιf
      have := congrArg (fun m : Krep ⟶ Y => m.hom.hom.hom ⟨y, hy⟩) hι0
      exact this
    let eqv : ↑Y.V.obj ≃ₗ[ℂ] V0Space := LinearEquiv.ofBijective flin ⟨hinj_f, hsurj_f⟩
    let inv_map : V0_of H φ ⟶ Y :=
      { hom := FGModuleCat.ofHom eqv.symm.toLinearMap
        comm := fun h => by
          ext w
          apply eqv.injective
          let w' : V0Space := w
          change eqv (eqv.symm (ρ0 (φ h) w')) = flin ((Y.ρ h) (eqv.symm w'))
          rw [eqv.apply_symm_apply]
          have hc := f.comm h
          have hc_apply := LinearMap.congr_fun
            (congrArg (fun m : Y.V ⟶ (V0_of H φ).V => m.hom.hom) hc) (eqv.symm w')
          have hstep : flin ((Y.ρ h) (eqv.symm w')) = ρ0 (φ h) (flin (eqv.symm w')) := hc_apply
          rw [hstep]
          change (ρ0 (φ h)) w' = (ρ0 (φ h)) (eqv (eqv.symm w'))
          rw [eqv.apply_symm_apply] }
    refine ⟨⟨inv_map, ?_, ?_⟩⟩
    · ext y; exact eqv.symm_apply_apply y
    · ext w; exact eqv.apply_symm_apply w

-- Character calculation via integer trace
private def e0z (x : Fin 4) : ℤ := if x = 0 ∨ x = 1 then 1 else -1
private def e1z (x : Fin 4) : ℤ := if x = 0 ∨ x = 2 then 1 else -1
private def e2z (x : Fin 4) : ℤ := if x = 0 ∨ x = 3 then 1 else -1

private def traceInt2 (σ : Equiv.Perm (Fin 4)) : ℤ :=
  (e0z (σ 0) + e0z (σ 1)) + (e1z (σ 0) + e1z (σ 2)) + (e2z (σ 0) + e2z (σ 3))

private def traceInt (σ : Equiv.Perm (Fin 4)) : ℤ :=
  if σ = 1 then 3 else if σ ^ 2 = 1 then -1 else 0

private lemma traceInt2_eq_A4 : ∀ g : A4, traceInt2 g⁻¹.1 = 2 * traceInt g.1 := by decide

private lemma V0_character_eq (g : A4) : V0.character g = (traceInt g.1 : ℂ) := by
  have htr : V0.character g = (LinearMap.trace ℂ V0Space) (ρ0 g) := rfl
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ v0Basis (ρ0 g), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fin.sum_univ_three]
  have hrepr : ∀ (k : Fin 3) (v : V0Space), v0Basis.repr v k = v0Equiv v k := fun k v => by
    simp [v0Basis, Module.Basis.map_repr, Pi.basisFun_repr]
  rw [hrepr, hrepr, hrepr]
  have h2 : (2 : ℂ) * (v0Equiv (ρ0 g e0) 0 + v0Equiv (ρ0 g e1) 1 + v0Equiv (ρ0 g e2) 2) =
      (traceInt2 g⁻¹.1 : ℂ) := by
    have he0 : ∀ x, e0.1 x = (e0z x : ℂ) := fun x => by fin_cases x <;> simp [e0_val, e0z]
    have he1 : ∀ x, e1.1 x = (e1z x : ℂ) := fun x => by fin_cases x <;> simp [e1_val, e1z]
    have he2 : ∀ x, e2.1 x = (e2z x : ℂ) := fun x => by fin_cases x <;> simp [e2_val, e2z]
    dsimp [ρ0, v0Equiv, traceInt2]
    push_cast
    rw [he0, he0, he1, he1, he2, he2]
    ring
  have hdec : (traceInt2 g⁻¹.1 : ℂ) = 2 * (traceInt g.1 : ℂ) := by
    exact_mod_cast traceInt2_eq_A4 g
  rw [hdec] at h2
  have h2' : (2 : ℂ) * (v0Equiv (ρ0 g (v0Basis 0)) 0 + v0Equiv (ρ0 g (v0Basis 1)) 1 +
      v0Equiv (ρ0 g (v0Basis 2)) 2) = 2 * (traceInt g.1 : ℂ) := h2
  exact mul_left_cancel₀ two_ne_zero h2'

private lemma sum_traceInt_cube_A4 : ∑ g : A4, (traceInt g.1) ^ 3 = 24 := by decide

private lemma mult_V0_V0_V0 :
    OMA.S_mo_328391.multiplicity V0.character (V0.character * V0.character) = (2 : ℕ) := by
  dsimp [OMA.S_mo_328391.multiplicity]
  have hsum : ∑ g : A4, V0.character g⁻¹ * (V0.character * V0.character) g = (24 : ℂ) := by
    have hterm : ∀ g : A4, V0.character g⁻¹ * (V0.character * V0.character) g =
        ((traceInt g.1) ^ 3 : ℤ) := by
      intro g
      have hinv : traceInt (g⁻¹.1) = traceInt g.1 := by
        have h : ∀ x : A4, traceInt (x⁻¹.1) = traceInt x.1 := by decide
        exact h g
      simp only [Pi.mul_apply, V0_character_eq, hinv]
      push_cast
      ring
    simp_rw [hterm, ← Int.cast_sum, sum_traceInt_cube_A4]
    norm_num
  dsimp only [Pi.mul_apply] at hsum
  rw [hsum, card_A4]
  norm_num

private lemma A4_central_comm :
    ∀ g : A4, g ≠ 1 →
      ∀ a ∈ Finset.univ.filter (fun x : A4 => x * g = g * x),
        ∀ b ∈ Finset.univ.filter (fun x : A4 => x * g = g * x), a * b = b * a := by decide

private lemma A4_central_bound :
    ∀ g : A4, g ≠ 1 →
      ∑ h ∈ Finset.univ.filter (fun x : A4 => x * g = g * x), |traceInt h.1| <
        2 * (Finset.univ.filter (fun x : A4 => x * g = g * x)).card := by decide

private lemma norm_char_eq_one_of_comm {H : Type} [Group H] [Fintype H]
    (hcomm : ∀ a b : H, a * b = b * a) (W : FDRep ℂ H) [Simple W] (h : H) :
    ‖W.character h‖ = 1 := by
  have h_id_ne : (𝟙 W : W ⟶ W) ≠ 0 := by
    intro h0
    have hiso : IsIso (𝟙 W : W ⟶ W) := inferInstance
    exact ((Simple.mono_isIso_iff_nonzero (𝟙 W)).mp hiso) h0
  obtain ⟨w, hw_ne⟩ : ∃ w : ↑W.V.obj, w ≠ 0 := by
    by_contra hc; push Not at hc
    apply h_id_ne
    ext x
    exact hc x
  have hfin : Module.finrank ℂ (W ⟶ W) = 1 :=
    CategoryTheory.finrank_endomorphism_simple_eq_one ℂ W
  obtain ⟨v0, hv0_ne, hv0_span⟩ := (finrank_eq_one_iff').mp hfin
  obtain ⟨c0, hc0⟩ := hv0_span (𝟙 W)
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    apply h_id_ne
    rw [← hc0, h0, zero_smul]
  have hscalar : ∀ k : H, ∃ c : ℂ, ∀ x : ↑W.V.obj, (W.ρ k) x = c • x := by
    intro k
    let φk : W ⟶ W :=
      { hom := FGModuleCat.ofHom (W.ρ k)
        comm := fun m => by
          ext x
          have hmk : m * k = k * m := hcomm m k
          have h1 : (W.ρ (m * k)) x = (W.ρ m) ((W.ρ k) x) := by rw [map_mul]; rfl
          have h2 : (W.ρ (k * m)) x = (W.ρ k) ((W.ρ m) x) := by rw [map_mul]; rfl
          change (W.ρ k) ((W.ρ m) x) = (W.ρ m) ((W.ρ k) x)
          rw [← h2, ← hmk, h1] }
    obtain ⟨ck, hck⟩ := hv0_span φk
    refine ⟨ck * c0⁻¹, fun x => ?_⟩
    have hφ : φk = (ck * c0⁻¹) • (𝟙 W : W ⟶ W) := by
      rw [← hck, ← hc0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0_ne, mul_one]
    have hx := congrArg (fun f : W ⟶ W => f.hom.hom.hom x) hφ
    exact hx
  choose c_of hc_of using hscalar
  let S : Submodule ℂ ↑W.V.obj := Submodule.span ℂ {w}
  have hS_inv : ∀ k : H, ∀ z ∈ S, (W.ρ k) z ∈ S := by
    intro k z hz
    rw [Submodule.mem_span_singleton] at hz ⊢
    obtain ⟨a, rfl⟩ := hz
    refine ⟨c_of k * a, ?_⟩
    rw [map_smul, hc_of k w, smul_smul, mul_comm]
  let ρS : Representation ℂ H S :=
    { toFun := fun k =>
        { toFun := fun z => ⟨(W.ρ k) z.1, hS_inv k z.1 z.2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun r a => by ext; simp }
      map_one' := by ext z; simp
      map_mul' := fun a b => by
        ext z
        change (W.ρ (a * b)) z.1 = (W.ρ a) ((W.ρ b) z.1)
        rw [map_mul]; rfl }
  let Srep : FDRep ℂ H := FDRep.of ρS
  let ι : Srep ⟶ W :=
    { hom := FGModuleCat.ofHom S.subtype
      comm := fun k => by
        ext z
        change ((W.ρ k) z.1) = (W.ρ k) z.1
        rfl }
  have hι_mono : Mono ι := by
    constructor
    intro Z a b hab
    ext z
    exact congrArg (fun f : Z ⟶ W => f.hom.hom.hom z) hab
  have hι_ne : ι ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Srep ⟶ W => f.hom.hom.hom ⟨w, Submodule.subset_span rfl⟩) h0
    exact hw_ne h1
  have hι_iso : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).mpr hι_ne
  let linIso : S ≃ₗ[ℂ] ↑W.V.obj :=
    { toFun := fun z => ι.hom.hom.hom z
      invFun := (inv ι).hom.hom.hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r a => map_smul _ r a
      left_inv := fun z => congrArg (fun f : Srep ⟶ Srep => f.hom.hom.hom z) (IsIso.hom_inv_id ι)
      right_inv := fun x => congrArg (fun f : W ⟶ W => f.hom.hom.hom x) (IsIso.inv_hom_id ι) }
  have hdim1 : Module.finrank ℂ ↑W.V.obj = 1 := by
    rw [← linIso.finrank_eq]
    exact finrank_span_singleton hw_ne
  have hch : W.character h = c_of h := by
    have heq : W.ρ h = c_of h • LinearMap.id := by
      ext x
      exact hc_of h x
    have htr : W.character h = (LinearMap.trace ℂ ↑W.V.obj) (c_of h • LinearMap.id) := by
      change (LinearMap.trace ℂ ↑W.V.obj) (W.ρ h) = _
      rw [heq]
    rw [htr, map_smul, LinearMap.trace_id, hdim1]
    simp
  have hpow : (c_of h) ^ Fintype.card H = 1 := by
    have hpow_map : (W.ρ h) ^ Fintype.card H = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have hw_pow : ((W.ρ h) ^ Fintype.card H) w = w := by
      rw [hpow_map]; rfl
    have h_iter : ∀ n : ℕ, ((W.ρ h) ^ n) w = (c_of h) ^ n • w := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change (W.ρ h) ((W.ρ h ^ n) w) = _
        rw [ih, map_smul, hc_of h w, smul_smul, mul_comm, ← pow_succ']
    rw [h_iter] at hw_pow
    exact smul_left_injective ℂ hw_ne (by simpa using hw_pow)
  have hnorm_pow : ‖W.character h‖ ^ Fintype.card H = 1 := by
    rw [hch, ← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328391.main) := by
  rintro ⟨hGrp, _⟩
  let χ : IrrChar A4 := ⟨V0.character, V0, simple_V0_of (MonoidHom.id A4) Function.surjective_id, rfl⟩
  obtain ⟨e⟩ := hGrp A4 χ 2 (by norm_num)
  let l := e ⟨(χ, χ), mult_V0_V0_V0⟩
  rcases l with ⟨⟨c, l2⟩, hl_eq⟩
  let g : A4 := representative c
  let H := ↥(central g)
  letI : Fintype H := centralFintype g
  obtain ⟨W, hW_simple, hW_char⟩ := l2.2
  have : Simple W := hW_simple
  by_cases hg : g = 1
  · have hsurj : Function.Surjective (central g).subtype := by
      intro a
      refine ⟨⟨a, ?_⟩, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, hg, one_mul, mul_one]
    let V0_top : FDRep ℂ H := V0_of H (central g).subtype
    have : Simple V0_top := simple_V0_of (central g).subtype hsurj
    have hcard_ne : (Nat.card H : ℂ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    letI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hcard_ne
    have horth := FDRep.char_orthonormal W V0_top
    have hsum_eq : ∑ h : H, W.character h⁻¹ * χ.val h.1 =
        ∑ h : H, W.character h * V0_top.character h⁻¹ := by
      refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
      simp only [Equiv.inv_apply, inv_inv]
      rfl
    have hval : centerEntry χ ⟨c, l2⟩ =
        (Nat.card H : ℂ)⁻¹ * ∑ h : H, W.character h * V0_top.character h⁻¹ := by
      dsimp [centerEntry, OMA.S_mo_328391.multiplicity]
      rw [← hW_char, hsum_eq, Nat.card_eq_fintype_card, mul_comm, div_eq_mul_inv]
    rw [hval, horth] at hl_eq
    split_ifs at hl_eq <;> norm_num at hl_eq
  · have hcomm : ∀ a b : H, a * b = b * a := by
      intro a b
      apply Subtype.ext
      have ha : a.1 * g = g * a.1 := ((Subgroup.mem_centralizer_iff.mp a.2) g rfl).symm
      have hb : b.1 * g = g * b.1 := ((Subgroup.mem_centralizer_iff.mp b.2) g rfl).symm
      exact A4_central_comm g hg a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        b.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hnorm_lt : ‖centerEntry χ ⟨c, l2⟩‖ < 2 := by
      dsimp [centerEntry, OMA.S_mo_328391.multiplicity]
      rw [← hW_char, norm_div, norm_natCast]
      have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [div_lt_iff₀ hcard_pos]
      calc
        ‖∑ h : H, W.character h⁻¹ * χ.val h.1‖ ≤
            ∑ h : H, ‖W.character h⁻¹ * χ.val h.1‖ := norm_sum_le _ _
        _ = ∑ h : H, ‖V0.character h.1‖ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [norm_mul, norm_char_eq_one_of_comm hcomm W h⁻¹, one_mul]
        _ = ∑ h : H, ((|traceInt h.1.1| : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [V0_character_eq]
          simp
        _ < 2 * (Fintype.card H : ℝ) := by
          let S : Finset A4 := Finset.univ.filter (fun x : A4 => x * g = g * x)
          have hcard_eq : Fintype.card H = S.card := by
            rw [← Fintype.card_coe S]
            refine Fintype.card_congr
              ⟨fun h => ⟨h.1, ?_⟩, fun x => ⟨x.1, ?_⟩, fun _ => rfl, fun _ => rfl⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
              exact ((Subgroup.mem_centralizer_iff.mp h.2) g rfl).symm
            · rw [Subgroup.mem_centralizer_iff]
              intro y hy
              rw [Set.mem_singleton_iff.mp hy]
              have hx := x.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
              exact hx.symm
          have hsum_eq : ∑ h : H, ((|traceInt h.1.1| : ℤ) : ℝ) =
              ((∑ x ∈ S, |traceInt x.1| : ℤ) : ℝ) := by
            push_cast
            refine Finset.sum_bij (fun (h : H) _ => h.1) ?_ ?_ ?_ ?_
            · intro h _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
              exact ((Subgroup.mem_centralizer_iff.mp h.2) g rfl).symm
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb
              refine ⟨⟨b, ?_⟩, Finset.mem_univ _, rfl⟩
              rw [Subgroup.mem_centralizer_iff]
              intro y hy
              rw [Set.mem_singleton_iff.mp hy]
              exact hb.symm
            · intro h _; rfl
          rw [hsum_eq, hcard_eq]
          exact_mod_cast A4_central_bound g hg
    rw [hl_eq] at hnorm_lt
    norm_num at hnorm_lt

end
