import OMAStatements.S_mo_410321
import Mathlib.Tactic

namespace OMA.P_mo_410321

open OMA.S_mo_410321 Matrix

private lemma int_prod_ge_factor {d : ℕ} (f : Fin d → ℤ) (hf : ∀ i, 1 ≤ f i) (i : Fin d) :
    f i ≤ ∏ j : Fin d, f j := by
  have hmem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase Finset.univ f hmem]
  have hprod : 1 ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    have haux : ∀ s : Finset (Fin d), 1 ≤ ∏ j ∈ s, f j := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        have ha1 := hf a
        nlinarith
    exact haux _
  have hfi : 0 ≤ f i := le_trans (by norm_num) (hf i)
  nlinarith

lemma main_proof : type_of% @OMA.S_mo_410321.main := by
  intro d hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let x₀ : UnimodularLattice d := Quotient.mk (latticeSetoid d) 1
  let v₀ : Fin d → ℝ := fun i => if i = i0 then Real.sqrt 2 else 0
  let y₀ : UnimodularGrid d := Quotient.mk (gridSetoid d) (1, v₀)
  refine ⟨x₀, y₀, rfl, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h0 := congrFun hq i0
    change (if i0 = i0 then Real.sqrt 2 else 0) = ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec fun i => (q i : ℝ)) i0 at h0
    rw [if_pos rfl, Matrix.one_mulVec] at h0
    exact irrational_sqrt_two ⟨q i0, h0.symm⟩
  · let V : Set (SLReal d × (Fin d → ℝ)) :=
      {p | (∀ i : Fin d, (3 / 4 : ℝ) < p.1.1 i i) ∧
           (∏ i : Fin d, p.1.1 i i) < 2 ∧
           (1 / 4 : ℝ) < p.2 i1 ∧ p.2 i1 < 3 / 4}
    have hcoe_cont : Continuous (fun A : SLReal d => (A : Matrix (Fin d) (Fin d) ℝ)) :=
      continuous_induced_dom
    have hdiag_cont : ∀ i : Fin d, Continuous (fun p : SLReal d × (Fin d → ℝ) => p.1.1 i i) :=
      fun i => (continuous_apply i).comp ((continuous_apply i).comp (hcoe_cont.comp continuous_fst))
    have hV_open : IsOpen V := by
      have h1 : IsOpen {p : SLReal d × (Fin d → ℝ) | ∀ i : Fin d, (3 / 4 : ℝ) < p.1.1 i i} := by
        have heq : {p : SLReal d × (Fin d → ℝ) | ∀ i : Fin d, (3 / 4 : ℝ) < p.1.1 i i} =
            ⋂ i : Fin d, {p : SLReal d × (Fin d → ℝ) | (3 / 4 : ℝ) < p.1.1 i i} := by
          ext p; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hdiag_cont i)
      have h2 : IsOpen {p : SLReal d × (Fin d → ℝ) | (∏ i : Fin d, p.1.1 i i) < 2} :=
        isOpen_lt (continuous_finsetProd _ fun i _ => hdiag_cont i) continuous_const
      have h3 : IsOpen {p : SLReal d × (Fin d → ℝ) | (1 / 4 : ℝ) < p.2 i1} :=
        isOpen_lt continuous_const ((continuous_apply i1).comp continuous_snd)
      have h4 : IsOpen {p : SLReal d × (Fin d → ℝ) | p.2 i1 < (3 / 4 : ℝ)} :=
        isOpen_lt ((continuous_apply i1).comp continuous_snd) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    let U : Set (UnimodularGrid d) := Quotient.mk (gridSetoid d) '' V
    have hU_open : IsOpen U := by
      rw [isOpen_coinduced]
      have hpre : Quotient.mk (gridSetoid d) ⁻¹' U =
          ⋃ (γ : SLInt d) (m : Fin d → ℤ),
            (fun p : SLReal d × (Fin d → ℝ) =>
              (p.1 * castSL γ, p.2 + p.1.1.mulVec (fun i => (m i : ℝ)))) ⁻¹' V := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image, U, Set.mem_iUnion]
        constructor
        · rintro ⟨q, hqV, hqp⟩
          obtain ⟨γ, m, hg, hv⟩ := Quotient.exact hqp.symm
          refine ⟨γ, m, ?_⟩
          have hpair : (p.1 * castSL γ, p.2 + p.1.1.mulVec (fun i => (m i : ℝ))) = q :=
            Prod.ext hg.symm hv.symm
          rwa [hpair]
        · rintro ⟨γ, m, hpV⟩
          refine ⟨(p.1 * castSL γ, p.2 + p.1.1.mulVec (fun i => (m i : ℝ))), hpV, ?_⟩
          exact (Quotient.sound (s := gridSetoid d) ⟨γ, m, rfl, rfl⟩).symm
      change IsOpen (Quotient.mk (gridSetoid d) ⁻¹' U)
      rw [hpre]
      refine isOpen_iUnion fun γ => isOpen_iUnion fun m => hV_open.preimage ?_
      refine Continuous.prodMk (continuous_fst.mul continuous_const) ?_
      refine continuous_snd.add ?_
      refine continuous_pi fun i => ?_
      change Continuous fun p : SLReal d × (Fin d → ℝ) => ∑ j : Fin d, p.1.1 i j * (m j : ℝ)
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp ((continuous_apply i).comp
        (hcoe_cont.comp continuous_fst))).mul continuous_const
    let v₁ : Fin d → ℝ := fun i => if i = i1 then (1 / 2 : ℝ) else 0
    let z₁ : UnimodularGrid d := Quotient.mk (gridSetoid d) (1, v₁)
    have hz₁_fiber : z₁ ∈ proj ⁻¹' {x₀} := rfl
    have hz₁_U : z₁ ∈ U := by
      refine ⟨(1, v₁), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · intro i; simp; norm_num
      · simp
      · simp [v₁]; norm_num
      · simp [v₁]; norm_num
    intro hsub
    have hz₁_cl : z₁ ∈ closure (posDiagOrbit y₀) := hsub hz₁_fiber
    obtain ⟨z, hzU, hzorbit⟩ := mem_closure_iff.mp hz₁_cl U hU_open hz₁_U
    rcases hzU with ⟨⟨g, v⟩, ⟨hg_gt, hg_prod, hv_gt, hv_lt⟩, rfl⟩
    rcases hzorbit with ⟨a, ⟨lam, hlam_pos, hlam_eq⟩, ha_eq⟩
    have hrel : (gridSetoid d).r (a * 1, a.1.mulVec v₀) (g, v) := Quotient.exact ha_eq
    rcases hrel with ⟨γ, m, hg_eq, hv_eq⟩
    dsimp only at hg_eq hv_eq hg_gt hg_prod hv_gt hv_lt
    rw [mul_one] at hg_eq hv_eq
    have hg_diag : ∀ i : Fin d, g.1 i i = lam i * (γ.1 i i : ℝ) := by
      intro i
      rw [hg_eq]
      change (a.1 * (castSL γ).1) i i = lam i * (γ.1 i i : ℝ)
      rw [hlam_eq, Matrix.diagonal_mul]
      rfl
    have hγ_ge1 : ∀ i : Fin d, (1 : ℤ) ≤ γ.1 i i := by
      intro i
      have hpos : (0 : ℝ) < (γ.1 i i : ℝ) := by
        have h1 : (0 : ℝ) < lam i * (γ.1 i i : ℝ) := by
          rw [← hg_diag i]; linarith [hg_gt i]
        exact (mul_pos_iff_of_pos_left (hlam_pos i)).mp h1
      have hgt0 : (0 : ℤ) < γ.1 i i := by exact_mod_cast hpos
      omega
    have hlam_prod : (∏ i : Fin d, lam i) = 1 := by
      have hdet : a.1.det = 1 := a.2
      rw [hlam_eq, Matrix.det_diagonal] at hdet
      exact hdet
    have hγ_prod_lt : (∏ i : Fin d, γ.1 i i) < 2 := by
      have hreal : ((∏ i : Fin d, γ.1 i i : ℤ) : ℝ) < 2 := by
        calc ((∏ i : Fin d, γ.1 i i : ℤ) : ℝ)
            = ∏ i : Fin d, (γ.1 i i : ℝ) := by push_cast; rfl
          _ = (∏ i : Fin d, lam i) * (∏ i : Fin d, (γ.1 i i : ℝ)) := by rw [hlam_prod, one_mul]
          _ = ∏ i : Fin d, (lam i * (γ.1 i i : ℝ)) := by rw [← Finset.prod_mul_distrib]
          _ = ∏ i : Fin d, g.1 i i := by simp_rw [hg_diag]
          _ < 2 := hg_prod
      exact_mod_cast hreal
    have hγ11 : γ.1 i1 i1 = 1 := by
      have hle := int_prod_ge_factor (fun i => γ.1 i i) hγ_ge1 i1
      have hge := hγ_ge1 i1
      omega
    have hlam1 : lam i1 = g.1 i1 i1 := by
      rw [hg_diag i1, hγ11]; simp
    have hv1 : v i1 = g.1 i1 i1 * (m i1 : ℝ) := by
      rw [hv_eq]
      change (a.1.mulVec v₀) i1 + (a.1.mulVec (fun i => (m i : ℝ))) i1 = g.1 i1 i1 * (m i1 : ℝ)
      rw [hlam_eq, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, hlam1]
      simp [v₀, hi10]
    have hg1_gt : (3 / 4 : ℝ) < g.1 i1 i1 := hg_gt i1
    rw [hv1] at hv_gt hv_lt
    by_cases hm : (1 : ℤ) ≤ m i1
    · have hm_r : (1 : ℝ) ≤ (m i1 : ℝ) := by exact_mod_cast hm
      nlinarith
    · have hm_le : m i1 ≤ 0 := by omega
      have hm_r : (m i1 : ℝ) ≤ 0 := by exact_mod_cast hm_le
      nlinarith

end OMA.P_mo_410321

theorem OMA.solution : type_of% @OMA.S_mo_410321.main :=
  OMA.P_mo_410321.main_proof
