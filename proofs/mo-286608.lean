import OMAStatements.S_mo_286608

open Matrix WithLp OMA.S_mo_286608
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  let V := Fin (n+1) → ℂ
  let Eig (v : V) := A *ᵥ v = (t:ℂ) • v
  have hscale (v : V) (h : Eig v) (c : ℂ) : Eig (c • v) := by
    change A *ᵥ (c • v) = (t:ℂ) • (c • v)
    rw [mulVec_smul, show A *ᵥ v = (t:ℂ) • v from h, smul_comm]
  have hsub (v w : V) (hv : Eig v) (hw : Eig w) : Eig (v-w) := by
    change A *ᵥ (v-w) = (t:ℂ) • (v-w)
    rw [mulVec_sub, show A *ᵥ v = (t:ℂ) • v from hv,
      show A *ᵥ w = (t:ℂ) • w from hw, smul_sub]
  have hadd (v w : V) (hv : Eig v) (hw : Eig w) : Eig (v+w) := by
    change A *ᵥ (v+w) = (t:ℂ) • (v+w)
    rw [mulVec_add, show A *ᵥ v = (t:ℂ) • v from hv,
      show A *ᵥ w = (t:ℂ) • w from hw, smul_add]
  have hunit (v : V) (h : Eig v) (h0 : v 0 ≠ 0) :
      Eig ((v 0)⁻¹ • v) ∧ ((v 0)⁻¹ • v) 0 = 1 :=
    ⟨hscale v h _, inv_mul_cancel₀ h0⟩
  have hex : ∃ v : V, v ≠ 0 ∧ Eig v := by
    have hr : t ∈ Set.range hA.eigenvalues := ht.elim (fun h => h.1) (fun h => h.1)
    obtain ⟨i,hi⟩ := hr
    refine ⟨⇑(hA.eigenvectorBasis i),
      (ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩
    change A *ᵥ ⇑(hA.eigenvectorBasis i) = (t:ℂ) • ⇑(hA.eigenvectorBasis i)
    rw [← hi]
    exact hA.mulVec_eigenvectorBasis i
  constructor
  · intro hflat
    have hnon (v : V) (hv : v ≠ 0) (he : Eig v) : v 0 ≠ 0 := by
      intro hz
      apply hv
      funext i
      exact norm_eq_zero.mp ((hflat v hv he i 0).trans (by simp [hz]))
    obtain ⟨v,hv,he⟩ := hex
    let w : V := (v 0)⁻¹ • v
    have ⟨hwEig,hw0⟩ := hunit v he (hnon v hv he)
    change w 0 = 1 at hw0
    have hw : w ≠ 0 := by
      intro ez
      rw [ez] at hw0
      exact zero_ne_one hw0
    refine ⟨w, hwEig, hw0, ?_, ?_⟩
    · intro i
      rw [hflat w hw hwEig i 0, hw0, norm_one]
    · intro u hu hu0
      by_contra hn
      have hp : u-w ≠ 0 := sub_ne_zero.mpr hn
      have hs := hnon (u-w) hp (hsub u w hu hwEig)
      apply hs
      change u 0 - w 0 = 0
      rw [hu0, hw0, sub_self]
  · rintro ⟨v,hv,hv0,hnorm,hu⟩ w hw he
    have hw0 : w 0 ≠ 0 := by
      intro hz
      have heq : v+w = v := hu (v+w) (hadd v w hv he) (by change v 0 + w 0 = 1; rw [hv0,hz,add_zero])
      exact hw (add_left_cancel (heq.trans (add_zero v).symm))
    have ⟨hwe,hw1⟩ := hunit w he hw0
    have heq := hu ((w 0)⁻¹ • w) hwe hw1
    have hrep : w = w 0 • v := by
      rw [← heq, smul_smul, mul_inv_cancel₀ hw0, one_smul]
    intro i j
    calc
      ‖w i‖ = ‖w 0 * v i‖ := congrArg norm (congrFun hrep i)
      _ = ‖w 0 * v j‖ := by rw [norm_mul, norm_mul, hnorm i, hnorm j]
      _ = ‖w j‖ := congrArg norm (congrFun hrep j).symm
