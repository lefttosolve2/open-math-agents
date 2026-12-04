import OMAStatements.S_arxiv_2211_00438

namespace OMA.X_arxiv_2211_00438
open OMA.S_arxiv_2211_00438

variable {G Q D : Type} [Group G] [Group Q] [Fintype Q]
    [AddCommGroup D] [DistribMulAction G D]

lemma eval_lemma (π : G →* Q) (φG : G →* G) (φ : D →+ D) (ψ : D →+ D)
    (h1 : Function.LeftInverse ψ φ) (h2 : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0)
    (r : Transversal π) (c : Q → D) (p : Q) :
    ψ ((r.val p)⁻¹ • ∑ q, r.val q • φ (c q)) = c p := by
  rw [Finset.smul_sum, map_sum, Finset.sum_eq_single p]
  · rw [smul_smul, inv_mul_cancel, one_smul, h1]
  · intro q _ hq
    rw [smul_smul]
    apply h2
    rw [map_mul, map_inv, r.prop.1, r.prop.1]
    intro h
    apply hq
    rw [inv_mul_eq_one] at h
    exact h.symm
  · intro h; exact absurd (Finset.mem_univ p) h

lemma single_sum [DecidableEq Q] (π : G →* Q) (r : Transversal π) (φ : D →+ D) (p : Q) (y : D) :
    ∑ q, r.val q • φ (Pi.single (M := fun _ => D) p y q) = r.val p • φ y := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ p) h

end OMA.X_arxiv_2211_00438

open OMA.S_arxiv_2211_00438 OMA.X_arxiv_2211_00438 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hker hφ hne hdec
  classical
  obtain ⟨r0⟩ := hne
  choose c hc huniq using fun x => hdec r0 x
  have hcadd : ∀ x y, c (x + y) = c x + c y := by
    intro x y
    apply (huniq (x + y) _ _).symm
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, hc]
  let ψ : D →+ D := AddMonoidHom.mk' (fun x => c x 1) (fun x y => by
    simp only [hcadd, Pi.add_apply])
  have hψ : ∀ x, ψ x = c x 1 := fun x => rfl
  have h1 : Function.LeftInverse ψ φ := by
    intro y
    rw [hψ]
    have := (huniq (φ y) (Pi.single 1 y) (by beta_reduce; rw [single_sum π, r0.prop.2, one_smul])).symm
    rw [this]; simp
  have h2 : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    obtain ⟨h', hh'⟩ := hker ((r0.val (π g))⁻¹ * g) (by
      rw [map_mul, map_inv, r0.prop.1, inv_mul_cancel])
    have := (huniq (g • φ x) (Pi.single (π g) (h' • x)) (by
      beta_reduce; rw [single_sum π, hφ, hh', smul_smul, mul_inv_cancel_left])).symm
    rw [hψ, this, Pi.single_apply, if_neg (Ne.symm hg)]
  refine ⟨ψ, ⟨h1, h2, ?_, ?_⟩, ?_⟩
  · intro r x
    obtain ⟨d, hd, -⟩ := hdec r x
    conv_rhs => rw [← hd]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← hd, eval_lemma π φG φ ψ h1 h2 r d q]
  · intro aG a hπ ha hφa x
    have hx : ψ x = c x 1 := rfl
    have hxs := hc x
    have e1 : a x = ∑ q, aG (r0.val q) • φ (a (c x q)) := by
      conv_lhs => rw [← hxs]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [ha, hφa]
    rw [e1, map_sum, Finset.sum_eq_single 1, hx, r0.prop.2, map_one, one_smul, h1]
    · intro q _ hq
      apply h2
      rw [Ne, hπ, r0.prop.1]
      exact hq
    · intro h; exact absurd (Finset.mem_univ 1) h
  · rintro ψ' ⟨h1', h2', -, -⟩
    ext x
    have e : ψ' x = c x 1 := by
      have := eval_lemma π φG φ ψ' h1' h2' r0 (c x) 1
      rwa [hc x, r0.prop.2, inv_one, one_smul] at this
    rw [e]; rfl
