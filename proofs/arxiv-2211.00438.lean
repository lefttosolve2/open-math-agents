import OMAStatements.S_arxiv_2211_00438

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  classical
  intro G Q D _ _ _ _ _ π φG φ hker hφ hr hdecomp
  obtain ⟨r⟩ := hr
  let S : (Q → D) →+ D :=
    { toFun := fun c => ∑ q, r.val q • φ (c q)
      map_zero' := by simp
      map_add' := by
        intro c d
        simp [Pi.add_apply, smul_add, Finset.sum_add_distrib] }
  have hS : Function.Bijective S := by
    constructor
    · intro c d hcd
      obtain ⟨e, _, he⟩ := hdecomp r (S c)
      exact (he c rfl).trans (he d hcd.symm).symm
    · intro x
      obtain ⟨c, hc, _⟩ := hdecomp r x
      exact ⟨c, hc⟩
  let e := AddEquiv.ofBijective S hS
  let ψ : D →+ D :=
    { toFun := fun x => e.symm x 1
      map_zero' := by rw [map_zero]; rfl
      map_add' := by
        intro x y
        rw [map_add]
        rfl }
  have hψ (c : Q → D) : ψ (S c) = c 1 := by
    change e.symm (e c) 1 = c 1
    rw [e.symm_apply_apply]
  have hterm (q : Q) (z : D) : ψ (r.val q • φ z) = if q = 1 then z else 0 := by
    let c : Q → D := fun p => if p = q then z else 0
    have hc : S c = r.val q • φ z := by
      change (∑ p, r.val p • φ (c p)) = _
      rw [Finset.sum_eq_single q]
      · simp [c]
      · intro p _ hp
        simp [c, hp]
      · simp
    rw [← hc, hψ]
    simp [c, eq_comm]
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    simpa [r.property.2] using hterm 1 z
  have hzero (g : G) (z : D) (hg : π g ≠ 1) : ψ (g • φ z) = 0 := by
    let k := (r.val (π g))⁻¹ * g
    have hk : π k = 1 := by simp [k, r.property.1]
    obtain ⟨h, hh⟩ := hker k hk
    have hfactor : r.val (π g) * φG h = g := by
      rw [hh]
      simp [k]
    rw [← hfactor, mul_smul, ← hφ, hterm, if_neg hg]
  have hcoord (χ : D →+ D) (hχleft : Function.LeftInverse χ φ)
      (hχzero : ∀ g z, π g ≠ 1 → χ (g • φ z) = 0)
      (s : OMA.S_arxiv_2211_00438.Transversal π) (c : Q → D) (q : Q) :
      χ ((s.val q)⁻¹ • (∑ p, s.val p • φ (c p))) = c q := by
    rw [Finset.smul_sum, map_sum, Finset.sum_eq_single q]
    · rw [← mul_smul, inv_mul_cancel, one_smul, hχleft]
    · intro p _ hp
      rw [← mul_smul]
      apply hχzero
      simpa [s.property.1, inv_mul_eq_one] using hp.symm
    · simp
  have hunique (χ : D →+ D) (hχleft : Function.LeftInverse χ φ)
      (hχzero : ∀ g z, π g ≠ 1 → χ (g • φ z) = 0) : χ = ψ := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨c, hc, _⟩ := hdecomp r x
    simpa [hc, r.property.2] using
      (hcoord χ hχleft hχzero r c 1).trans (hcoord ψ hleft hzero r c 1).symm
  refine ⟨ψ, ⟨hleft, hzero, ?_, ?_⟩, ?_⟩
  · intro s x
    obtain ⟨c, hc, _⟩ := hdecomp s x
    calc
      _ = ∑ q, s.val q • φ (c q) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← hc, hcoord ψ hleft hzero]
      _ = x := hc
  · intro aG a hπ hact hcomm x
    let χ := a.symm.toAddMonoidHom.comp (ψ.comp a.toAddMonoidHom)
    have hχleft : Function.LeftInverse χ φ := by
      intro z
      change a.symm (ψ (a (φ z))) = z
      rw [hcomm, hleft, a.symm_apply_apply]
    have hχzero (g : G) (z : D) (hg : π g ≠ 1) : χ (g • φ z) = 0 := by
      change a.symm (ψ (a (g • φ z))) = 0
      rw [hact, hcomm, hzero (aG g) (a z) (fun h => hg ((hπ g).mp h)), map_zero]
    have h := DFunLike.congr_fun (hunique χ hχleft hχzero) x
    change a.symm (ψ (a x)) = ψ x at h
    simpa only [a.apply_symm_apply] using congrArg a h
  · intro χ hχ
    exact hunique χ hχ.1 hχ.2.1
