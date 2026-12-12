import OMAReductions.R_mo_475478_R1

-- Credit: @bigdegenenergy

open MvPolynomial

/-- Index the terms of `e₁ e_{d-1}` by the chosen variable and the missing
variable. The diagonal gives `d e_d`, and the off-diagonal gives the hook orbit. -/
theorem OMA.solution : OMA.R_mo_475478_R1.H1 := by
  classical
  intro d parts hd hs
  obtain ⟨i, j, hij, hparts⟩ := hs
  let S : Finset (Fin d) := Finset.univ
  have hS : S.card = d := by simp [S]
  let u (b : Fin d) : Fin d →₀ ℕ := ∑ k ∈ S.erase b, Finsupp.single k 1
  let v : Fin d →₀ ℕ := ∑ k ∈ S, Finsupp.single k 1
  let T (p : Fin d × Fin d) : MvPolynomial (Fin d) ℤ :=
    monomial (Finsupp.single p.1 1 + u p.2) 1
  have htop : esymm (Fin d) ℤ d = monomial v 1 := by
    rw [esymm_eq_sum_monomial]
    change (∑ s ∈ S.powersetCard d, monomial (∑ k ∈ s, Finsupp.single k 1) 1) = _
    have hs : S.powersetCard d = {S} := by simpa only [hS] using Finset.powersetCard_self S
    rw [hs, Finset.sum_singleton]
  have hnext : esymm (Fin d) ℤ (d - 1) = ∑ b ∈ S, monomial (u b) 1 := by
    rw [esymm_eq_sum_monomial]
    symm
    refine Finset.sum_bij (fun b _ => S.erase b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset _ _, (Finset.card_erase_of_mem hb).trans (congrArg (· - 1) hS)⟩
    · intro a ha b _ hab
      exact (Finset.erase_inj S ha).mp hab
    · intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hc : (S \ s).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hS, hcard]
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      have hbs : b ∈ S \ s := by rw [hb]; simp
      refine ⟨b, (Finset.mem_sdiff.mp hbs).1, ?_⟩
      rw [← Finset.sdiff_singleton_eq_erase, ← hb, Finset.sdiff_sdiff_eq_self hsub]
  have hprod : esymm (Fin d) ℤ 1 * esymm (Fin d) ℤ (d - 1) = ∑ p ∈ S ×ˢ S, T p := by
    rw [esymm_one, hnext, Finset.sum_product]
    change (∑ a ∈ S, X a) * (∑ b ∈ S, monomial (u b) 1) = _
    simp only [Finset.sum_mul, Finset.mul_sum, T, X, monomial_mul, mul_one]
    exact Finset.sum_comm
  have hdiag (b : Fin d) : T (b, b) = monomial v 1 := by
    have hh : Finsupp.single b 1 + u b = v :=
      Finset.add_sum_erase S (fun k => Finsupp.single k 1) (Finset.mem_univ b)
    change monomial (Finsupp.single b 1 + u b) 1 = _
    rw [hh]
  have hdiagSum : (∑ p ∈ S.diag, T p) = C (d : ℤ) * esymm (Fin d) ℤ d := by
    rw [Finset.sum_diag, htop]
    simp only [hdiag, Finset.sum_const, hS, map_natCast, nsmul_eq_mul]
  let F (p : Fin d × Fin d) (k : Fin d) : ℕ :=
    if k = p.1 then 2 else if k = p.2 then 0 else 1
  have hF (p : Fin d × Fin d) (hp : p ∈ S.offDiag) :
      T p = monomial (Finsupp.equivFunOnFinite.symm (F p)) 1 := by
    have hn := (Finset.mem_offDiag.mp hp).2.2
    have hexp : Finsupp.single p.1 1 + u p.2 = Finsupp.equivFunOnFinite.symm (F p) := by
      ext k
      have hu : u p.2 k = if k = p.2 then 0 else 1 := by
        by_cases hk : k = p.2 <;>
          simp [u, S, Finsupp.finsetSum_apply, Finsupp.single_apply, hk]
      rw [Finsupp.add_apply, hu]
      by_cases ha : k = p.1
      · simp [F, ha, hn]
      · simp [F, ha]
    exact congrArg (fun a => monomial a 1) hexp
  have hinj : Set.InjOn F (↑S.offDiag : Set (Fin d × Fin d)) := by
    intro a ha b hb hab
    have had : a.1 ≠ a.2 := (Finset.mem_offDiag.mp ha).2.2
    have hfirst : a.1 = b.1 := by
      by_contra hne
      have hh := congrFun hab a.1
      simp only [F, if_pos rfl, if_neg hne] at hh
      split at hh <;> omega
    have hsecond : a.2 = b.2 := by
      by_contra hne
      have hh := congrFun hab a.2
      have hne' : a.2 ≠ b.1 := hfirst ▸ had.symm
      simp [F, had.symm, hne', hne] at hh
    exact Prod.ext hfirst hsecond
  have himage : S.offDiag.image F =
      Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      let ρ : Equiv.Perm (Fin d) := Equiv.swap a i
      have hρ : ρ a = i := Equiv.swap_apply_left _ _
      have hρb : ρ b ≠ i := hρ ▸ ρ.injective.ne hab'.symm
      let σ : Equiv.Perm (Fin d) := ρ.trans (Equiv.swap (ρ b) j)
      have hσa : σ a = i := by
        change Equiv.swap (ρ b) j (ρ a) = i
        rw [hρ, Equiv.swap_apply_of_ne_of_ne hρb.symm hij]
      have hσb : σ b = j := Equiv.swap_apply_left _ _
      refine ⟨σ, funext fun k => ?_⟩
      have ha : σ k = i ↔ k = a := hσa ▸ σ.injective.eq_iff
      have hb : σ k = j ↔ k = b := hσb ▸ σ.injective.eq_iff
      simp only [Function.comp_apply, hparts, F, ha, hb]
    · rintro ⟨σ, rfl⟩
      have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
      refine ⟨(σ.symm i, σ.symm j), Finset.mem_offDiag.mpr ⟨by simp [S], by simp [S], hne⟩,
        funext fun k => ?_⟩
      simp only [F, Function.comp_apply, hparts, Equiv.eq_symm_apply]
  rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag S),
    hdiagSum, add_comm]
  congr 1
  rw [← himage, Finset.sum_image hinj]
  exact Finset.sum_congr rfl hF
