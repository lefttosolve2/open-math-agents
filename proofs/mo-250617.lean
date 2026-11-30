import OMAStatements.S_mo_250617

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_250617_proof

open Equiv Equiv.Perm

private def sameCycleSetoid {α : Type*} (π : Perm α) : Setoid α where
  r := π.SameCycle
  iseqv := ⟨SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private lemma invariant_of_sameCycle {α β : Type*} {π : Perm α} {g : α → β}
    (hg : ∀ x, g (π x) = g x) {x y : α} (h : π.SameCycle x y) : g x = g y := by
  obtain ⟨m, rfl⟩ := h
  have hmain : ∀ m : ℤ, ∀ z : α, g ((π ^ m) z) = g z := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih (π z), hg]
    | pred n ih =>
      intro z
      have hinv : ∀ w, g (π⁻¹ w) = g w := fun w => by
        have := hg (π⁻¹ w)
        simpa using this.symm
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih (π⁻¹ z), hinv]
  exact (hmain m x).symm

private lemma zpow_eq_of_apply_eq {α : Type*} {π : Perm α} {x : α} (hx : π x = x) (m : ℤ) :
    (π ^ m) x = x := by
  induction m with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
  | pred n ih =>
    have hinv : π⁻¹ x = x := by
      have h1 : π⁻¹ (π x) = π⁻¹ x := congrArg (fun z => π⁻¹ z) hx
      simpa using h1.symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma sameCycle_apply_self {α : Type*} (π : Perm α) (x : α) :
    π.SameCycle x (π x) :=
  ⟨1, by simp⟩

private lemma cyc_eq_card_quotient {k : ℕ} (π : Perm (Fin k)) :
    OMA.S_mo_250617.cyc π =
      @Fintype.card (Quotient (sameCycleSetoid π)) (Fintype.ofFinite _) := by
  classical
  let _ : Fintype (Quotient (sameCycleSetoid π)) := Fintype.ofFinite _
  have hcard : OMA.S_mo_250617.cyc π =
      Fintype.card ({c // c ∈ π.cycleFactorsFinset} ⊕ {x : Fin k // π x = x}) := by
    unfold OMA.S_mo_250617.cyc
    rw [Equiv.Perm.cycleType_def, Multiset.card_map, ← Finset.card_def,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype]
  rw [hcard]
  refine Fintype.card_congr ?_
  let toFun : ({c // c ∈ π.cycleFactorsFinset} ⊕ {x : Fin k // π x = x}) →
      Quotient (sameCycleSetoid π) := fun s =>
    match s with
    | Sum.inl ⟨c, hc⟩ => ⟦(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose⟧
    | Sum.inr ⟨x, _⟩ => ⟦x⟧
  let invFun : Quotient (sameCycleSetoid π) →
      ({c // c ∈ π.cycleFactorsFinset} ⊕ {x : Fin k // π x = x}) :=
    Quotient.lift
      (fun x : Fin k =>
        if h : π x = x then Sum.inr ⟨x, h⟩
        else Sum.inl ⟨π.cycleOf x,
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr h)⟩)
      (by
        intro x y hxy
        by_cases hx : π x = x
        · obtain ⟨m, rfl⟩ := hxy
          have hxm : (π ^ m) x = x := zpow_eq_of_apply_eq hx m
          simp [hx, hxm]
        · have hy : π y ≠ y := fun hy => by
            obtain ⟨m, hmy⟩ := hxy.symm
            have : (π ^ m) y = y := zpow_eq_of_apply_eq hy m
            rw [this] at hmy
            exact hx (hmy ▸ hy)
          simp only [dif_neg hx, dif_neg hy, Sum.inl.injEq, Subtype.mk.injEq]
          exact hxy.cycleOf_eq)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
    · dsimp [toFun, invFun]
      have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      set x := hc'.1.choose
      have hcx : c x ≠ x := hc'.1.choose_spec.1
      have hπx : π x ≠ x := by
        rw [← hc'.2 x (Equiv.Perm.mem_support.mpr hcx)]
        exact hcx
      simp only [dif_neg hπx, Sum.inl.injEq, Subtype.mk.injEq]
      by_contra hne
      have hmem : π.cycleOf x ∈ π.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hπx)
      have hdisj := π.cycleFactorsFinset_pairwise_disjoint hmem hc hne
      rcases hdisj x with h1 | h2
      · rw [Equiv.Perm.cycleOf_apply_self] at h1
        exact hπx h1
      · exact hcx h2
    · simp [toFun, invFun, hx]
  · refine Quotient.ind fun x => ?_
    dsimp [toFun, invFun]
    by_cases hx : π x = x
    · simp [hx]
    · simp only [dif_neg hx]
      have hc : π.cycleOf x ∈ π.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)
      have hc' := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      set y := hc'.1.choose
      have hy : (π.cycleOf x) y ≠ y := hc'.1.choose_spec.1
      have hmem : y ∈ (π.cycleOf x).support := Equiv.Perm.mem_support.mpr hy
      have hsc : π.SameCycle x y := (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
      exact Quotient.sound hsc.symm

private lemma cyc_decomposeFin_zero {k : ℕ} (e : Perm (Fin k)) :
    OMA.S_mo_250617.cyc (Equiv.Perm.decomposeFin.symm (0, e)) = OMA.S_mo_250617.cyc e + 1 := by
  classical
  let f := Equiv.Perm.decomposeFin.symm (0, e)
  rw [cyc_eq_card_quotient f, cyc_eq_card_quotient e]
  let _ : Fintype (Quotient (sameCycleSetoid f)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (sameCycleSetoid e)) := Fintype.ofFinite _
  rw [← Fintype.card_option]
  refine Fintype.card_congr ?_
  have hf0 : f 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hfsucc : ∀ x : Fin k, f x.succ = (e x).succ := fun x => by
    simp [f, Equiv.Perm.decomposeFin_symm_apply_succ]
  let ψ : Fin (k + 1) → Option (Quotient (sameCycleSetoid e)) :=
    Fin.cases none (fun x => some ⟦x⟧)
  have hψ : ∀ z, ψ (f z) = ψ z := by
    refine Fin.cases ?_ ?_
    · simp [ψ, hf0]
    · intro x
      simp only [hfsucc, ψ, Fin.cases_succ, Option.some.injEq]
      exact Quotient.sound (sameCycle_apply_self e x).symm
  let toFun : Quotient (sameCycleSetoid f) → Option (Quotient (sameCycleSetoid e)) :=
    Quotient.lift ψ (fun _ _ h => invariant_of_sameCycle hψ h)
  let g0 : Fin k → Quotient (sameCycleSetoid f) := fun x => ⟦x.succ⟧
  have hg0 : ∀ x, g0 (e x) = g0 x := fun x => by
    change (⟦(e x).succ⟧ : Quotient (sameCycleSetoid f)) = ⟦x.succ⟧
    rw [← hfsucc x]
    exact Quotient.sound (sameCycle_apply_self f x.succ).symm
  let φ : Quotient (sameCycleSetoid e) → Quotient (sameCycleSetoid f) :=
    Quotient.lift g0 (fun _ _ h => invariant_of_sameCycle hg0 h)
  let invFun : Option (Quotient (sameCycleSetoid e)) → Quotient (sameCycleSetoid f) :=
    Option.elim' ⟦0⟧ φ
  refine ⟨toFun, invFun, ?_, ?_⟩
  · refine Quotient.ind (Fin.cases ?_ ?_)
    · rfl
    · intro x; rfl
  · rintro (_ | q)
    · rfl
    · refine Quotient.inductionOn q fun x => rfl

private lemma cyc_decomposeFin_succ {k : ℕ} (i : Fin k) (e : Perm (Fin k)) :
    OMA.S_mo_250617.cyc (Equiv.Perm.decomposeFin.symm (i.succ, e)) = OMA.S_mo_250617.cyc e := by
  classical
  let f := Equiv.Perm.decomposeFin.symm (i.succ, e)
  rw [cyc_eq_card_quotient f, cyc_eq_card_quotient e]
  let _ : Fintype (Quotient (sameCycleSetoid f)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (sameCycleSetoid e)) := Fintype.ofFinite _
  refine Fintype.card_congr ?_
  have hf0 : f 0 = i.succ := Equiv.Perm.decomposeFin_symm_apply_zero i.succ e
  have hfsucc : ∀ x : Fin k, f x.succ = Equiv.swap 0 i.succ (e x).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e i.succ
  let ψ : Fin (k + 1) → Quotient (sameCycleSetoid e) :=
    Fin.cases ⟦i⟧ (fun x => ⟦x⟧)
  have hψ : ∀ z, ψ (f z) = ψ z := by
    refine Fin.cases ?_ ?_
    · simp [ψ, hf0]
    · intro x
      rw [hfsucc]
      by_cases hxi : e x = i
      · rw [hxi, Equiv.swap_apply_right]
        simp only [ψ, Fin.cases_zero, Fin.cases_succ]
        rw [← hxi]
        exact Quotient.sound (sameCycle_apply_self e x).symm
      · have hne1 : (e x).succ ≠ 0 := Fin.succ_ne_zero _
        have hne2 : (e x).succ ≠ i.succ := fun h => hxi (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp only [ψ, Fin.cases_succ]
        exact Quotient.sound (sameCycle_apply_self e x).symm
  let toFun : Quotient (sameCycleSetoid f) → Quotient (sameCycleSetoid e) :=
    Quotient.lift ψ (fun _ _ h => invariant_of_sameCycle hψ h)
  let g1 : Fin k → Quotient (sameCycleSetoid f) := fun x => ⟦x.succ⟧
  have hg1 : ∀ x, g1 (e x) = g1 x := fun x => by
    change (⟦(e x).succ⟧ : Quotient (sameCycleSetoid f)) = ⟦x.succ⟧
    by_cases hxi : e x = i
    · have h1 : f x.succ = 0 := by rw [hfsucc, hxi, Equiv.swap_apply_right]
      have hsc1 : f.SameCycle x.succ 0 := h1 ▸ sameCycle_apply_self f x.succ
      have hsc2 : f.SameCycle 0 (e x).succ := by
        rw [hxi, ← hf0]
        exact sameCycle_apply_self f 0
      exact Quotient.sound (hsc1.trans hsc2).symm
    · have hne1 : (e x).succ ≠ 0 := Fin.succ_ne_zero _
      have hne2 : (e x).succ ≠ i.succ := fun h => hxi (Fin.succ_injective _ h)
      have h1 : f x.succ = (e x).succ := by
        rw [hfsucc, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [← h1]
      exact Quotient.sound (sameCycle_apply_self f x.succ).symm
  let invFun : Quotient (sameCycleSetoid e) → Quotient (sameCycleSetoid f) :=
    Quotient.lift g1 (fun _ _ h => invariant_of_sameCycle hg1 h)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · refine Quotient.ind (Fin.cases ?_ ?_)
    · change (⟦i.succ⟧ : Quotient (sameCycleSetoid f)) = ⟦0⟧
      rw [← hf0]
      exact Quotient.sound (sameCycle_apply_self f 0).symm
    · intro x; rfl
  · refine Quotient.ind fun x => rfl

private theorem sum_pow_cyc (k n : ℕ) :
    ∑ π : Perm (Fin k), n ^ OMA.S_mo_250617.cyc π = n.ascFactorial k := by
  induction k with
  | zero =>
    have h1 : OMA.S_mo_250617.cyc (1 : Perm (Fin 0)) = 0 := by
      simp [OMA.S_mo_250617.cyc]
    simp [Nat.ascFactorial_zero, h1]
  | succ k ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [cyc_decomposeFin_zero, cyc_decomposeFin_succ, pow_succ', ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih]
    rw [Nat.ascFactorial_succ, add_mul]

end OMA_mo_250617_proof

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k _ _ n
  rw [OMA_mo_250617_proof.sum_pow_cyc, ← Nat.add_descFactorial_eq_ascFactorial',
    Nat.descFactorial_eq_factorial_mul_choose]
