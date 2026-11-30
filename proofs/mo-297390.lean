import OMAStatements.S_mo_297390
import Mathlib

namespace OMA.S_mo_297390

private abbrev L := LaurentSeries ℚ

private lemma mem_valRing_iff_nonneg (x : L) :
    (x = 0 ∨ 0 ≤ x.order) ↔ ∀ i : ℤ, i < 0 → x.coeff i = 0 := by
  constructor
  · rintro (rfl | hord) i hi
    · simp
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      by_contra hlt
      push_neg at hlt
      have h0 : x.coeff x.order = 0 := h x.order hlt
      exact hx ((HahnSeries.coeff_order_eq_zero).mp h0)

private def valSubring : Subring L where
  carrier := {x : L | ∀ i : ℤ, i < 0 → x.coeff i = 0}
  mul_mem' {x y} hx hy i hi := by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have hi0 : 0 ≤ ij.1 := by
      by_contra hlt; push Not at hlt
      exact hij.1 (hx ij.1 hlt)
    have hj0 : 0 ≤ ij.2 := by
      by_contra hlt; push Not at hlt
      exact hij.2.1 (hy ij.2 hlt)
    omega
  one_mem' i hi := by
    have : i ≠ 0 := ne_of_lt hi
    simp [HahnSeries.coeff_one, this]
  add_mem' {x y} hx hy i hi := by
    simp [hx i hi, hy i hi]
  zero_mem' i _ := by simp
  neg_mem' {x} hx i hi := by simp [hx i hi]

private def resHom : valSubring →+* ℚ where
  toFun x := x.1.coeff 0
  map_one' := by simp
  map_mul' x y := by
    change (x.1 * y.1).coeff 0 = x.1.coeff 0 * y.1.coeff 0
    rw [HahnSeries.coeff_mul]
    by_cases h0 : x.1.coeff 0 = 0 ∨ y.1.coeff 0 = 0
    · have hemp : Finset.antidiagonal x.1.isPWO_support y.1.isPWO_support 0 = ∅ := by
        ext ij
        simp only [Finset.notMem_empty, iff_false]
        intro hij
        rw [Finset.mem_antidiagonal] at hij
        have hi0 : 0 ≤ ij.1 := by
          by_contra hlt; push Not at hlt
          exact hij.1 (x.2 ij.1 hlt)
        have hj0 : 0 ≤ ij.2 := by
          by_contra hlt; push Not at hlt
          exact hij.2.1 (y.2 ij.2 hlt)
        have h1 : ij.1 = 0 := by omega
        have h2 : ij.2 = 0 := by omega
        rw [h1] at hij; rw [h2] at hij
        rcases h0 with hx0 | hy0
        · exact hij.1 hx0
        · exact hij.2.1 hy0
      rw [hemp, Finset.sum_empty]
      rcases h0 with hx0 | hy0
      · simp [hx0]
      · simp [hy0]
    · push Not at h0
      have hsing : Finset.antidiagonal x.1.isPWO_support y.1.isPWO_support 0 = {(0, 0)} := by
        ext ij
        simp only [Finset.mem_singleton, Finset.mem_antidiagonal, HahnSeries.mem_support,
          Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2, hsum⟩
          have hi0 : 0 ≤ ij.1 := by
            by_contra hlt; push Not at hlt
            exact h1 (x.2 ij.1 hlt)
          have hj0 : 0 ≤ ij.2 := by
            by_contra hlt; push Not at hlt
            exact h2 (y.2 ij.2 hlt)
          omega
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
          exact ⟨h0.1, h0.2, by simp⟩
      rw [hsing, Finset.sum_singleton]
  map_zero' := by simp
  map_add' x y := by simp

private noncomputable def dvLaurent : DVData L ℚ where
  v u := (u : L).order
  v_one := by simp
  v_mul a b := HahnSeries.order_mul a.ne_zero b.ne_zero
  v_surj n := ⟨Units.mk0 (HahnSeries.single n (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero),
    by simp [HahnSeries.order_single one_ne_zero]⟩
  v_add a b hab := HahnSeries.min_order_le_order_add hab
  valRing := valSubring
  mem_valRing x := by
    change (∀ i : ℤ, i < 0 → x.coeff i = 0) ↔ _
    rw [← mem_valRing_iff_nonneg]
    constructor
    · rintro (rfl | hord)
      · exact Or.inl rfl
      · by_cases hx : x = 0
        · exact Or.inl hx
        · exact Or.inr ⟨hx, by simpa using hord⟩
    · rintro (rfl | ⟨hx, hord⟩)
      · exact Or.inl rfl
      · exact Or.inr (by simpa using hord)
  res := resHom
  res_surj q := ⟨⟨HahnSeries.single (0 : ℤ) q, fun i hi => by
      have : i ≠ 0 := ne_of_lt hi
      exact HahnSeries.coeff_single_of_ne this⟩,
    by simp [resHom]⟩
  res_eq_zero x := by
    change x.1.coeff 0 = 0 ↔ x.1 = 0 ∨ ∃ hx : x.1 ≠ 0, 0 < (Units.mk0 x.1 hx : L).order
    constructor
    · intro h0
      by_cases hx : x.1 = 0
      · exact Or.inl hx
      · refine Or.inr ⟨hx, ?_⟩
        have hge : 0 ≤ x.1.order := by
          rcases (mem_valRing_iff_nonneg x.1).mpr x.2 with h | h
          · exact absurd h hx
          · exact h
        have hne : x.1.order ≠ 0 := by
          intro heq
          have : x.1.coeff x.1.order = 0 := by simpa [heq] using h0
          exact hx (HahnSeries.coeff_order_eq_zero.mp this)
        exact lt_of_le_of_ne (by simpa using hge) (Ne.symm (by simpa using hne))
    · rintro (hx0 | ⟨hx, hpos⟩)
      · simp [hx0]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hpos)

private def mul2Hom : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

private lemma mul2_inj : Function.Injective mul2Hom := by
  intro a b h
  change 2 * a = 2 * b at h
  omega

private lemma mul2_le : ∀ a b : ℤ, mul2Hom a ≤ mul2Hom b ↔ a ≤ b := by
  intro a b
  change 2 * a ≤ 2 * b ↔ a ≤ b
  omega

private def mul2Emb : ℤ ↪o ℤ :=
  ⟨⟨mul2Hom, mul2_inj⟩, mul2_le _ _⟩

private noncomputable def phiRingHom : L →+* L :=
  HahnSeries.embDomainRingHom mul2Hom mul2_inj mul2_le

private noncomputable def phiDVHom : DVHom dvLaurent dvLaurent where
  toRingHom := phiRingHom
  maps_valRing x hx := by
    intro i hi
    change (HahnSeries.embDomain mul2Emb x).coeff i = 0
    by_cases hmem : i ∈ Set.range mul2Emb
    · rcases hmem with ⟨k, rfl⟩
      have hk : k < 0 := by
        change 2 * k < 0 at hi
        omega
      rw [HahnSeries.embDomain_coeff]
      exact hx k hk
    · exact HahnSeries.embDomain_of_notMem_range hmem
  resRingHom := RingHom.id ℚ
  res_comm x := by
    change x.1.coeff 0 = (HahnSeries.embDomain mul2Emb x.1).coeff 0
    have h0 : (0 : ℤ) = mul2Emb 0 := by simp [mul2Emb, mul2Hom]
    conv_rhs => rw [h0]
    exact (HahnSeries.embDomain_coeff).symm

private noncomputable def mapHi : MilnorK 1 L →+ MilnorK 1 L :=
  QuotientAddGroup.lift (MilnorRel 1 L)
    (FreeAbelianGroup.lift fun x : Fin 1 → Lˣ =>
      milnorSymbol (fun i => Units.map phiRingHom.toMonoidHom (x i)))
    (by
      intro g hg
      refine AddSubgroup.closure_induction (p := fun g _ =>
        FreeAbelianGroup.lift (fun x : Fin 1 → Lˣ =>
          milnorSymbol (fun i => Units.map phiRingHom.toMonoidHom (x i))) g = 0)
        ?_ ?_ ?_ ?_ hg
      · rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, _, _⟩)
        · simp only [map_sub, FreeAbelianGroup.lift_apply_of]
          have hrel : FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom a * Units.map phiRingHom.toMonoidHom b)) -
              FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom a)) -
              FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom b)) ∈ MilnorRel 1 L :=
            AddSubgroup.subset_closure (Or.inl ⟨fun k => Units.map phiRingHom.toMonoidHom (x k),
              i, Units.map phiRingHom.toMonoidHom a, Units.map phiRingHom.toMonoidHom b, rfl⟩)
          have hq : QuotientAddGroup.mk
              (FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom a * Units.map phiRingHom.toMonoidHom b)) -
              FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom a)) -
              FreeAbelianGroup.of
                (Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                  (Units.map phiRingHom.toMonoidHom b))) = (0 : MilnorK 1 L) :=
            (QuotientAddGroup.eq_zero_iff _).mpr hrel
          have hu : ∀ u : Lˣ,
              (fun k => Units.map phiRingHom.toMonoidHom (Function.update x i u k)) =
              Function.update (fun k => Units.map phiRingHom.toMonoidHom (x k)) i
                (Units.map phiRingHom.toMonoidHom u) := by
            intro u; ext k; by_cases hk : k = i <;> simp [hk]
          rw [hu (a * b), hu a, hu b, map_mul]
          simpa [milnorSymbol] using hq
        · exact False.elim (hij (Subsingleton.elim i j))
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro x _ hx; rw [map_neg, hx, neg_zero])

private noncomputable def bdL : MilnorK 1 L →+ MilnorK 0 ℚ :=
  QuotientAddGroup.lift (MilnorRel 1 L)
    (FreeAbelianGroup.lift fun x : Fin 1 → Lˣ =>
      dvLaurent.v (x 0) • milnorSymbol (n := 0) (F := ℚ) Fin.elim0)
    (by
      intro g hg
      refine AddSubgroup.closure_induction (p := fun g _ =>
        FreeAbelianGroup.lift (fun x : Fin 1 → Lˣ =>
          dvLaurent.v (x 0) • milnorSymbol (n := 0) (F := ℚ) Fin.elim0) g = 0)
        ?_ ?_ ?_ ?_ hg
      · rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, _, _⟩)
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp only [map_sub, FreeAbelianGroup.lift_apply_of, Function.update_self,
            dvLaurent.v_mul, add_zsmul]
          abel
        · exact False.elim (hij (Subsingleton.elim i j))
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro x _ hx; rw [map_neg, hx, neg_zero])

private noncomputable def eval0 : MilnorK 0 ℚ →+ ℤ :=
  QuotientAddGroup.lift (MilnorRel 0 ℚ)
    (FreeAbelianGroup.lift fun _ : Fin 0 → ℚˣ => (1 : ℤ))
    (by
      intro g hg
      refine AddSubgroup.closure_induction (p := fun g _ =>
        FreeAbelianGroup.lift (fun _ : Fin 0 → ℚˣ => (1 : ℤ)) g = 0)
        ?_ ?_ ?_ ?_ hg
      · rintro g (⟨_, i, _, _, _⟩ | ⟨_, i, _, _, _, _⟩) <;> exact Fin.elim0 i
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro x _ hx; rw [map_neg, hx, neg_zero])

private lemma mapHi_symbol (x : Fin 1 → Lˣ) :
    mapHi (milnorSymbol x) = milnorSymbol (fun i => Units.map phiRingHom.toMonoidHom (x i)) := by
  simp [mapHi, milnorSymbol]

private lemma bdL_symbol (x : Fin 1 → Lˣ) :
    bdL (milnorSymbol x) = dvLaurent.v (x 0) • milnorSymbol (n := 0) (F := ℚ) Fin.elim0 := by
  simp [bdL, milnorSymbol]

private lemma eval0_symbol (x : Fin 0 → ℚˣ) : eval0 (milnorSymbol x) = 1 := by
  change (FreeAbelianGroup.lift fun _ : Fin 0 → ℚˣ => (1 : ℤ)) (FreeAbelianGroup.of x) = 1
  exact FreeAbelianGroup.lift_apply_of _ x

end OMA.S_mo_297390

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297390.main) := by
  intro hmain
  have hmapHi : OMA.S_mo_297390.IsMilnorMap OMA.S_mo_297390.phiDVHom.toRingHom
      OMA.S_mo_297390.mapHi := OMA.S_mo_297390.mapHi_symbol
  have hmapLo : OMA.S_mo_297390.IsMilnorMap OMA.S_mo_297390.phiDVHom.resRingHom
      (AddMonoidHom.id (OMA.S_mo_297390.MilnorK 0 ℚ)) := by
    intro x
    have hx : (fun i : Fin 0 => Units.map OMA.S_mo_297390.phiDVHom.resRingHom.toMonoidHom (x i)) = x := by
      ext i; exact Fin.elim0 i
    rw [AddMonoidHom.id_apply, hx]
  have hbd : OMA.S_mo_297390.IsMilnorBoundary 0 OMA.S_mo_297390.dvLaurent OMA.S_mo_297390.bdL := by
    constructor
    · intro π hπ u _
      rw [OMA.S_mo_297390.bdL_symbol]
      simp only [Fin.cons_zero, hπ, one_zsmul]
      congr 1
      ext i; exact Fin.elim0 i
    · intro u hu
      rw [OMA.S_mo_297390.bdL_symbol, hu 0, zero_zsmul]
  have heq := hmain 0 OMA.S_mo_297390.L ℚ OMA.S_mo_297390.dvLaurent
    OMA.S_mo_297390.L ℚ OMA.S_mo_297390.dvLaurent
    OMA.S_mo_297390.phiDVHom OMA.S_mo_297390.mapHi
    (AddMonoidHom.id _) OMA.S_mo_297390.bdL OMA.S_mo_297390.bdL
    hmapHi hmapLo hbd hbd
  let π : OMA.S_mo_297390.Lˣ :=
    Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero)
  have hval := congrArg (fun f => OMA.S_mo_297390.eval0 (f (OMA.S_mo_297390.milnorSymbol ![π]))) heq
  have hlhs : OMA.S_mo_297390.eval0
      ((OMA.S_mo_297390.bdL.comp OMA.S_mo_297390.mapHi) (OMA.S_mo_297390.milnorSymbol ![π])) = 2 := by
    rw [AddMonoidHom.comp_apply, OMA.S_mo_297390.mapHi_symbol, OMA.S_mo_297390.bdL_symbol,
      map_zsmul, OMA.S_mo_297390.eval0_symbol]
    have hphiπ : OMA.S_mo_297390.phiRingHom (π : OMA.S_mo_297390.L) =
        HahnSeries.single (2 : ℤ) (1 : ℚ) := by
      ext k
      change (HahnSeries.embDomain OMA.S_mo_297390.mul2Emb
        (HahnSeries.single (1 : ℤ) (1 : ℚ))).coeff k = _
      by_cases hk : k = 2
      · subst hk
        have h2 : (2 : ℤ) = OMA.S_mo_297390.mul2Emb 1 := rfl
        conv_lhs => rw [h2]
        rw [HahnSeries.embDomain_coeff]
        simp
      · rw [HahnSeries.coeff_single_of_ne hk]
        by_cases hmem : k ∈ Set.range OMA.S_mo_297390.mul2Emb
        · rcases hmem with ⟨m, rfl⟩
          have hm : m ≠ 1 := by
            change 2 * m ≠ 2 at hk
            omega
          rw [HahnSeries.embDomain_coeff, HahnSeries.coeff_single_of_ne hm]
        · exact HahnSeries.embDomain_of_notMem_range hmem
    have hv2 : OMA.S_mo_297390.dvLaurent.v
        (Units.map OMA.S_mo_297390.phiRingHom.toMonoidHom (![π] 0)) = 2 := by
      change (OMA.S_mo_297390.phiRingHom (π : OMA.S_mo_297390.L)).order = 2
      rw [hphiπ, HahnSeries.order_single one_ne_zero]
    rw [hv2]
    rfl
  have hrhs : OMA.S_mo_297390.eval0
      (((AddMonoidHom.id _).comp OMA.S_mo_297390.bdL) (OMA.S_mo_297390.milnorSymbol ![π])) = 1 := by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, OMA.S_mo_297390.bdL_symbol,
      map_zsmul, OMA.S_mo_297390.eval0_symbol]
    have hv1 : OMA.S_mo_297390.dvLaurent.v (![π] 0) = 1 := by
      change (HahnSeries.single (1 : ℤ) (1 : ℚ)).order = 1
      exact HahnSeries.order_single one_ne_zero
    rw [hv1]
    rfl
  rw [hlhs, hrhs] at hval
  omega
