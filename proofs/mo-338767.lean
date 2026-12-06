import OMAStatements.S_mo_338767

open OMA.S_mo_338767
open scoped TensorProduct Classical

section YoungDiagrams

private lemma mem_leftDiagram_iff {m : ℕ} (hm : 0 < m) {i j : ℕ} :
    (i, j) ∈ leftDiagram m ↔ i < m ∧ ((i < m - 1 ∧ j < 2) ∨ (i = m - 1 ∧ j < 1)) := by
  simp only [leftDiagram, YoungDiagram.mem_ofRowLens, leftPartition, if_neg hm.ne']
  have hlen : (List.replicate (m - 1) 2 ++ [1]).length = m := by
    simp [List.length_append, List.length_replicate]
    omega
  constructor
  · rintro ⟨hi, hj⟩
    have him' : i < m := by omega
    refine ⟨him', ?_⟩
    by_cases him : i < m - 1
    · left
      refine ⟨him, ?_⟩
      rwa [List.getElem_append_left (by simpa [List.length_replicate] using him),
        List.getElem_replicate] at hj
    · right
      have him_eq : i = m - 1 := by omega
      refine ⟨him_eq, ?_⟩
      have hj' : j < (List.replicate (m - 1) 2 ++ [1])[m - 1]'(by omega) := by
        simpa [him_eq] using hj
      rw [List.getElem_append_right (by simp)] at hj'
      simpa [List.length_replicate] using hj'
  · rintro ⟨hi, ⟨him, hj⟩ | ⟨rfl, hj⟩⟩
    · refine ⟨by omega, ?_⟩
      rwa [List.getElem_append_left (by simpa [List.length_replicate] using him),
        List.getElem_replicate]
    · refine ⟨by omega, ?_⟩
      rw [List.getElem_append_right (by simp)]
      simpa [List.length_replicate] using hj

private lemma mem_rightDiagram_iff {m : ℕ} (hm : 0 < m) {i j : ℕ} :
    (i, j) ∈ rightDiagram m ↔ (i = 0 ∧ j < m) ∨ (i = 1 ∧ j < m - 1) := by
  simp only [rightDiagram, YoungDiagram.mem_ofRowLens, rightPartition]
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    simp only [hm1, ↓reduceIte, Nat.one_ne_zero, List.length_singleton, Nat.sub_self,
      Nat.not_lt_zero, and_false, or_false]
    constructor
    · rintro ⟨hi, hj⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hj
    · rintro ⟨rfl, hj⟩
      exact ⟨by omega, by simpa using hj⟩
  · simp only [hm1, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
    constructor
    · rintro ⟨hi, hj⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · left; exact ⟨rfl, by simpa using hj⟩
      · right; exact ⟨rfl, by simpa using hj⟩
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
      · exact ⟨by omega, by simpa using hj⟩
      · exact ⟨by omega, by simpa using hj⟩

private lemma leftDiagram_transpose {m : ℕ} (hm : 0 < m) :
    (leftDiagram m).transpose = rightDiagram m := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap,
    mem_leftDiagram_iff hm, mem_rightDiagram_iff hm]
  omega

private lemma leftDiagram_card {m : ℕ} (hm : 0 < m) :
    (leftDiagram m).card = 2 * m - 1 := by
  have hcard : (leftDiagram m).card = (rightDiagram m).card := by
    rw [← leftDiagram_transpose hm]
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      exact ⟨q.swap, by simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hq,
        Prod.swap_swap q⟩
  have hcells : (rightDiagram m).cells =
      ({0} ×ˢ Finset.range m) ∪ ({1} ×ˢ Finset.range (m - 1)) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_rightDiagram_iff hm, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  rw [hcard, YoungDiagram.card, hcells, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
    omega
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    omega

private lemma card_cells_leftDiagram {m : ℕ} (hm : 0 < m) :
    Fintype.card (leftDiagram m).cells = 2 * m - 1 :=
  (Fintype.card_coe _).trans (leftDiagram_card hm)

end YoungDiagrams

section YoungSymmetrizerAlgebra

private noncomputable def revGroupHom (G : Type*) [Group G] : G →* (MonoidAlgebra ℂ G)ᵐᵒᵖ where
  toFun g := MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : ℂ))
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' a b := by
    rw [mul_inv_rev, ← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, mul_one]

private noncomputable def revAlg (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp
    ((MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ G)ᵐᵒᵖ G (revGroupHom G)).toLinearMap)

private lemma revAlg_single (G : Type*) [Group G] (g : G) (c : ℂ) :
    revAlg G (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  simp [revAlg, revGroupHom, MonoidAlgebra.lift_single, MonoidAlgebra.smul_single]

private lemma revAlg_mul (G : Type*) [Group G] (x y : MonoidAlgebra ℂ G) :
    revAlg G (x * y) = revAlg G y * revAlg G x := by
  simp [revAlg, map_mul, MulOpposite.unop_mul]

private noncomputable def aAlg (μ : YoungDiagram) : MonoidAlgebra ℂ (Equiv.Perm μ.cells) :=
  ∑ p ∈ Finset.univ.filter (· ∈ rowStab μ), MonoidAlgebra.single p (1 : ℂ)

private noncomputable def bAlg (μ : YoungDiagram) : MonoidAlgebra ℂ (Equiv.Perm μ.cells) :=
  ∑ q ∈ Finset.univ.filter (· ∈ colStab μ),
    MonoidAlgebra.single q ((Equiv.Perm.sign q : ℤ) : ℂ)

private lemma revAlg_aAlg (μ : YoungDiagram) :
    revAlg (Equiv.Perm μ.cells) (aAlg μ) = aAlg μ := by
  unfold aAlg
  rw [map_sum]
  refine Finset.sum_bij (fun p _ => p⁻¹) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (rowStab μ).inv_mem hp
  · intro a _ b _ h
    exact inv_injective h
  · intro p hp
    refine ⟨p⁻¹, ?_, inv_inv p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (rowStab μ).inv_mem hp
  · intro p _
    exact revAlg_single _ p 1

private lemma revAlg_bAlg (μ : YoungDiagram) :
    revAlg (Equiv.Perm μ.cells) (bAlg μ) = bAlg μ := by
  unfold bAlg
  rw [map_sum]
  refine Finset.sum_bij (fun q _ => q⁻¹) ?_ ?_ ?_ ?_
  · intro q hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (colStab μ).inv_mem hp
  · intro a _ b _ h
    exact inv_injective h
  · intro q hp
    refine ⟨q⁻¹, ?_, inv_inv q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (colStab μ).inv_mem hp
  · intro q _
    rw [revAlg_single, Equiv.Perm.sign_inv]

private lemma aAlg_mul_single (μ : YoungDiagram) {p : Equiv.Perm μ.cells} (hp : p ∈ rowStab μ) :
    aAlg μ * MonoidAlgebra.single p (1 : ℂ) = aAlg μ := by
  unfold aAlg
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun p' _ => p' * p) ?_ ?_ ?_ ?_
  · intro p' hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
    exact (rowStab μ).mul_mem hp' hp
  · intro a _ b _ h
    exact mul_right_cancel h
  · intro r hr
    refine ⟨r * p⁻¹, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (rowStab μ).mul_mem hr ((rowStab μ).inv_mem hp)
  · intro p' _
    simp [MonoidAlgebra.single_mul_single]

private lemma single_mul_aAlg (μ : YoungDiagram) {p : Equiv.Perm μ.cells} (hp : p ∈ rowStab μ) :
    MonoidAlgebra.single p (1 : ℂ) * aAlg μ = aAlg μ := by
  unfold aAlg
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p' _ => p * p') ?_ ?_ ?_ ?_
  · intro p' hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
    exact (rowStab μ).mul_mem hp hp'
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨p⁻¹ * r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (rowStab μ).mul_mem ((rowStab μ).inv_mem hp) hr
  · intro p' _
    simp [MonoidAlgebra.single_mul_single]

private lemma bAlg_mul_single (μ : YoungDiagram) {q : Equiv.Perm μ.cells} (hq : q ∈ colStab μ) :
    bAlg μ * MonoidAlgebra.single q (1 : ℂ) = ((Equiv.Perm.sign q : ℤ) : ℂ) • bAlg μ := by
  unfold bAlg
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_bij (fun q' _ => q' * q) ?_ ?_ ?_ ?_
  · intro q' hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
    exact (colStab μ).mul_mem hq' hq
  · intro a _ b _ h
    exact mul_right_cancel h
  · intro r hr
    refine ⟨r * q⁻¹, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (colStab μ).mul_mem hr ((colStab μ).inv_mem hq)
  · intro q' _
    have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single,
      Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, smul_eq_mul]
    congr 1
    rw [mul_left_comm, hsq, mul_one]

private lemma single_mul_bAlg (μ : YoungDiagram) {q : Equiv.Perm μ.cells} (hq : q ∈ colStab μ) :
    MonoidAlgebra.single q (1 : ℂ) * bAlg μ = ((Equiv.Perm.sign q : ℤ) : ℂ) • bAlg μ := by
  unfold bAlg
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun q' _ => q * q') ?_ ?_ ?_ ?_
  · intro q' hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
    exact (colStab μ).mul_mem hq hq'
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨q⁻¹ * r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (colStab μ).mul_mem ((colStab μ).inv_mem hq) hr
  · intro q' _
    have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single,
      Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, smul_eq_mul]
    congr 1
    rw [← mul_assoc, hsq, one_mul]

private lemma exists_swap_of_not_mem_rowStab_mul_colStab (μ : YoungDiagram)
    (g : Equiv.Perm μ.cells) (hg : ¬ ∃ p ∈ rowStab μ, ∃ q ∈ colStab μ, g = p * q) :
    ∃ c₁ c₂ : μ.cells, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (g⁻¹ c₁).1.2 = (g⁻¹ c₂).1.2 := by
  by_contra hnone
  push Not at hnone
  have hcol : ∀ c₁ c₂ : μ.cells, c₁.1.1 = c₂.1.1 → (g⁻¹ c₁).1.2 = (g⁻¹ c₂).1.2 → c₁ = c₂ := by
    intro c₁ c₂ hr hc
    by_contra hne
    exact hnone c₁ c₂ hne hr hc
  have hstep : ∀ n : ℕ, ∃ q ∈ colStab μ, ∀ c : μ.cells, c.1.1 < n → (q (g⁻¹ c)).1.1 = c.1.1 := by
    intro n
    induction n with
    | zero => exact ⟨1, (colStab μ).one_mem, fun c hc => by omega⟩
    | succ n ih =>
      obtain ⟨q, hq, hfix⟩ := ih
      let φ : Equiv.Perm μ.cells := q * g⁻¹
      have hφ_col : ∀ c₁ c₂ : μ.cells, c₁.1.1 = c₂.1.1 → (φ c₁).1.2 = (φ c₂).1.2 → c₁ = c₂ := by
        intro c₁ c₂ hr hc
        have hc' : (g⁻¹ c₁).1.2 = (g⁻¹ c₂).1.2 :=
          (hq (g⁻¹ c₁)).symm.trans (hc.trans (hq (g⁻¹ c₂)))
        exact hcol c₁ c₂ hr hc'
      have hlt_bij : ∀ d : μ.cells, d.1.1 < n → ∃ c : μ.cells, c.1.1 < n ∧ φ c = d := by
        let S := { c : μ.cells // c.1.1 < n }
        let fS : S → S := fun c => ⟨φ c.1, (hfix c.1 c.2).symm ▸ c.2⟩
        have hfS_inj : Function.Injective fS := by
          intro a b hab
          exact Subtype.ext (φ.injective (congrArg Subtype.val hab))
        have hfS_surj : Function.Surjective fS := Finite.injective_iff_surjective.mp hfS_inj
        intro d hd
        obtain ⟨c, hc⟩ := hfS_surj ⟨d, hd⟩
        exact ⟨c.1, c.2, congrArg Subtype.val hc⟩
      have hge_n : ∀ c : μ.cells, c.1.1 = n → n ≤ (φ c).1.1 := by
        intro c hcn
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨c₀, hc₀, heq⟩ := hlt_bij (φ c) hlt
        have hc_eq : c₀ = c := φ.injective heq
        subst hc_eq
        omega
      let Rₙ := { c : μ.cells // c.1.1 = n }
      have hmem_n : ∀ c : μ.cells, c.1.1 = n → (n, (φ c).1.2) ∈ μ := by
        intro c hcn
        exact μ.up_left_mem (hge_n c hcn) le_rfl (φ c).2
      let ψ : Rₙ → Rₙ := fun c => ⟨⟨(n, (φ c.1).1.2), hmem_n c.1 c.2⟩, rfl⟩
      have hψ_inj : Function.Injective ψ := by
        intro a b hab
        have hcol_ab : (φ a.1).1.2 = (φ b.1).1.2 :=
          congrArg (fun z : Rₙ => z.1.1.2) hab
        exact Subtype.ext (hφ_col a.1 b.1 (a.2.trans b.2.symm) hcol_ab)
      have hψ_surj : Function.Surjective ψ := Finite.injective_iff_surjective.mp hψ_inj
      let uOf (j : ℕ) (h : (n, j) ∈ μ) : μ.cells := ⟨(n, j), h⟩
      let cOf (j : ℕ) (h : (n, j) ∈ μ) : Rₙ := Classical.choose (hψ_surj ⟨uOf j h, rfl⟩)
      have hcOf_spec (j : ℕ) (h : (n, j) ∈ μ) : ψ (cOf j h) = ⟨uOf j h, rfl⟩ :=
        Classical.choose_spec (hψ_surj ⟨uOf j h, rfl⟩)
      let vOf (j : ℕ) (h : (n, j) ∈ μ) : μ.cells := φ (cOf j h).1
      have hvOf_col (j : ℕ) (h : (n, j) ∈ μ) : (vOf j h).1.2 = j := by
        have := congrArg (fun z : Rₙ => z.1.1.2) (hcOf_spec j h)
        simpa [ψ, vOf, uOf] using this
      have hvOf_row (j : ℕ) (h : (n, j) ∈ μ) : n ≤ (vOf j h).1.1 :=
        hge_n (cOf j h).1 (cOf j h).2
      let τFun (x : μ.cells) : μ.cells :=
        if h : (n, x.1.2) ∈ μ then
          if x = uOf x.1.2 h then vOf x.1.2 h
          else if x = vOf x.1.2 h then uOf x.1.2 h
          else x
        else x
      have hτ_col (x : μ.cells) : (τFun x).1.2 = x.1.2 := by
        dsimp [τFun]
        split_ifs with h h1 h2
        · exact hvOf_col x.1.2 h
        · rfl
        · rfl
        · rfl
      have hτ_inv : Function.Involutive τFun := by
        intro x
        by_cases h : (n, x.1.2) ∈ μ
        · have heq_u (j₁ j₂ : ℕ) (hj : j₁ = j₂) (h₁ : (n, j₁) ∈ μ) (h₂ : (n, j₂) ∈ μ) :
              uOf j₁ h₁ = uOf j₂ h₂ := by
            subst hj; rfl
          have heq_v (j₁ j₂ : ℕ) (hj : j₁ = j₂) (h₁ : (n, j₁) ∈ μ) (h₂ : (n, j₂) ∈ μ) :
              vOf j₁ h₁ = vOf j₂ h₂ := by
            subst hj; rfl
          by_cases h1 : x = uOf x.1.2 h
          · have hx1 : τFun x = vOf x.1.2 h := by
              dsimp [τFun]
              rw [dif_pos h, if_pos h1]
            have hcol_v : (vOf x.1.2 h).1.2 = x.1.2 := hvOf_col x.1.2 h
            have h' : (n, (vOf x.1.2 h).1.2) ∈ μ := by rw [hcol_v]; exact h
            have hu' := heq_u _ _ hcol_v h' h
            have hv' := heq_v _ _ hcol_v h' h
            rw [hx1]
            dsimp [τFun]
            rw [dif_pos h']
            by_cases hvu : vOf x.1.2 h = uOf (vOf x.1.2 h).1.2 h'
            · rw [if_pos hvu]
              exact hv'.trans (hvu.trans (hu'.trans h1.symm))
            · rw [if_neg hvu, if_pos hv'.symm]
              exact hu'.trans h1.symm
          · by_cases h2 : x = vOf x.1.2 h
            · have hx1 : τFun x = uOf x.1.2 h := by
                dsimp [τFun]
                rw [dif_pos h, if_neg h1, if_pos h2]
              rw [hx1]
              have h' : (n, (uOf x.1.2 h).1.2) ∈ μ := h
              dsimp [τFun]
              rw [dif_pos h', if_pos rfl]
              exact h2.symm
            · have hx1 : τFun x = x := by
                dsimp [τFun]
                rw [dif_pos h, if_neg h1, if_neg h2]
              rw [hx1]
              dsimp [τFun]
              rw [dif_pos h, if_neg h1, if_neg h2]
        · have hx1 : τFun x = x := by
            dsimp [τFun]
            rw [dif_neg h]
          rw [hx1]
          dsimp [τFun]
          rw [dif_neg h]
      let τ : Equiv.Perm μ.cells := hτ_inv.toPerm
      have hτ_mem : τ ∈ colStab μ := fun x => hτ_col x
      refine ⟨τ * q, (colStab μ).mul_mem hτ_mem hq, fun c hc => ?_⟩
      change (τFun (φ c)).1.1 = c.1.1
      by_cases hcn : c.1.1 < n
      · have hfc : (φ c).1.1 = c.1.1 := hfix c hcn
        have hfixτ : τFun (φ c) = φ c := by
          dsimp [τFun]
          split_ifs with h h1 h2
          · exfalso
            have := congrArg (fun z : μ.cells => z.1.1) h1
            simp [uOf] at this
            omega
          · exfalso
            have := congrArg (fun z : μ.cells => z.1.1) h2
            have := hvOf_row (φ c).1.2 h
            omega
          · rfl
          · rfl
        rw [hfixτ, hfc]
      · have hceq : c.1.1 = n := by omega
        have hmem_fc : (n, (φ c).1.2) ∈ μ := hmem_n c hceq
        have hc_eq : cOf (φ c).1.2 hmem_fc = ⟨c, hceq⟩ := by
          apply hψ_inj
          rw [hcOf_spec]
        have hv_eq : vOf (φ c).1.2 hmem_fc = φ c := by
          simp [vOf, hc_eq]
        dsimp [τFun]
        rw [dif_pos hmem_fc]
        by_cases h1 : φ c = uOf (φ c).1.2 hmem_fc
        · rw [if_pos h1, hv_eq, hceq]
          exact congrArg (fun z : μ.cells => z.1.1) h1
        · rw [if_neg h1, if_pos hv_eq.symm]
          simp [uOf, hceq]
  let N := μ.cells.sup (fun c => c.1 + 1)
  obtain ⟨q, hq, hfix⟩ := hstep N
  have hfix_all : ∀ c : μ.cells, (q (g⁻¹ c)).1.1 = c.1.1 := by
    intro c
    apply hfix c
    exact lt_of_lt_of_le (Nat.lt_succ_self c.1.1)
      (Finset.le_sup (f := fun d : ℕ × ℕ => d.1 + 1) c.2)
  refine hg ⟨g * q⁻¹, ?_, q, hq, by simp⟩
  intro c
  have h1 := hfix_all ((g * q⁻¹) c)
  have hqinv : q (g⁻¹ ((g * q⁻¹) c)) = c := by
    simp [Equiv.Perm.mul_apply]
  rw [hqinv] at h1
  exact h1.symm

private lemma aAlg_mul_single_mul_bAlg (μ : YoungDiagram) (g : Equiv.Perm μ.cells) :
    ∃ c : ℂ, aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ = c • (aAlg μ * bAlg μ) := by
  by_cases hg : ∃ p ∈ rowStab μ, ∃ q ∈ colStab μ, g = p * q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine ⟨((Equiv.Perm.sign q : ℤ) : ℂ), ?_⟩
    rw [← one_mul (1 : ℂ), ← MonoidAlgebra.single_mul_single, ← mul_assoc,
      mul_assoc (aAlg μ), ← mul_assoc (aAlg μ) (MonoidAlgebra.single p 1),
      aAlg_mul_single μ hp, mul_assoc (aAlg μ) (MonoidAlgebra.single q 1) (bAlg μ),
      single_mul_bAlg μ hq, mul_smul_comm]
  · obtain ⟨c₁, c₂, hne, hrow, hcol⟩ := exists_swap_of_not_mem_rowStab_mul_colStab μ g hg
    let t : Equiv.Perm μ.cells := Equiv.swap c₁ c₂
    let s : Equiv.Perm μ.cells := g⁻¹ * t * g
    have ht : t ∈ rowStab μ := by
      intro c
      dsimp [t]
      by_cases h1 : c = c₁
      · subst h1; simp [hrow]
      · by_cases h2 : c = c₂
        · subst h2; simp [Equiv.swap_apply_right, hrow]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hs_eq : s = Equiv.swap (g⁻¹ c₁) (g⁻¹ c₂) := by
      refine Equiv.ext fun c => ?_
      change g⁻¹ (Equiv.swap c₁ c₂ (g c)) = Equiv.swap (g⁻¹ c₁) (g⁻¹ c₂) c
      have hg1 : g (g⁻¹ c₁) = c₁ := by simp
      have hg2 : g (g⁻¹ c₂) = c₂ := by simp
      have hg3 : ∀ y, g⁻¹ (g y) = y := fun y => by simp
      by_cases h1 : c = g⁻¹ c₁
      · subst h1
        rw [hg1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases h2 : c = g⁻¹ c₂
        · subst h2
          rw [hg2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have hgc1 : g c ≠ c₁ := fun h => h1 (by rw [← h, hg3])
          have hgc2 : g c ≠ c₂ := fun h => h2 (by rw [← h, hg3])
          rw [Equiv.swap_apply_of_ne_of_ne hgc1 hgc2, hg3,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hs : s ∈ colStab μ := by
      rw [hs_eq]
      intro c
      by_cases h1 : c = g⁻¹ c₁
      · subst h1; rw [Equiv.swap_apply_left]; exact hcol.symm
      · by_cases h2 : c = g⁻¹ c₂
        · subst h2; rw [Equiv.swap_apply_right]; exact hcol
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsign_s : Equiv.Perm.sign s = -1 := by
      rw [hs_eq, Equiv.Perm.sign_swap]
      exact fun h => hne (g⁻¹.injective h)
    have hneg : aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ =
        -(aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ) := by
      calc
        aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ
            = (aAlg μ * MonoidAlgebra.single t (1 : ℂ)) * MonoidAlgebra.single g (1 : ℂ) * bAlg μ := by
              rw [aAlg_mul_single μ ht]
        _ = aAlg μ * (MonoidAlgebra.single t (1 : ℂ) * MonoidAlgebra.single g (1 : ℂ)) * bAlg μ := by
              rw [mul_assoc (aAlg μ)]
        _ = aAlg μ * (MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single s (1 : ℂ)) * bAlg μ := by
              rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
              have htg : t * g = g * s := by simp [s, mul_assoc]
              rw [htg]
        _ = aAlg μ * MonoidAlgebra.single g (1 : ℂ) * (MonoidAlgebra.single s (1 : ℂ) * bAlg μ) := by
              rw [← mul_assoc (aAlg μ) (MonoidAlgebra.single g 1),
                mul_assoc (aAlg μ * MonoidAlgebra.single g 1) (MonoidAlgebra.single s 1) (bAlg μ)]
        _ = aAlg μ * MonoidAlgebra.single g (1 : ℂ) * (((Equiv.Perm.sign s : ℤ) : ℂ) • bAlg μ) := by
              rw [single_mul_bAlg μ hs]
        _ = -(aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ) := by
              rw [hsign_s]
              simp
    refine ⟨0, ?_⟩
    rw [zero_smul]
    have h2 : (2 : ℂ) • (aAlg μ * MonoidAlgebra.single g (1 : ℂ) * bAlg μ) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma young_mul_self_exists (μ : YoungDiagram) :
    ∃ k : ℂ, (aAlg μ * bAlg μ) * (aAlg μ * bAlg μ) = k • (aAlg μ * bAlg μ) := by
  have hmid : ∀ c : Equiv.Perm μ.cells →₀ ℂ,
      ∃ k : ℂ, aAlg μ * MonoidAlgebra.ofCoeff c * bAlg μ = k • (aAlg μ * bAlg μ) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      simp [MonoidAlgebra.ofCoeff_zero]
    | add u v hu hv =>
      obtain ⟨ku, hku⟩ := hu
      obtain ⟨kv, hkv⟩ := hv
      refine ⟨ku + kv, ?_⟩
      change aAlg μ * (MonoidAlgebra.ofCoeff u + MonoidAlgebra.ofCoeff v) * bAlg μ =
        (ku + kv) • (aAlg μ * bAlg μ)
      rw [mul_add, add_mul, hku, hkv, add_smul]
    | single g r =>
      rcases aAlg_mul_single_mul_bAlg μ g with ⟨k₀, hk₀⟩
      refine ⟨r * k₀, ?_⟩
      have hsg : (MonoidAlgebra.ofCoeff (Finsupp.single g r) :
          MonoidAlgebra ℂ (Equiv.Perm μ.cells)) = r • MonoidAlgebra.single g (1 : ℂ) := by
        ext k; simp [MonoidAlgebra.smul_single]
      rw [hsg, mul_smul_comm, smul_mul_assoc, hk₀, smul_smul]
  obtain ⟨k, hk⟩ := hmid (bAlg μ * aAlg μ).coeff
  refine ⟨k, ?_⟩
  change aAlg μ * (bAlg μ * aAlg μ) * bAlg μ = k • (aAlg μ * bAlg μ) at hk
  calc
    (aAlg μ * bAlg μ) * (aAlg μ * bAlg μ)
        = aAlg μ * (bAlg μ * aAlg μ) * bAlg μ := by simp only [mul_assoc]
    _ = k • (aAlg μ * bAlg μ) := hk

private lemma rowStab_inter_colStab (μ : YoungDiagram) (g : Equiv.Perm μ.cells)
    (hr : g ∈ rowStab μ) (hc : g ∈ colStab μ) : g = 1 :=
  Equiv.ext fun c => Subtype.ext (Prod.ext (hr c) (hc c))

private lemma coeff_aAlg_mul_bAlg_one (μ : YoungDiagram) :
    (aAlg μ * bAlg μ).coeff 1 = (1 : ℂ) := by
  unfold aAlg bAlg
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hinner : ∀ p ∈ Finset.univ.filter (· ∈ rowStab μ),
      (∑ q ∈ Finset.univ.filter (· ∈ colStab μ),
        if p * q = 1 then ((Equiv.Perm.sign q : ℤ) : ℂ) else 0) =
      if p = 1 then (1 : ℂ) else 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hp1 : p = 1
    · subst hp1
      rw [if_pos rfl]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro q _ hq1
        simp [hq1]
      · intro hnot
        exfalso
        apply hnot
        simp [(colStab μ).one_mem]
    · rw [if_neg hp1]
      apply Finset.sum_eq_zero
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [if_neg]
      intro hpq
      have hpinv : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
      have hp_col : p ∈ colStab μ := by
        rw [← inv_inv p, ← hpinv]
        exact (colStab μ).inv_mem hq
      exact hp1 (rowStab_inter_colStab μ p hp hp_col)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [(rowStab μ).one_mem]

private lemma young_mul_self_coeff_ne_zero (μ : YoungDiagram) :
    ∃ k : ℂ, k ≠ 0 ∧ (aAlg μ * bAlg μ) * (aAlg μ * bAlg μ) = k • (aAlg μ * bAlg μ) ∧
      (bAlg μ * aAlg μ) * (bAlg μ * aAlg μ) = k • (bAlg μ * aAlg μ) := by
  obtain ⟨k, hk⟩ := young_mul_self_exists μ
  have hrev : (bAlg μ * aAlg μ) * (bAlg μ * aAlg μ) = k • (bAlg μ * aAlg μ) := by
    have h1 := congrArg (revAlg (Equiv.Perm μ.cells)) hk
    rw [revAlg_mul, revAlg_mul, revAlg_bAlg, revAlg_aAlg, map_smul,
      revAlg_mul, revAlg_bAlg, revAlg_aAlg] at h1
    exact h1
  refine ⟨k, ?_, hk, hrev⟩
  intro hk0
  rw [hk0, zero_smul] at hk
  let z := aAlg μ * bAlg μ
  let L : MonoidAlgebra ℂ (Equiv.Perm μ.cells) →ₗ[ℂ] MonoidAlgebra ℂ (Equiv.Perm μ.cells) :=
    LinearMap.mulLeft ℂ z
  have hnil : IsNilpotent L := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    simp only [L, pow_two, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
    rw [← mul_assoc, hk, zero_mul]
  have htr0 : LinearMap.trace ℂ _ L = 0 := by
    have := LinearMap.isNilpotent_trace_of_isNilpotent hnil
    exact IsNilpotent.eq_zero this
  let B := MonoidAlgebra.basis (Equiv.Perm μ.cells) ℂ
  have htr_val : LinearMap.trace ℂ _ L = (Fintype.card (Equiv.Perm μ.cells) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, L, LinearMap.mulLeft_apply]
    have hdiag : ∀ g : Equiv.Perm μ.cells, B.repr (z * B g) g = (1 : ℂ) := by
      intro g
      rw [MonoidAlgebra.basis_apply]
      change (z * MonoidAlgebra.single g (1 : ℂ)).coeff g = 1
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul 1
        (fun m' _ => ⟨fun h => by simpa using congrArg (· * g⁻¹) h, fun h => by rw [h, one_mul]⟩),
        mul_one]
      exact coeff_aAlg_mul_bAlg_one μ
    simp [hdiag]
  rw [htr_val] at htr0
  have hcard_pos : (0 : ℂ) ≠ (Fintype.card (Equiv.Perm μ.cells) : ℂ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm μ.cells)).ne
  exact hcard_pos htr0.symm

end YoungSymmetrizerAlgebra

section SchurOperators

private noncomputable def permActionHom (μ : YoungDiagram) (U : Type*)
    [AddCommGroup U] [Module ℂ U] :
    Equiv.Perm μ.cells →* Module.End ℂ (⨂[ℂ] _ : μ.cells, U) where
  toFun := permAction μ U
  map_one' := by
    change (PiTensorProduct.reindex ℂ (fun _ => U) (Equiv.refl μ.cells)).toLinearMap = LinearMap.id
    rw [PiTensorProduct.reindex_refl]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    change permAction μ U (σ * τ) x = permAction μ U σ (permAction μ U τ x)
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [permAction, map_smul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
      congr 2
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

private noncomputable def evalAlg (μ : YoungDiagram) (U : Type*)
    [AddCommGroup U] [Module ℂ U] :
    MonoidAlgebra ℂ (Equiv.Perm μ.cells) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] _ : μ.cells, U) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (⨂[ℂ] _ : μ.cells, U)) (Equiv.Perm μ.cells)
    (permActionHom μ U)

private lemma evalAlg_aAlg (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    evalAlg μ U (aAlg μ) = rowSymm μ U := by
  unfold evalAlg aAlg rowSymm
  rw [map_sum]
  refine Finset.sum_congr (by ext p; simp [rowStab]) fun p _ => ?_
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

private lemma evalAlg_bAlg (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    evalAlg μ U (bAlg μ) = colAlt μ U := by
  unfold evalAlg bAlg colAlt
  rw [map_sum]
  refine Finset.sum_congr (by ext q; simp [colStab]) fun q _ => ?_
  rw [MonoidAlgebra.lift_single]
  rfl

private noncomputable def dualYoungSymm (μ : YoungDiagram) (U : Type*)
    [AddCommGroup U] [Module ℂ U] :
    (⨂[ℂ] _ : μ.cells, U) →ₗ[ℂ] (⨂[ℂ] _ : μ.cells, U) :=
  (colAlt μ U).comp (rowSymm μ U)

private lemma evalAlg_young (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    evalAlg μ U (aAlg μ * bAlg μ) = youngSymm μ U := by
  rw [map_mul, evalAlg_aAlg, evalAlg_bAlg, youngSymm, Module.End.mul_eq_comp]

private lemma evalAlg_dualYoung (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    evalAlg μ U (bAlg μ * aAlg μ) = dualYoungSymm μ U := by
  rw [map_mul, evalAlg_aAlg, evalAlg_bAlg, dualYoungSymm, Module.End.mul_eq_comp]

private noncomputable def schurDualEquiv (μ : YoungDiagram) (U : Type*)
    [AddCommGroup U] [Module ℂ U] :
    LinearMap.range (dualYoungSymm μ U) ≃ₗ[ℂ] schurFunctor μ U :=
  let k := Classical.choose (young_mul_self_coeff_ne_zero μ)
  have hk := Classical.choose_spec (young_mul_self_coeff_ne_zero μ)
  have hk0 : k ≠ 0 := hk.1
  have hc2 : (youngSymm μ U).comp (youngSymm μ U) = k • youngSymm μ U := by
    have h := congrArg (evalAlg μ U) hk.2.1
    rw [map_mul, map_smul, evalAlg_young, Module.End.mul_eq_comp] at h
    exact h
  have hd2 : (dualYoungSymm μ U).comp (dualYoungSymm μ U) = k • dualYoungSymm μ U := by
    have h := congrArg (evalAlg μ U) hk.2.2
    rw [map_mul, map_smul, evalAlg_dualYoung, Module.End.mul_eq_comp] at h
    exact h
  let fwd : LinearMap.range (dualYoungSymm μ U) →ₗ[ℂ] schurFunctor μ U :=
    (rowSymm μ U).restrict fun x ⟨y, hy⟩ => ⟨rowSymm μ U y, by
      rw [← hy, dualYoungSymm, youngSymm, LinearMap.comp_apply, LinearMap.comp_apply]⟩
  let bwd : schurFunctor μ U →ₗ[ℂ] LinearMap.range (dualYoungSymm μ U) :=
    (k⁻¹ • colAlt μ U).restrict fun x ⟨y, hy⟩ => ⟨k⁻¹ • colAlt μ U y, by
      rw [← hy, LinearMap.smul_apply, map_smul, youngSymm, dualYoungSymm,
        LinearMap.comp_apply, LinearMap.comp_apply]⟩
  LinearEquiv.ofLinearMap fwd bwd
    (by
      ext x
      rcases x with ⟨x, ⟨y, rfl⟩⟩
      simp only [LinearMap.comp_apply, fwd, bwd, LinearMap.coe_restrict_apply, LinearMap.id_apply,
        LinearMap.smul_apply, map_smul]
      change k⁻¹ • (youngSymm μ U ((youngSymm μ U) y)) = youngSymm μ U y
      have h := LinearMap.congr_fun hc2 y
      rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [h, smul_smul, inv_mul_cancel₀ hk0, one_smul])
    (by
      ext x
      rcases x with ⟨x, ⟨y, rfl⟩⟩
      simp only [LinearMap.comp_apply, fwd, bwd, LinearMap.coe_restrict_apply, LinearMap.id_apply,
        LinearMap.smul_apply]
      change k⁻¹ • (dualYoungSymm μ U ((dualYoungSymm μ U) y)) = dualYoungSymm μ U y
      have h := LinearMap.congr_fun hd2 y
      rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [h, smul_smul, inv_mul_cancel₀ hk0, one_smul])

private lemma schurDualEquiv_natural (μ : YoungDiagram) {U U' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (f : U →ₗ[ℂ] U') (x : LinearMap.range (dualYoungSymm μ U))
    (hx : PiTensorProduct.map (fun _ : μ.cells ↦ f) x.1 ∈ LinearMap.range (dualYoungSymm μ U')) :
    (schurDualEquiv μ U' ⟨PiTensorProduct.map (fun _ ↦ f) x.1, hx⟩).1 =
      (schurMap μ f (schurDualEquiv μ U x)).1 := by
  simp only [schurDualEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_restrict_apply,
    schurMap]
  have hperm (σ : Equiv.Perm μ.cells) :
      PiTensorProduct.map (fun _ ↦ f) ∘ₗ permAction μ U σ =
        permAction μ U' σ ∘ₗ PiTensorProduct.map (fun _ ↦ f) :=
    PiTensorProduct.map_comp_reindex_eq (fun _ ↦ f) σ
  have hrow :
      PiTensorProduct.map (fun _ ↦ f) ∘ₗ rowSymm μ U =
        rowSymm μ U' ∘ₗ PiTensorProduct.map (fun _ ↦ f) := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, rowSymm, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact LinearMap.congr_fun (hperm p) z
  exact (LinearMap.congr_fun hrow x.1).symm

end SchurOperators

section TensorDistribution

private noncomputable def coordTensor (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (k : Fin n) : ((Fin n → ℂ) ⊗[ℂ] W) →ₗ[ℂ] W :=
  TensorProduct.lift (LinearMap.lsmul ℂ W ∘ₗ LinearMap.proj k)

private lemma coordTensor_tmul (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (k : Fin n) (v : Fin n → ℂ) (w : W) :
    coordTensor n W k (v ⊗ₜ w) = v k • w := by
  simp [coordTensor]

private lemma sum_single_coordTensor (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : (Fin n → ℂ) ⊗[ℂ] W) :
    (∑ k : Fin n, (Pi.single k (1 : ℂ)) ⊗ₜ[ℂ] coordTensor n W k z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [coordTensor_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [hx, hy]

private noncomputable def distribMultilinear (ι : Type*) [Fintype ι] (n : ℕ)
    (W : Type*) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : ι => (Fin n → ℂ) ⊗[ℂ] W)
      ((⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W)) where
  toFun f :=
    ∑ p : ι → Fin n,
      (⨂ₜ[ℂ] i, (Pi.single (p i) (1 : ℂ) : Fin n → ℂ)) ⊗ₜ[ℂ]
        (⨂ₜ[ℂ] i, coordTensor n W (p i) (f i))
  map_update_add' f i x y := by
    classical
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hupd : (fun j => coordTensor n W (p j) (Function.update f i (x + y) j)) =
        Function.update (fun j => coordTensor n W (p j) (f j)) i
          (coordTensor n W (p i) x + coordTensor n W (p i) y) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    have hupdx : (fun j => coordTensor n W (p j) (Function.update f i x j)) =
        Function.update (fun j => coordTensor n W (p j) (f j)) i (coordTensor n W (p i) x) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    have hupdy : (fun j => coordTensor n W (p j) (Function.update f i y j)) =
        Function.update (fun j => coordTensor n W (p j) (f j)) i (coordTensor n W (p i) y) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hupd, hupdx, hupdy, MultilinearMap.map_update_add, TensorProduct.tmul_add]
  map_update_smul' f i c x := by
    classical
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hupd : (fun j => coordTensor n W (p j) (Function.update f i (c • x) j)) =
        Function.update (fun j => coordTensor n W (p j) (f j)) i
          (c • coordTensor n W (p i) x) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    have hupdx : (fun j => coordTensor n W (p j) (Function.update f i x j)) =
        Function.update (fun j => coordTensor n W (p j) (f j)) i (coordTensor n W (p i) x) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hupd, hupdx, MultilinearMap.map_update_smul, TensorProduct.tmul_smul]

private noncomputable def distribEquiv (ι : Type*) [Fintype ι] (n : ℕ)
    (W : Type*) [AddCommGroup W] [Module ℂ W] :
    (⨂[ℂ] _ : ι, (Fin n → ℂ) ⊗[ℂ] W) ≃ₗ[ℂ]
      ((⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W)) :=
  let fwd := PiTensorProduct.lift (distribMultilinear ι n W)
  let bwd := TensorProduct.lift (PiTensorProduct.map₂ (fun _ : ι => TensorProduct.mk ℂ (Fin n → ℂ) W))
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction a using PiTensorProduct.induction_on with
        | smul_tprod ra va =>
          induction b using PiTensorProduct.induction_on with
          | smul_tprod rb wb =>
            rw [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.smul_tmul_smul, map_smul,
              map_smul]
            congr 1
            simp only [bwd, fwd, TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod,
              PiTensorProduct.lift.tprod, distribMultilinear, MultilinearMap.coe_mk,
              TensorProduct.mk_apply, coordTensor_tmul]
            have hsmul : ∀ p : ι → Fin n,
                (⨂ₜ[ℂ] i, (Pi.single (p i) (1 : ℂ) : Fin n → ℂ)) ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, va i (p i) • wb i) =
                  ((∏ i : ι, va i (p i)) • ⨂ₜ[ℂ] i, (Pi.single (p i) (1 : ℂ) : Fin n → ℂ)) ⊗ₜ[ℂ]
                    (⨂ₜ[ℂ] i, wb i) := by
              intro p
              rw [MultilinearMap.map_smul_univ, TensorProduct.tmul_smul]
              rfl
            rw [Finset.sum_congr rfl fun p _ => hsmul p, ← TensorProduct.sum_tmul]
            congr 1
            let B := Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))
            have hrepr : ∀ p : ι → Fin n, B.repr (⨂ₜ[ℂ] i, va i) p = ∏ i : ι, va i (p i) := by
              intro p
              rw [Basis.piTensorProduct_repr_tprod_apply]
              simp
            have hsum := B.sum_repr (⨂ₜ[ℂ] i, va i)
            simpa [B, hrepr, Basis.piTensorProduct_apply] using hsum
          | add b1 b2 hb1 hb2 =>
            simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply, LinearMap.id_apply] at hb1 hb2 ⊢
            rw [hb1, hb2]
        | add a1 a2 ha1 ha2 =>
          simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply, LinearMap.id_apply] at ha1 ha2 ⊢
          rw [ha1, ha2]
      | add z1 z2 hz1 hz2 =>
        simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hz1 hz2 ⊢
        rw [hz1, hz2])
    (by
      apply LinearMap.ext
      intro z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, map_smul,
          PiTensorProduct.lift.tprod, distribMultilinear, MultilinearMap.coe_mk,
          map_sum, TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod,
          TensorProduct.mk_apply]
        congr 1
        have hexp := MultilinearMap.map_sum_finset (PiTensorProduct.tprod ℂ : MultilinearMap ℂ _ _)
          (fun i k => (Pi.single k (1 : ℂ) : Fin n → ℂ) ⊗ₜ[ℂ] coordTensor n W k (f i))
          (fun _ => Finset.univ)
        simp only [Fintype.piFinset_univ] at hexp
        rw [← hexp]
        congr 1
        funext i
        exact sum_single_coordTensor n W (f i)
      | add x y hx hy =>
        simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢
        rw [hx, hy])

private lemma distribEquiv_symm_tmul (ι : Type*) [Fintype ι] (n : ℕ)
    (W : Type*) [AddCommGroup W] [Module ℂ W]
    (v : ι → (Fin n → ℂ)) (w : ι → W) :
    (distribEquiv ι n W).symm ((⨂ₜ[ℂ] i, v i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, w i)) =
      ⨂ₜ[ℂ] i, (v i) ⊗ₜ[ℂ] (w i) := by
  simp [distribEquiv, TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod]

private lemma distribEquiv_tmul (ι : Type*) [Fintype ι] (n : ℕ)
    (W : Type*) [AddCommGroup W] [Module ℂ W]
    (v : ι → (Fin n → ℂ)) (w : ι → W) :
    distribEquiv ι n W (⨂ₜ[ℂ] i, (v i) ⊗ₜ[ℂ] (w i)) =
      (⨂ₜ[ℂ] i, v i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] i, w i) := by
  rw [← distribEquiv_symm_tmul]
  exact (distribEquiv ι n W).apply_symm_apply _

private lemma distribEquiv_reindex (ι : Type*) [Fintype ι] (n : ℕ)
    (W : Type*) [AddCommGroup W] [Module ℂ W] (σ : Equiv.Perm ι)
    (x : ⨂[ℂ] _ : ι, (Fin n → ℂ) ⊗[ℂ] W) :
    distribEquiv ι n W (PiTensorProduct.reindex ℂ _ σ x) =
      TensorProduct.map (PiTensorProduct.reindex ℂ _ σ).toLinearMap
        (PiTensorProduct.reindex ℂ _ σ).toLinearMap (distribEquiv ι n W x) := by
  apply (distribEquiv ι n W).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hinv : ∀ u : (⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W),
      (distribEquiv ι n W).symm (TensorProduct.map (PiTensorProduct.reindex ℂ _ σ).toLinearMap
        (PiTensorProduct.reindex ℂ _ σ).toLinearMap u) =
        PiTensorProduct.reindex ℂ _ σ ((distribEquiv ι n W).symm u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction a using PiTensorProduct.induction_on with
      | smul_tprod ra va =>
        induction b using PiTensorProduct.induction_on with
        | smul_tprod rb wb =>
          simp only [TensorProduct.map_tmul, map_smul, TensorProduct.smul_tmul,
            TensorProduct.tmul_smul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
          congr 1
          simp only [distribEquiv_symm_tmul, PiTensorProduct.reindex_tprod]
        | add b1 b2 hb1 hb2 =>
          simp only [TensorProduct.tmul_add, map_add] at hb1 hb2 ⊢
          rw [hb1, hb2]
      | add a1 a2 ha1 ha2 =>
        simp only [TensorProduct.add_tmul, map_add] at ha1 ha2 ⊢
        rw [ha1, ha2]
    | add u1 u2 hu1 hu2 =>
      simp only [map_add] at hu1 hu2 ⊢
      rw [hu1, hu2]
  rw [hinv, LinearEquiv.symm_apply_apply]

private lemma distribEquiv_map (ι : Type*) [Fintype ι] (n : ℕ)
    {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (f : W →ₗ[ℂ] W')
    (x : ⨂[ℂ] _ : ι, (Fin n → ℂ) ⊗[ℂ] W) :
    distribEquiv ι n W' (PiTensorProduct.map (fun _ => TensorProduct.map g f) x) =
      TensorProduct.map (PiTensorProduct.map (fun _ => g)) (PiTensorProduct.map (fun _ => f))
        (distribEquiv ι n W x) := by
  apply (distribEquiv ι n W').symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hinv : ∀ u : (⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W),
      (distribEquiv ι n W').symm (TensorProduct.map (PiTensorProduct.map (fun _ => g))
        (PiTensorProduct.map (fun _ => f)) u) =
        PiTensorProduct.map (fun _ => TensorProduct.map g f) ((distribEquiv ι n W).symm u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction a using PiTensorProduct.induction_on with
      | smul_tprod ra va =>
        induction b using PiTensorProduct.induction_on with
        | smul_tprod rb wb =>
          simp only [TensorProduct.map_tmul, map_smul, TensorProduct.smul_tmul,
            TensorProduct.tmul_smul, PiTensorProduct.map_tprod]
          congr 1
          simp only [distribEquiv_symm_tmul, PiTensorProduct.map_tprod, TensorProduct.map_tmul]
        | add b1 b2 hb1 hb2 =>
          simp only [TensorProduct.tmul_add, map_add] at hb1 hb2 ⊢
          rw [hb1, hb2]
      | add a1 a2 ha1 ha2 =>
        simp only [TensorProduct.add_tmul, map_add] at ha1 ha2 ⊢
        rw [ha1, ha2]
    | add u1 u2 hu1 hu2 =>
      simp only [map_add] at hu1 hu2 ⊢
      rw [hu1, hu2]
  rw [hinv, LinearEquiv.symm_apply_apply]

end TensorDistribution

section SLInvariants

private noncomputable def omegaVec (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (e : ι ≃ Fin n) :
    ⨂[ℂ] _ : ι, (Fin n → ℂ) :=
  ∑ σ : Equiv.Perm ι,
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • ⨂ₜ[ℂ] i, (Pi.single (e (σ i)) (1 : ℂ) : Fin n → ℂ)

private lemma permAction_omegaVec (μ : YoungDiagram) (n : ℕ) (e : μ.cells ≃ Fin n)
    (τ : Equiv.Perm μ.cells) :
    permAction μ (Fin n → ℂ) τ (omegaVec μ.cells n e) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • omegaVec μ.cells n e := by
  unfold omegaVec permAction
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro a _ b _ h; exact mul_right_cancel h
  · intro σ' _
    refine ⟨σ' * τ, Finset.mem_univ _, by simp⟩
  · intro σ _
    rw [map_smul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, smul_smul,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
    have hmul : ∀ i, σ (τ.symm i) = (σ * τ⁻¹) i := fun i => rfl
    simp only [hmul]
    congr 1
    have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [mul_comm ((Equiv.Perm.sign τ : ℤ) : ℂ) _, mul_assoc, hsq, mul_one]

private lemma coord_omegaVec (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (e : ι ≃ Fin n)
    (p : ι → Fin n) :
    (Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))).repr
      (omegaVec ι n e) p =
      if h : Function.Injective p then
        ((Equiv.Perm.sign ((Equiv.ofBijective p
          ((Fintype.bijective_iff_injective_and_card p).mpr ⟨h, Fintype.card_congr e⟩)).trans
            e.symm) : ℤ) : ℂ)
      else 0 := by
  classical
  let B := Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))
  change B.repr (omegaVec ι n e) p = _
  unfold omegaVec
  rw [map_sum]
  simp_rw [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm ι,
      B.repr (⨂ₜ[ℂ] i, (Pi.single (e (σ i)) (1 : ℂ) : Fin n → ℂ)) p = if e ∘ σ = p then 1 else 0 := by
    intro σ
    rw [show (⨂ₜ[ℂ] i, (Pi.single (e (σ i)) (1 : ℂ) : Fin n → ℂ)) = B (e ∘ σ) by
      simp [B, Basis.piTensorProduct_apply, Pi.basisFun_apply]]
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hinj : Function.Injective p
  · rw [dif_pos hinj]
    let ρ : Equiv.Perm ι :=
      (Equiv.ofBijective p
        ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, Fintype.card_congr e⟩)).trans
          e.symm
    have hρ : e ∘ ρ = p := by
      ext i
      simp [ρ]
    rw [Finset.sum_eq_single ρ]
    · rw [hρ, if_pos rfl, mul_one]
    · intro σ _ hne
      rw [if_neg, mul_zero]
      intro h
      apply hne
      ext i
      apply e.injective
      exact congrFun (h.trans hρ.symm) i
    · intro hnot
      exfalso
      exact hnot (Finset.mem_univ _)
  · rw [dif_neg hinj]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg, mul_zero]
    intro h
    apply hinj
    rw [← h]
    exact e.injective.comp σ.injective

private lemma coord_omegaVec_self (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (e : ι ≃ Fin n) :
    (Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))).repr
      (omegaVec ι n e) e = 1 := by
  rw [coord_omegaVec, dif_pos e.injective]
  have h1 : (Equiv.ofBijective e
      ((Fintype.bijective_iff_injective_and_card e).mpr
        ⟨e.injective, Fintype.card_congr e⟩)).trans e.symm = 1 := by
    ext i
    simp
  rw [h1]
  simp

private lemma sl_omegaVec (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (e : ι ≃ Fin n)
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    PiTensorProduct.map (fun _ : ι => Matrix.mulVecLin g.1) (omegaVec ι n e) = omegaVec ι n e := by
  classical
  rcases g with ⟨A, hA⟩
  change PiTensorProduct.map (fun _ : ι => Matrix.mulVecLin A) (omegaVec ι n e) = omegaVec ι n e
  unfold omegaVec
  rw [map_sum]
  have hterm : ∀ σ : Equiv.Perm ι,
      PiTensorProduct.map (fun _ => Matrix.mulVecLin A)
        (⨂ₜ[ℂ] i, (Pi.single (e (σ i)) (1 : ℂ) : Fin n → ℂ)) =
      ∑ f : ι → Fin n,
        (∏ i : ι, A (f i) (e (σ i))) • ⨂ₜ[ℂ] i, (Pi.single (f i) (1 : ℂ) : Fin n → ℂ) := by
    intro σ
    rw [PiTensorProduct.map_tprod]
    have hcol : ∀ i : ι, Matrix.mulVecLin A (Pi.single (e (σ i)) (1 : ℂ)) =
        ∑ a : Fin n, A a (e (σ i)) • (Pi.single a (1 : ℂ) : Fin n → ℂ) := by
      intro i
      ext a
      simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    simp_rw [hcol]
    have hexp := MultilinearMap.map_sum_finset (PiTensorProduct.tprod ℂ : MultilinearMap ℂ _ _)
      (fun i a => A a (e (σ i)) • (Pi.single a (1 : ℂ) : Fin n → ℂ)) (fun _ => Finset.univ)
    simp only [Fintype.piFinset_univ] at hexp
    rw [hexp]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
  simp_rw [map_smul, hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hcoeff : ∀ f : ι → Fin n,
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ((∏ i : ι, A (f i) (e (σ i))) • ⨂ₜ[ℂ] i, (Pi.single (f i) (1 : ℂ) : Fin n → ℂ))) =
      if h : Function.Injective f then
        ((Equiv.Perm.sign ((Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h, Fintype.card_congr e⟩)).trans
            e.symm) : ℤ) : ℂ) • ⨂ₜ[ℂ] i, (Pi.single (f i) (1 : ℂ) : Fin n → ℂ)
      else 0 := by
    intro f
    simp_rw [smul_smul, ← Finset.sum_smul]
    by_cases hinj : Function.Injective f
    · rw [dif_pos hinj]
      congr 1
      let ρ : Equiv.Perm ι :=
        (Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_congr e⟩)).trans
            e.symm
      have hf_eq : ∀ i, f i = e (ρ i) := fun i => by simp [ρ]
      simp_rw [hf_eq]
      have hdet : A.det = 1 := hA
      rw [Matrix.det_apply'] at hdet
      have hsum_det : (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, A (e (ρ i)) (e (σ i))) =
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ a : Fin n, A (τ a) a := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun σ _ => Equiv.permCongr e (ρ * σ⁻¹)) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro a _ b _ h
          have h1 : ρ * a⁻¹ = ρ * b⁻¹ := (Equiv.permCongr e).injective h
          exact inv_injective (mul_left_cancel h1)
        · intro τ _
          refine ⟨((Equiv.permCongr e).symm τ)⁻¹ * ρ, Finset.mem_univ _, ?_⟩
          have hinv : ρ * (((Equiv.permCongr e).symm τ)⁻¹ * ρ)⁻¹ = (Equiv.permCongr e).symm τ := by
            simp [mul_inv_rev]
          rw [hinv]
          ext a
          simp [Equiv.permCongr_apply]
        · intro σ _
          have hsign : Equiv.Perm.sign (Equiv.permCongr e (ρ * σ⁻¹)) =
              Equiv.Perm.sign ρ * Equiv.Perm.sign σ := by
            rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
          have hsign' : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
              ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
                ((Equiv.Perm.sign (Equiv.permCongr e (ρ * σ⁻¹)) : ℤ) : ℂ) := by
            rw [hsign, Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul,
              ← Units.val_mul, Int.units_mul_self]
            simp
          have hprod : (∏ i : ι, A (e (ρ i)) (e (σ i))) =
              ∏ a : Fin n, A ((Equiv.permCongr e (ρ * σ⁻¹)) a) a := by
            refine Fintype.prod_bijective (fun i => e (σ i))
              (e.bijective.comp σ.bijective) _ _ fun i => ?_
            simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
          rw [hprod, hsign', mul_assoc]
      rw [hsum_det, ← Matrix.det_apply', hA, mul_one]
    · rw [dif_neg hinj]
      rw [Function.not_injective_iff] at hinj
      obtain ⟨i₁, i₂, hfeq, hne⟩ := hinj
      let s : Equiv.Perm ι := Equiv.swap i₁ i₂
      have hs_inv : s⁻¹ = s := Equiv.swap_inv i₁ i₂
      have hfs : ∀ j : ι, f (s j) = f j := by
        intro j
        dsimp [s]
        by_cases h1 : j = i₁
        · subst h1; simp [hfeq]
        · by_cases h2 : j = i₂
          · subst h2; simp [hfeq]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hneg : (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, A (f i) (e (σ i))) =
          -(∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : ι, A (f i) (e (σ i))) := by
        conv_rhs => rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun σ _ => σ * s) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro a _ b _ h; exact mul_right_cancel h
        · intro σ' _; exact ⟨σ' * s, Finset.mem_univ _, by simp [s, mul_assoc]⟩
        · intro σ _
          have hsign_s : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne
          have hsign : ((Equiv.Perm.sign (σ * s) : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
            rw [Equiv.Perm.sign_mul, hsign_s]
            simp
          have hprod : (∏ i : ι, A (f i) (e ((σ * s) i))) =
              ∏ i : ι, A (f i) (e (σ i)) := by
            refine Fintype.prod_bijective s s.bijective _ _ fun j => ?_
            simp [Equiv.Perm.mul_apply, hfs j]
          rw [hsign, hprod, neg_mul, neg_neg]
      have hzero : (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, A (f i) (e (σ i))) = 0 := by
        have h2 : (2 : ℂ) * (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : ι, A (f i) (e (σ i))) = 0 := by
          rw [two_mul]
          exact add_eq_zero_iff_eq_neg.mpr hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hzero, zero_smul]
  rw [Finset.sum_congr rfl fun f _ => hcoeff f]
  have hbij : (∑ f : ι → Fin n,
      if h : Function.Injective f then
        ((Equiv.Perm.sign ((Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h, Fintype.card_congr e⟩)).trans
            e.symm) : ℤ) : ℂ) • ⨂ₜ[ℂ] i, (Pi.single (f i) (1 : ℂ) : Fin n → ℂ)
      else 0) =
      ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • ⨂ₜ[ℂ] i, (Pi.single (e (σ i)) (1 : ℂ) : Fin n → ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
    have hzero_rest : ∑ f ∈ Finset.univ.filter (fun f : ι → Fin n => ¬ Function.Injective f),
        (if h : Function.Injective f then
          ((Equiv.Perm.sign ((Equiv.ofBijective f
            ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h, Fintype.card_congr e⟩)).trans
              e.symm) : ℤ) : ℂ) • ⨂ₜ[ℂ] i, (Pi.single (f i) (1 : ℂ) : Fin n → ℂ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      rw [dif_neg (Finset.mem_filter.mp hf).2]
    rw [hzero_rest, add_zero]
    refine Finset.sum_bij (fun f hf =>
      (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨(Finset.mem_filter.mp hf).2, Fintype.card_congr e⟩)).trans e.symm) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro f₁ hf₁ f₂ hf₂ h
      refine funext fun i => ?_
      have h' := congrArg e (Equiv.congr_fun h i)
      simpa using h'
    · intro σ _
      refine ⟨e ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.comp σ.injective⟩, ?_⟩
      ext i
      simp
    · intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      rw [dif_pos hinj]
      congr 1
      exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => by simp)
  exact hbij

private lemma sl_invariants_eq_span_omega (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (e : ι ≃ Fin n) (x : ⨂[ℂ] _ : ι, (Fin n → ℂ))
    (hx : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      PiTensorProduct.map (fun _ : ι => Matrix.mulVecLin g.1) x = x) :
    x = ((Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))).repr x e) •
      omegaVec ι n e := by
  classical
  let B := Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))
  have hrepr_eq : ∀ p : ι → Fin n,
      B.repr x p = B.repr x e * B.repr (omegaVec ι n e) p := by
    by_cases hn1 : n = 1
    · subst hn1
      intro p
      have hp : p = e := funext fun i => Subsingleton.elim (p i) (e i)
      subst hp
      rw [coord_omegaVec_self, mul_one]
    · have hn2 : 2 ≤ n := by omega
      have hinj_of_ne : ∀ p : ι → Fin n, B.repr x p ≠ 0 → Function.Injective p := by
        intro p hp
        have hcount_eq : ∀ a b : Fin n,
            (Finset.univ.filter (fun i : ι => p i = a)).card =
              (Finset.univ.filter (fun i : ι => p i = b)).card := by
          intro a b
          by_cases hab : a = b
          · subst hab; rfl
          · let d : Fin n → ℂ := fun k => if k = a then 2 else if k = b then (2 : ℂ)⁻¹ else 1
            have hdet : (Matrix.diagonal d).det = 1 := by
              rw [Matrix.det_diagonal]
              have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
              rw [← Finset.mul_prod_erase _ _ ha]
              have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
              rw [← Finset.mul_prod_erase _ _ hb]
              have hrest : ∏ k ∈ (Finset.univ.erase a).erase b, d k = 1 := by
                apply Finset.prod_eq_one
                intro k hk
                have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
                have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [d, hka, hkb]
              rw [hrest, mul_one]
              simp [d, Ne.symm hab]
            let g : Matrix.SpecialLinearGroup (Fin n) ℂ := ⟨Matrix.diagonal d, hdet⟩
            have hact : ∀ q : ι → Fin n,
                PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1) (B q) =
                  (∏ i : ι, d (q i)) • B q := by
              intro q
              rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
              have hmul : ∀ i : ι, Matrix.mulVecLin g.1 (Pi.basisFun ℂ (Fin n) (q i)) =
                  d (q i) • Pi.basisFun ℂ (Fin n) (q i) := by
                intro i
                ext j
                simp only [g, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.basisFun_apply,
                  Pi.single_apply, Pi.smul_apply, smul_eq_mul]
                by_cases h : j = q i <;> simp [h]
              simp_rw [hmul, MultilinearMap.map_smul_univ]
            have hgx := congrArg (fun y => B.repr y p) (hx g)
            have hsum := B.sum_repr x
            have hx_eval : B.repr (PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1) x) p =
                (∏ i : ι, d (p i)) * B.repr x p := by
              conv_lhs => rw [← hsum]
              rw [map_sum, map_sum]
              simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, hact,
                Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
                Finsupp.single_apply]
              rw [Finset.sum_eq_single p]
              · simp [mul_comm]
              · intro q _ hqp
                rw [if_neg hqp]
                simp
              · intro hnot
                exact absurd (Finset.mem_univ p) hnot
            rw [hx_eval] at hgx
            have hprod1 : (∏ i : ι, d (p i)) = 1 := mul_right_cancel₀ hp (hgx.trans (one_mul _).symm)
            have hsplit : (∏ i : ι, d (p i)) =
                (2 : ℂ) ^ (Finset.univ.filter (fun i : ι => p i = a)).card *
                  ((2 : ℂ)⁻¹) ^ (Finset.univ.filter (fun i : ι => p i = b)).card := by
              have hpart : (Finset.univ : Finset ι) =
                  Finset.univ.filter (fun i => p i = a) ∪
                  (Finset.univ.filter (fun i => p i = b) ∪
                   Finset.univ.filter (fun i => p i ≠ a ∧ p i ≠ b)) := by
                ext i
                simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
                by_cases h1 : p i = a
                · left; exact h1
                · right; by_cases h2 : p i = b
                  · left; exact h2
                  · right; exact ⟨h1, h2⟩
              have hd1 : Disjoint (Finset.univ.filter (fun i => p i = a))
                  (Finset.univ.filter (fun i => p i = b) ∪
                   Finset.univ.filter (fun i => p i ≠ a ∧ p i ≠ b)) := by
                rw [Finset.disjoint_left]
                intro i hi1 hi2
                simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi1 hi2
                rcases hi2 with hi2 | ⟨hi2, _⟩
                · exact hab (hi1.symm.trans hi2)
                · exact hi2 hi1
              have hd2 : Disjoint (Finset.univ.filter (fun i => p i = b))
                  (Finset.univ.filter (fun i => p i ≠ a ∧ p i ≠ b)) := by
                rw [Finset.disjoint_left]
                intro i hi1 hi2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
                exact hi2.2 hi1
              conv_lhs => rw [hpart]
              rw [Finset.prod_union hd1, Finset.prod_union hd2]
              have ha_prod : ∏ i ∈ Finset.univ.filter (fun i => p i = a), d (p i) =
                  (2 : ℂ) ^ (Finset.univ.filter (fun i => p i = a)).card := by
                rw [Finset.prod_eq_pow_card]
                intro i hi
                simp [(Finset.mem_filter.mp hi).2, d]
              have hb_prod : ∏ i ∈ Finset.univ.filter (fun i => p i = b), d (p i) =
                  ((2 : ℂ)⁻¹) ^ (Finset.univ.filter (fun i => p i = b)).card := by
                rw [Finset.prod_eq_pow_card]
                intro i hi
                simp [(Finset.mem_filter.mp hi).2, d, Ne.symm hab]
              have hc_prod : ∏ i ∈ Finset.univ.filter (fun i => p i ≠ a ∧ p i ≠ b), d (p i) = 1 := by
                apply Finset.prod_eq_one
                intro i hi
                have hne' := (Finset.mem_filter.mp hi).2
                simp [d, hne'.1, hne'.2]
              rw [ha_prod, hb_prod, hc_prod, mul_one]
            rw [hsplit] at hprod1
            have hpow2 : (2 : ℂ) ^ (Finset.univ.filter (fun i : ι => p i = a)).card =
                (2 : ℂ) ^ (Finset.univ.filter (fun i : ι => p i = b)).card := by
              have hinv_pow : ((2 : ℂ)⁻¹) ^ (Finset.univ.filter (fun i : ι => p i = b)).card =
                  ((2 : ℂ) ^ (Finset.univ.filter (fun i : ι => p i = b)).card)⁻¹ := by
                rw [inv_pow]
              rw [hinv_pow] at hprod1
              exact eq_of_mul_inv_eq_one hprod1
            have hpowR : (((2 : ℝ) ^ (Finset.univ.filter (fun i : ι => p i = a)).card : ℝ) : ℂ) =
                (((2 : ℝ) ^ (Finset.univ.filter (fun i : ι => p i = b)).card : ℝ) : ℂ) := by
              push_cast
              exact hpow2
            have hpowN : (2 : ℕ) ^ (Finset.univ.filter (fun i : ι => p i = a)).card =
                (2 : ℕ) ^ (Finset.univ.filter (fun i : ι => p i = b)).card := by
              exact_mod_cast Complex.ofReal_injective hpowR
            change (fun k : ℕ => (2 : ℕ) ^ k) (Finset.univ.filter (fun i : ι => p i = a)).card =
              (fun k : ℕ => (2 : ℕ) ^ k) (Finset.univ.filter (fun i : ι => p i = b)).card at hpowN
            exact @Nat.pow_right_injective 2 (by norm_num) _ _ hpowN
        have hsum_counts : ∑ a : Fin n, (Finset.univ.filter (fun i : ι => p i = a)).card = n := by
          rw [← Finset.card_biUnion]
          · have huniv : Finset.univ.biUnion (fun a : Fin n => Finset.univ.filter (fun i : ι => p i = a)) =
                Finset.univ := by
              ext i
              simp
            rw [huniv, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            exact hab (hi1.symm.trans hi2)
        have hcount_one : ∀ a : Fin n, (Finset.univ.filter (fun i : ι => p i = a)).card = 1 := by
          intro a
          have hsum_eq : ∑ b : Fin n, (Finset.univ.filter (fun i : ι => p i = a)).card = n := by
            simpa [Finset.sum_congr rfl fun b _ => hcount_eq a b] using hsum_counts
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_eq
          exact Nat.eq_of_mul_eq_mul_left hn (hsum_eq.trans (mul_one n).symm)
        intro i₁ i₂ heq
        have hmem1 : i₁ ∈ Finset.univ.filter (fun i : ι => p i = p i₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hmem2 : i₂ ∈ Finset.univ.filter (fun i : ι => p i = p i₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        have hcard1 := hcount_one (p i₁)
        exact Finset.card_le_one.mp hcard1.le i₁ hmem1 i₂ hmem2
      have hswap : ∀ (σ : Equiv.Perm ι) (i₁ i₂ : ι), i₁ ≠ i₂ →
          B.repr x (e ∘ (Equiv.swap i₁ i₂ * σ)) = - B.repr x (e ∘ σ) := by
        intro σ i₁ i₂ hne
        let a := e i₁
        let b := e i₂
        have hab : a ≠ b := fun h => hne (e.injective h)
        let M : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.diagonal (Function.update 1 a (-1)) * (Equiv.swap a b).permMatrix ℂ
        have hdet : M.det = 1 := by
          rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, Equiv.Perm.sign_swap hab]
          have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
          rw [← Finset.mul_prod_erase _ _ ha]
          have hrest : ∏ k ∈ Finset.univ.erase a, Function.update (1 : Fin n → ℂ) a (-1) k = 1 := by
            apply Finset.prod_eq_one
            intro k hk
            simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [hrest, Function.update_self, mul_one]
          norm_num
        let g : Matrix.SpecialLinearGroup (Fin n) ℂ := ⟨M, hdet⟩
        have hswap_invol : ∀ k : Fin n, Equiv.swap a b (Equiv.swap a b k) = k := fun k => by
          simp only [Equiv.swap_apply_def]
          split_ifs <;> simp_all
        have hmul_single : ∀ k : Fin n,
            M.mulVecLin (Pi.single k (1 : ℂ)) =
              (Function.update (1 : Fin n → ℂ) a (-1) (Equiv.swap a b k)) •
                Pi.single (Equiv.swap a b k) (1 : ℂ) := by
          intro k
          ext j
          simp only [M, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hj : Equiv.swap a b j = k
          · have hjk : j = Equiv.swap a b k := by rw [← hj, hswap_invol]
            subst hjk
            simp [hswap_invol]
          · have hjk : j ≠ Equiv.swap a b k := fun h => hj (by rw [h, hswap_invol])
            simp [hj, hjk]
        have hact : ∀ q : ι → Fin n,
            PiTensorProduct.map (fun _ => Matrix.mulVecLin M) (B q) =
              (∏ i : ι, Function.update (1 : Fin n → ℂ) a (-1) (Equiv.swap a b (q i))) •
                B (Equiv.swap a b ∘ q) := by
          intro q
          rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
          simp_rw [Pi.basisFun_apply, hmul_single, MultilinearMap.map_smul_univ]
          rw [Basis.piTensorProduct_apply]
          simp [Pi.basisFun_apply]
        have hq_coeff : ∀ τ : Equiv.Perm ι,
            (∏ i : ι, Function.update (1 : Fin n → ℂ) a (-1) (Equiv.swap a b (e (τ i)))) = -1 := by
          intro τ
          let j₀' := τ⁻¹ (e.symm (Equiv.swap a b a))
          have hj₀'_spec : Equiv.swap a b (e (τ j₀')) = a := by
            simp [j₀']
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀')]
          have hrest : ∏ i ∈ Finset.univ.erase j₀',
              Function.update (1 : Fin n → ℂ) a (-1) (Equiv.swap a b (e (τ i))) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            have hine : i ≠ j₀' := (Finset.mem_erase.mp hi).1
            have hne_a : Equiv.swap a b (e (τ i)) ≠ a := by
              intro h
              apply hine
              apply τ.injective
              apply e.injective
              apply (Equiv.swap a b).injective
              exact h.trans hj₀'_spec.symm
            simp [Function.update_of_ne hne_a]
          rw [hrest, hj₀'_spec, Function.update_self, mul_one]
        have hgx := congrArg (fun y => B.repr y (e ∘ σ)) (hx g)
        change B.repr (PiTensorProduct.map (fun _ => Matrix.mulVecLin M) x) (e ∘ σ) =
          B.repr x (e ∘ σ) at hgx
        have hsum := B.sum_repr x
        have heq_target : ∀ q : ι → Fin n,
            B.repr (PiTensorProduct.map (fun _ => Matrix.mulVecLin M) (B q)) (e ∘ σ) =
            if q = Equiv.swap a b ∘ (e ∘ σ) then
              ∏ i : ι, Function.update (1 : Fin n → ℂ) a (-1) (Equiv.swap a b (q i))
            else 0 := by
          intro q
          rw [hact q, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_apply]
          have hiff : Equiv.swap a b ∘ q = e ∘ σ ↔ q = Equiv.swap a b ∘ (e ∘ σ) := by
            constructor <;> intro h
            · refine funext fun i => ?_
              have h1 := congrArg (Equiv.swap a b) (congrFun h i)
              dsimp only [Function.comp_apply] at h1 ⊢
              rw [hswap_invol] at h1
              exact h1
            · refine funext fun i => ?_; simp [h]
          by_cases h1 : Equiv.swap a b ∘ q = e ∘ σ
          · rw [if_pos h1, if_pos (hiff.mp h1), mul_one]
          · have h2 : q ≠ Equiv.swap a b ∘ (e ∘ σ) := fun h => h1 (hiff.mpr h)
            rw [if_neg h1, if_neg h2, mul_zero]
        have hsw : Equiv.swap a b ∘ (e ∘ σ) = e ∘ (Equiv.swap i₁ i₂ * σ) := by
          refine funext fun i => ?_
          simp [a, b, Equiv.swap_apply_def, e.injective.eq_iff]
          split_ifs <;> rfl
        have hx_eval : B.repr (PiTensorProduct.map (fun _ => Matrix.mulVecLin M) x) (e ∘ σ) =
            - B.repr x (e ∘ (Equiv.swap i₁ i₂ * σ)) := by
          conv_lhs => rw [← hsum]
          rw [map_sum, map_sum]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, heq_target]
          rw [Finset.sum_eq_single (e ∘ (Equiv.swap i₁ i₂ * σ))]
          · rw [if_pos hsw.symm]
            dsimp only [Function.comp_apply]
            rw [hq_coeff, mul_neg_one]
          · intro q _ hqne
            have hqne' : q ≠ Equiv.swap a b ∘ (e ∘ σ) := fun h => hqne (h.trans hsw)
            rw [if_neg hqne', mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        rw [hx_eval] at hgx
        linear_combination -hgx
      have hperm_coeff : ∀ σ : Equiv.Perm ι,
          B.repr x (e ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * B.repr x e := by
        intro σ
        induction σ using Equiv.Perm.swap_induction_on with
        | one =>
          simp
        | swap_mul σ i₁ i₂ hne ih =>
          rw [hswap σ i₁ i₂ hne, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
          simp [neg_mul]
      intro p
      by_cases hinj : Function.Injective p
      · let σ : Equiv.Perm ι :=
          (Equiv.ofBijective p
            ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, Fintype.card_congr e⟩)).trans
              e.symm
        have hp_eq : p = e ∘ σ := by ext i; simp [σ]
        rw [hp_eq, hperm_coeff, coord_omegaVec, dif_pos (e.injective.comp σ.injective)]
        have hσ_eq : (Equiv.ofBijective (e ∘ σ)
            ((Fintype.bijective_iff_injective_and_card (e ∘ σ)).mpr
              ⟨e.injective.comp σ.injective, Fintype.card_congr e⟩)).trans e.symm = σ := by
          ext i; simp
        rw [hσ_eq, mul_comm]
      · have hp0 : B.repr x p = 0 := by
          by_contra hpne
          exact hinj (hinj_of_ne p hpne)
        rw [hp0, coord_omegaVec, dif_neg hinj, mul_zero]
  apply B.ext_elem
  intro p
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr_eq p]

end SLInvariants

section MainEquivalence

private def swapCellEquiv {m : ℕ} (hm : 0 < m) :
    (leftDiagram m).cells ≃ (rightDiagram m).cells where
  toFun c := ⟨c.1.swap, by
    rw [YoungDiagram.mem_cells, ← leftDiagram_transpose hm, YoungDiagram.mem_transpose,
      Prod.swap_swap]
    exact c.2⟩
  invFun d := ⟨d.1.swap, by
    rw [YoungDiagram.mem_cells]
    have hd : d.1 ∈ (leftDiagram m).transpose := by
      rw [leftDiagram_transpose hm]
      exact d.2
    simpa using (YoungDiagram.mem_transpose.mp hd)⟩
  left_inv c := by ext <;> simp
  right_inv d := by ext <;> simp

private lemma conj_mem_colStab_iff {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (leftDiagram m).cells) :
    Equiv.permCongr (swapCellEquiv hm) σ ∈ colStab (rightDiagram m) ↔ σ ∈ rowStab (leftDiagram m) := by
  constructor
  · intro h c
    have hc := h (swapCellEquiv hm c)
    simpa [Equiv.permCongr_apply, swapCellEquiv] using hc
  · intro h d
    have hd := h ((swapCellEquiv hm).symm d)
    simpa [Equiv.permCongr_apply, swapCellEquiv] using hd

private lemma conj_mem_rowStab_iff {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (leftDiagram m).cells) :
    Equiv.permCongr (swapCellEquiv hm) σ ∈ rowStab (rightDiagram m) ↔ σ ∈ colStab (leftDiagram m) := by
  constructor
  · intro h c
    have hc := h (swapCellEquiv hm c)
    simpa [Equiv.permCongr_apply, swapCellEquiv] using hc
  · intro h d
    have hd := h ((swapCellEquiv hm).symm d)
    simpa [Equiv.permCongr_apply, swapCellEquiv] using hd

private lemma reindex_swapCell_permAction {m : ℕ} (hm : 0 < m)
    (W : Type*) [AddCommGroup W] [Module ℂ W]
    (σ : Equiv.Perm (leftDiagram m).cells) :
    (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).toLinearMap ∘ₗ
        permAction (leftDiagram m) W σ =
      permAction (rightDiagram m) W (Equiv.permCongr (swapCellEquiv hm) σ) ∘ₗ
        (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [LinearMap.comp_apply, map_smul, LinearEquiv.coe_coe,
      permAction, PiTensorProduct.reindex_tprod]
    congr 2
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_apply] at hx hy ⊢
    rw [hx, hy]

private noncomputable def extractW (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (e : ι ≃ Fin n) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    ((⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W)) →ₗ[ℂ] (⨂[ℂ] _ : ι, W) :=
  (TensorProduct.lid ℂ (⨂[ℂ] _ : ι, W)).toLinearMap.comp
    (LinearMap.rTensor (⨂[ℂ] _ : ι, W)
      ((Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))).coord e))

private lemma extractW_omegaVec_tmul (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (e : ι ≃ Fin n) (W : Type*) [AddCommGroup W] [Module ℂ W] (w : ⨂[ℂ] _ : ι, W) :
    extractW ι n e W (omegaVec ι n e ⊗ₜ[ℂ] w) = w := by
  simp only [extractW, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    Module.Basis.coord_apply, coord_omegaVec_self, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    one_smul]

private lemma eq_omegaVec_tmul_extractW (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hn : 0 < n) (e : ι ≃ Fin n) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : (⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W))
    (hz : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      TensorProduct.map (PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1)) LinearMap.id z = z) :
    z = omegaVec ι n e ⊗ₜ[ℂ] extractW ι n e W z := by
  let B := Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℂ (Fin n))
  let compW (p : ι → Fin n) : ⨂[ℂ] _ : ι, W :=
    TensorProduct.lid ℂ _ (LinearMap.rTensor _ (B.coord p) z)
  have hdecomp : ∀ u : (⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W),
      u = ∑ p : ι → Fin n, (B p) ⊗ₜ[ℂ] (TensorProduct.lid ℂ _ (LinearMap.rTensor _ (B.coord p) u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply, TensorProduct.lid_tmul,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      exact (B.sum_repr v).symm
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      conv_lhs => rw [ha, hb]
  have hcomp_eq : ∀ p : ι → Fin n,
      compW p = (B.repr (omegaVec ι n e) p) • compW e := by
    intro p
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ψ => ?_
    let projV : ((⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W)) →ₗ[ℂ]
        (⨂[ℂ] _ : ι, (Fin n → ℂ)) :=
      (TensorProduct.rid ℂ _).toLinearMap.comp (LinearMap.lTensor _ ψ)
    let uψ : ⨂[ℂ] _ : ι, (Fin n → ℂ) := projV z
    have huψ_inv : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
        PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1) uψ = uψ := by
      intro g
      have hcomm : ∀ z' : (⨂[ℂ] _ : ι, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : ι, W),
          projV (TensorProduct.map (PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1))
            LinearMap.id z') =
            PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1) (projV z') := by
        intro z'
        induction z' using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [projV]
        | add x y hx hy => simp [map_add, hx, hy]
      rw [← hcomm z, hz g]
    have huψ_span := sl_invariants_eq_span_omega ι n hn e uψ huψ_inv
    have huψ_sum : uψ = ∑ q : ι → Fin n, ψ (compW q) • B q := by
      dsimp [uψ]
      conv_lhs => rw [hdecomp z]
      simp only [map_sum, projV, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      rfl
    have hrepr_q : ∀ q : ι → Fin n, B.repr uψ q = ψ (compW q) := by
      intro q
      rw [huψ_sum, map_sum]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    have hcoeff := congrArg (fun v => B.repr v p) huψ_span
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr_q p, hrepr_q e] at hcoeff
    rw [map_sub, map_smul, smul_eq_mul, hcoeff, mul_comm, sub_self]
  conv_lhs => rw [hdecomp z]
  calc
    (∑ p : ι → Fin n, (B p) ⊗ₜ[ℂ] compW p)
        = ∑ p : ι → Fin n, (B p) ⊗ₜ[ℂ] ((B.repr (omegaVec ι n e) p) • compW e) :=
          Finset.sum_congr rfl fun p _ => by rw [hcomp_eq p]
    _ = ∑ p : ι → Fin n, ((B.repr (omegaVec ι n e) p) • (B p)) ⊗ₜ[ℂ] compW e := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [TensorProduct.tmul_smul]
          rfl
    _ = (∑ p : ι → Fin n, (B.repr (omegaVec ι n e) p) • B p) ⊗ₜ[ℂ] compW e :=
          (TensorProduct.sum_tmul _ _ _).symm
    _ = omegaVec ι n e ⊗ₜ[ℂ] compW e := by rw [B.sum_repr]

private lemma dualYoung_conj_extract {m : ℕ} (hm : 0 < m) (n : ℕ) (_hn_eq : n = 2 * m - 1)
    (e : (leftDiagram m).cells ≃ Fin n)
    (W : Type*) [AddCommGroup W] [Module ℂ W] (w : ⨂[ℂ] _ : (leftDiagram m).cells, W) :
    let μ := leftDiagram m
    let ν := rightDiagram m
    let reidx := (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).toLinearMap
    distribEquiv μ.cells n W
        (youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W)
          ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w))) =
      omegaVec μ.cells n e ⊗ₜ[ℂ]
        ((PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).symm
          (dualYoungSymm ν W (reidx w))) := by
  classical
  intro μ ν reidx
  let V := Fin n → ℂ
  have hperm_act : ∀ (σ : Equiv.Perm μ.cells) (w' : ⨂[ℂ] _ : μ.cells, W),
      distribEquiv μ.cells n W
          (permAction μ (V ⊗[ℂ] W) σ ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w'))) =
        omegaVec μ.cells n e ⊗ₜ[ℂ] (((Equiv.Perm.sign σ : ℤ) : ℂ) • permAction μ W σ w') := by
    intro σ w'
    change distribEquiv μ.cells n W
      ((PiTensorProduct.reindex ℂ (fun _ => (Fin n → ℂ) ⊗[ℂ] W) σ)
        ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w'))) = _
    rw [distribEquiv_reindex, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
    change (permAction μ (Fin n → ℂ) σ (omegaVec μ.cells n e)) ⊗ₜ[ℂ] (permAction μ W σ w') = _
    rw [permAction_omegaVec, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  have hcol_act : ∀ w' : ⨂[ℂ] _ : μ.cells, W,
      distribEquiv μ.cells n W
          (colAlt μ (V ⊗[ℂ] W) ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w'))) =
        omegaVec μ.cells n e ⊗ₜ[ℂ]
          (∑ q ∈ Finset.univ.filter (· ∈ colStab μ), permAction μ W q w') := by
    intro w'
    simp only [colAlt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr (by ext q; simp [colStab]) fun q _ => ?_
    have hq := hperm_act q w'
    rw [hq, TensorProduct.tmul_smul, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  have hrow_act : ∀ w' : ⨂[ℂ] _ : μ.cells, W,
      distribEquiv μ.cells n W
          (rowSymm μ (V ⊗[ℂ] W) ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w'))) =
        omegaVec μ.cells n e ⊗ₜ[ℂ]
          (∑ p ∈ Finset.univ.filter (· ∈ rowStab μ),
            ((Equiv.Perm.sign p : ℤ) : ℂ) • permAction μ W p w') := by
    intro w'
    simp only [rowSymm, LinearMap.sum_apply, map_sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr (by ext p; simp [rowStab]) fun p _ => ?_
    exact hperm_act p w'
  rw [youngSymm, LinearMap.comp_apply]
  have h1 := hcol_act w
  have h1' : colAlt μ (V ⊗[ℂ] W) ((distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w)) =
      (distribEquiv μ.cells n W).symm
        (omegaVec μ.cells n e ⊗ₜ[ℂ]
          (∑ q ∈ Finset.univ.filter (· ∈ colStab μ), permAction μ W q w)) := by
    apply (distribEquiv μ.cells n W).injective
    rw [LinearEquiv.apply_symm_apply]
    exact h1
  rw [h1', hrow_act]
  congr 1
  apply (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).injective
  rw [LinearEquiv.apply_symm_apply]
  change reidx _ = dualYoungSymm ν W (reidx w)
  rw [dualYoungSymm, LinearMap.comp_apply, colAlt, rowSymm, LinearMap.sum_apply]
  conv_rhs => simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hrow_conj : reidx (∑ q ∈ Finset.univ.filter (· ∈ colStab μ), permAction μ W q w) =
      ∑ q' ∈ Finset.univ.filter (fun σ : Equiv.Perm ν.cells => ∀ d : ν.cells, (σ d).1.1 = d.1.1),
        permAction ν W q' (reidx w) := by
    rw [map_sum]
    refine Finset.sum_bij (fun q _ => Equiv.permCongr (swapCellEquiv hm) q) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (conj_mem_rowStab_iff hm q).mpr hq
    · intro q₁ _ q₂ _ h
      exact (Equiv.permCongr (swapCellEquiv hm)).injective h
    · intro q' hq'
      refine ⟨(Equiv.permCongr (swapCellEquiv hm)).symm q', ?_,
        Equiv.apply_symm_apply (Equiv.permCongr (swapCellEquiv hm)) q'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      change (Equiv.permCongr (swapCellEquiv hm)).symm q' ∈ colStab μ
      rw [← conj_mem_rowStab_iff hm, Equiv.apply_symm_apply]
      exact hq'
    · intro q _
      exact LinearMap.congr_fun (reindex_swapCell_permAction hm W q) w
  have hcol_conj : ∀ u : ⨂[ℂ] _ : μ.cells, W,
      reidx (∑ p ∈ Finset.univ.filter (· ∈ rowStab μ),
          ((Equiv.Perm.sign p : ℤ) : ℂ) • permAction μ W p u) =
        ∑ p' ∈ Finset.univ.filter (fun σ : Equiv.Perm ν.cells => ∀ d : ν.cells, (σ d).1.2 = d.1.2),
          ((Equiv.Perm.sign p' : ℤ) : ℂ) • permAction ν W p' (reidx u) := by
    intro u
    rw [map_sum]
    refine Finset.sum_bij (fun p _ => Equiv.permCongr (swapCellEquiv hm) p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (conj_mem_colStab_iff hm p).mpr hp
    · intro p₁ _ p₂ _ h
      exact (Equiv.permCongr (swapCellEquiv hm)).injective h
    · intro p' hp'
      refine ⟨(Equiv.permCongr (swapCellEquiv hm)).symm p', ?_,
        Equiv.apply_symm_apply (Equiv.permCongr (swapCellEquiv hm)) p'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      change (Equiv.permCongr (swapCellEquiv hm)).symm p' ∈ rowStab μ
      rw [← conj_mem_colStab_iff hm, Equiv.apply_symm_apply]
      exact hp'
    · intro p _
      rw [map_smul, Equiv.Perm.sign_permCongr]
      congr 1
      exact LinearMap.congr_fun (reindex_swapCell_permAction hm W p) u
  rw [hcol_conj]
  simp_rw [hrow_conj]

private noncomputable def midFwdMap (m : ℕ) (hm : 0 < m)
    (W : Type*) [AddCommGroup W] [Module ℂ W] :
    slInvariants m W →ₗ[ℂ] LinearMap.range (dualYoungSymm (rightDiagram m) W) :=
  let μ := leftDiagram m
  let ν := rightDiagram m
  let n := 2 * m - 1
  have hn : 0 < n := by omega
  let e : μ.cells ≃ Fin n := (Fintype.equivFin μ.cells).trans (finCongr (card_cells_leftDiagram hm))
  let kμ := Classical.choose (young_mul_self_coeff_ne_zero μ)
  have hkμ := Classical.choose_spec (young_mul_self_coeff_ne_zero μ)
  let reidx := (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).toLinearMap
  { toFun := fun x =>
      ⟨reidx (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1)), by
        have hx_inv : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
            TensorProduct.map (PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1)) LinearMap.id
              (distribEquiv μ.cells n W x.1.1) = distribEquiv μ.cells n W x.1.1 := by
          intro g
          have hg := congrArg (fun t => distribEquiv μ.cells n W t.1) (x.2 g)
          simp only [slAction, schurMap, LinearMap.coe_restrict_apply] at hg
          rw [distribEquiv_map, PiTensorProduct.map_id] at hg
          exact hg
        have hdecomp := eq_omegaVec_tmul_extractW μ.cells n hn e W _ hx_inv
        have hx_symm : youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W) x.1.1 = kμ • x.1.1 := by
          rcases x.1.2 with ⟨y, hy⟩
          have hc2 : (youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W)).comp
              (youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W)) =
              kμ • youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W) := by
            have h := congrArg (evalAlg μ ((Fin n → ℂ) ⊗[ℂ] W)) hkμ.2.1
            rw [map_mul, map_smul, evalAlg_young, Module.End.mul_eq_comp] at h
            exact h
          rw [← hy]
          simpa [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun hc2 y
        have hLHS : x.1.1 = (distribEquiv μ.cells n W).symm
            (omegaVec μ.cells n e ⊗ₜ[ℂ] extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1)) := by
          apply (distribEquiv μ.cells n W).injective
          rw [LinearEquiv.apply_symm_apply]
          exact hdecomp
        have hdu := dualYoung_conj_extract hm n rfl e W
          (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1))
        dsimp only at hdu
        have hLHS' : (distribEquiv (leftDiagram m).cells n W).symm
            (omegaVec (leftDiagram m).cells n e ⊗ₜ[ℂ]
              extractW (leftDiagram m).cells n e W (distribEquiv (leftDiagram m).cells n W x.1.1)) =
            x.1.1 := hLHS.symm
        have hdecomp' : (distribEquiv (leftDiagram m).cells n W) x.1.1 =
            omegaVec (leftDiagram m).cells n e ⊗ₜ[ℂ]
              extractW (leftDiagram m).cells n e W (distribEquiv (leftDiagram m).cells n W x.1.1) :=
          hdecomp
        rw [hLHS', hx_symm, map_smul, hdecomp'] at hdu
        have heq := congrArg (fun t => reidx (extractW μ.cells n e W t)) hdu
        rw [map_smul, extractW_omegaVec_tmul, extractW_omegaVec_tmul,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul] at heq
        change kμ • reidx (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1)) =
          dualYoungSymm ν W (reidx (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1))) at heq
        refine ⟨kμ⁻¹ • reidx (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1)), ?_⟩
        rw [map_smul, ← heq, smul_smul, inv_mul_cancel₀ hkμ.1, one_smul]⟩
    map_add' x y := by ext; simp [map_add]
    map_smul' c x := by ext; simp [map_smul] }

private noncomputable def midBwdMap (m : ℕ) (hm : 0 < m)
    (W : Type*) [AddCommGroup W] [Module ℂ W] :
    LinearMap.range (dualYoungSymm (rightDiagram m) W) →ₗ[ℂ] slInvariants m W :=
  let μ := leftDiagram m
  let ν := rightDiagram m
  let n := 2 * m - 1
  let e : μ.cells ≃ Fin n := (Fintype.equivFin μ.cells).trans (finCongr (card_cells_leftDiagram hm))
  let kν := Classical.choose (young_mul_self_coeff_ne_zero ν)
  have hkν := Classical.choose_spec (young_mul_self_coeff_ne_zero ν)
  { toFun := fun y =>
      let w₀ := (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).symm y.1
      let z := (distribEquiv μ.cells n W).symm (omegaVec μ.cells n e ⊗ₜ[ℂ] w₀)
      have hz_range : z ∈ schurFunctor μ ((Fin n → ℂ) ⊗[ℂ] W) := by
        have hy_symm : dualYoungSymm ν W y.1 = kν • y.1 := by
          rcases y.2 with ⟨u, hu⟩
          have hd2 : (dualYoungSymm ν W).comp (dualYoungSymm ν W) = kν • dualYoungSymm ν W := by
            have h := congrArg (evalAlg ν W) hkν.2.2
            rw [map_mul, map_smul, evalAlg_dualYoung, Module.End.mul_eq_comp] at h
            exact h
          rw [← hu]
          simpa [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun hd2 u
        have hdu := dualYoung_conj_extract hm n rfl e W w₀
        change distribEquiv μ.cells n W (youngSymm μ ((Fin n → ℂ) ⊗[ℂ] W) z) =
          omegaVec μ.cells n e ⊗ₜ[ℂ]
            ((PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).symm
              (dualYoungSymm ν W ((PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)) w₀))) at hdu
        rw [LinearEquiv.apply_symm_apply, hy_symm, map_smul, TensorProduct.tmul_smul,
          ← LinearEquiv.eq_symm_apply, map_smul] at hdu
        refine ⟨kν⁻¹ • z, ?_⟩
        rw [map_smul, hdu, smul_smul, inv_mul_cancel₀ hkν.1, one_smul]
      have hz_inv : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
          slAction m W g ⟨z, hz_range⟩ = ⟨z, hz_range⟩ := by
        intro g
        apply Subtype.ext
        simp only [slAction, schurMap, LinearMap.coe_restrict_apply]
        apply (distribEquiv μ.cells n W).injective
        rw [distribEquiv_map, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
          sl_omegaVec, PiTensorProduct.map_id, LinearMap.id_apply]
      ⟨⟨z, hz_range⟩, hz_inv⟩
    map_add' x y := by
      ext
      simp only [Submodule.coe_add, map_add, TensorProduct.tmul_add]
    map_smul' c x := by
      ext
      simp only [SetLike.val_smul, map_smul, TensorProduct.tmul_smul]
      rfl }

private noncomputable def mainEquiv (m : ℕ) (hm : 0 < m)
    (W : Type*) [AddCommGroup W] [Module ℂ W] :
    slInvariants m W ≃ₗ[ℂ] schurFunctor (rightDiagram m) W :=
  let μ := leftDiagram m
  let ν := rightDiagram m
  let n := 2 * m - 1
  have hn : 0 < n := by omega
  let e : μ.cells ≃ Fin n := (Fintype.equivFin μ.cells).trans (finCongr (card_cells_leftDiagram hm))
  let midEquiv : slInvariants m W ≃ₗ[ℂ] LinearMap.range (dualYoungSymm ν W) :=
    LinearEquiv.ofLinearMap (midFwdMap m hm W) (midBwdMap m hm W)
      (by
        ext y
        simp only [LinearMap.comp_apply, midFwdMap, midBwdMap, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, LinearEquiv.apply_symm_apply, extractW_omegaVec_tmul,
          LinearEquiv.coe_coe])
      (by
        ext x
        have hx_inv : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
            TensorProduct.map (PiTensorProduct.map (fun _ => Matrix.mulVecLin g.1)) LinearMap.id
              (distribEquiv μ.cells n W x.1.1) = distribEquiv μ.cells n W x.1.1 := by
          intro g
          have hg := congrArg (fun t => distribEquiv μ.cells n W t.1) (x.2 g)
          simp only [slAction, schurMap, LinearMap.coe_restrict_apply] at hg
          rw [distribEquiv_map, PiTensorProduct.map_id] at hg
          exact hg
        have hdecomp := eq_omegaVec_tmul_extractW μ.cells n hn e W _ hx_inv
        simp only [LinearMap.comp_apply, midBwdMap, midFwdMap, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply]
        apply (distribEquiv μ.cells n W).injective
        rw [LinearEquiv.apply_symm_apply]
        simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact hdecomp.symm)
  midEquiv.trans (schurDualEquiv ν W)

theorem OMA.solution : type_of% @OMA.S_mo_338767.main := by
  intro m hm
  refine ⟨fun W _ _ => mainEquiv m hm W, ?_⟩
  intro W W' _ _ _ _ f
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mainEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofLinearMap]
  let μ := leftDiagram m
  let ν := rightDiagram m
  let n := 2 * m - 1
  let e : μ.cells ≃ Fin n := (Fintype.equivFin μ.cells).trans (finCongr (card_cells_leftDiagram hm))
  let reidxW := (PiTensorProduct.reindex ℂ (fun _ => W) (swapCellEquiv hm)).toLinearMap
  let reidxW' := (PiTensorProduct.reindex ℂ (fun _ => W') (swapCellEquiv hm)).toLinearMap
  have hmap_eq :
      PiTensorProduct.map (fun _ : ν.cells => f) (midFwdMap m hm W x).1 =
        (midFwdMap m hm W' (slInvariantsMap m f x)).1 := by
    change PiTensorProduct.map (fun _ : ν.cells => f)
        (reidxW (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1))) =
      reidxW' (extractW μ.cells n e W' (distribEquiv μ.cells n W' (slInvariantsMap m f x).1.1))
    have h1 : (slInvariantsMap m f x).1.1 =
        PiTensorProduct.map (fun _ => TensorProduct.map LinearMap.id f) x.1.1 := by
      simp [slInvariantsMap, schurMap]
    rw [h1, distribEquiv_map, PiTensorProduct.map_id]
    have hextract : ∀ z : (⨂[ℂ] _ : μ.cells, (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : μ.cells, W),
        PiTensorProduct.map (fun _ => f) (extractW μ.cells n e W z) =
          extractW μ.cells n e W' (TensorProduct.map LinearMap.id (PiTensorProduct.map (fun _ => f)) z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [extractW, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, map_smul]
      | add z1 z2 hz1 hz2 => simp [map_add, hz1, hz2]
    have hreidx := LinearMap.congr_fun
      (PiTensorProduct.map_comp_reindex_eq (fun _ : μ.cells => f) (swapCellEquiv hm))
      (extractW μ.cells n e W (distribEquiv μ.cells n W x.1.1))
    simp only [LinearMap.comp_apply] at hreidx
    rw [hreidx, hextract]
  have hnat := schurDualEquiv_natural ν f (midFwdMap m hm W x)
    (hmap_eq ▸ (midFwdMap m hm W' (slInvariantsMap m f x)).2)
  have hsub : (⟨PiTensorProduct.map (fun _ : ν.cells => f) (midFwdMap m hm W x).1,
      hmap_eq ▸ (midFwdMap m hm W' (slInvariantsMap m f x)).2⟩ :
      LinearMap.range (dualYoungSymm ν W')) = midFwdMap m hm W' (slInvariantsMap m f x) :=
    Subtype.ext hmap_eq
  rw [← hnat, hsub]

end MainEquivalence
