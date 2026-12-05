import OMAStatements.S_mo_478118
import Mathlib

/-!
# Proof for mo-478118: Quotient of GL(n, ℝ) by row permutations

Proves that the finite group `Equiv.Perm (Fin n)` acts continuously, smoothly (linearly on the
ambient matrix space), and freely on `InvertibleMatrix n = {A : Mat n // A.det ≠ 0}`. Hence:
1. Every matrix has an open neighborhood whose `S_n`-translates are pairwise disjoint, giving
   `IsCoveringMap (Quotient.mk (rowSetoid n))`.
2. Separating finite orbits in the Hausdorff space `InvertibleMatrix n` yields Hausdorffness of the
   quotient, and pushing forward a countable basis via the open quotient map gives second countability.
3. `Module.finrank ℝ (Mat n) = n * n`.
4. Local inverses of the quotient map composed with the ambient embedding define a smooth atlas on
   the quotient whose transition maps locally coincide with linear row-permutation maps.
-/

open OMA.S_mo_478118 Matrix
open scoped Matrix.Norms.Elementwise

private def permuteLM (n : ℕ) (σ : Equiv.Perm (Fin n)) : Mat n →ₗ[ℝ] Mat n where
  toFun A := A.submatrix σ.symm id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def permuteCLM (n : ℕ) (σ : Equiv.Perm (Fin n)) : Mat n →L[ℝ] Mat n :=
  (permuteLM n σ).toContinuousLinearMap

private lemma permuteCLM_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mat n) :
    permuteCLM n σ A = A.submatrix σ.symm id :=
  rfl

private lemma permute_one {n : ℕ} (A : InvertibleMatrix n) : permute 1 A = A := by
  apply Subtype.ext
  rfl

private lemma permute_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    permute (τ * σ) A = permute τ (permute σ A) := by
  apply Subtype.ext
  rfl

private lemma permute_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    permute σ.symm (permute σ A) = A := by
  rw [← permute_mul]
  change permute (σ⁻¹ * σ) A = A
  rw [inv_mul_cancel, permute_one]

private lemma permute_continuous {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permute σ : InvertibleMatrix n → InvertibleMatrix n) := by
  refine Continuous.subtype_mk ?_ _
  exact (permuteCLM n σ).continuous.comp continuous_subtype_val

private noncomputable def permuteHomeo {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    InvertibleMatrix n ≃ₜ InvertibleMatrix n where
  toFun := permute σ
  invFun := permute σ.symm
  left_inv := permute_symm σ
  right_inv A := by simpa using permute_symm σ.symm A
  continuous_toFun := permute_continuous σ
  continuous_invFun := permute_continuous σ.symm

private lemma permute_free {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : InvertibleMatrix n}
    (h : permute σ A = A) : σ = 1 := by
  by_contra hne
  have hsymm : σ.symm ≠ 1 := fun hs => hne (Equiv.ext fun i => by
    have h1 := congrArg (fun f : Equiv.Perm (Fin n) => f (σ i)) hs
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply] at h1
    simp [h1.symm])
  have hex : ∃ i : Fin n, σ.symm i ≠ i := by
    by_contra hall
    push Not at hall
    exact hsymm (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hrow : A.val (σ.symm i) = A.val i := by
    funext j
    exact congrArg (fun (B : InvertibleMatrix n) => B.val i j) h
  exact A.property (Matrix.det_zero_of_row_eq hi hrow)

private lemma q_preimage_image {n : ℕ} (U : Set (InvertibleMatrix n)) :
    Quotient.mk (rowSetoid n) ⁻¹' (Quotient.mk (rowSetoid n) '' U) =
      ⋃ σ : Equiv.Perm (Fin n), permute σ '' U := by
  ext B
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨A, hA, hAB⟩
    obtain ⟨σ, rfl⟩ := Quotient.exact hAB
    exact ⟨σ, A, hA, rfl⟩
  · rintro ⟨σ, A, hA, rfl⟩
    exact ⟨A, hA, Quotient.sound ⟨σ, rfl⟩⟩

private lemma q_isOpenMap {n : ℕ} :
    IsOpenMap (Quotient.mk (rowSetoid n) : InvertibleMatrix n → Quotient (rowSetoid n)) := by
  intro U hU
  have hqm : Topology.IsQuotientMap (Quotient.mk (rowSetoid n)) :=
    @isQuotientMap_quotient_mk' _ _ (rowSetoid n)
  rw [← hqm.isOpen_preimage, q_preimage_image]
  refine isOpen_iUnion fun σ => ?_
  exact (permuteHomeo σ).isOpenMap U hU

private lemma det_ne_zero_isOpen {n : ℕ} : IsOpen {M : Mat n | M.det ≠ 0} :=
  isOpen_ne.preimage continuous_id.matrix_det

private lemma val_image_isOpen {n : ℕ} {U : Set (InvertibleMatrix n)} (hU : IsOpen U) :
    IsOpen (Subtype.val '' U : Set (Mat n)) := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨W, hW, rfl⟩
  have heq : (Subtype.val '' (Subtype.val ⁻¹' W : Set (InvertibleMatrix n))) =
      W ∩ {M : Mat n | M.det ≠ 0} := by
    ext M
    constructor
    · rintro ⟨⟨M', hdet⟩, hW', rfl⟩
      exact ⟨hW', hdet⟩
    · rintro ⟨hW', hdet⟩
      exact ⟨⟨M, hdet⟩, hW', rfl⟩
  rw [heq]
  exact hW.inter det_ne_zero_isOpen

private lemma exists_disjointNbhd {n : ℕ} (A : InvertibleMatrix n) :
    ∃ U : Set (InvertibleMatrix n),
      A ∈ U ∧ IsOpen U ∧ ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → Disjoint U (permute σ '' U) := by
  have hsep : ∀ σ : Equiv.Perm (Fin n),
      ∃ W V : Set (InvertibleMatrix n),
        A ∈ W ∧ IsOpen W ∧ (σ ≠ 1 → permute σ A ∈ V ∧ IsOpen V ∧ Disjoint W V) := by
    intro σ
    by_cases hσ : σ = 1
    · refine ⟨Set.univ, Set.univ, Set.mem_univ A, isOpen_univ, fun h => False.elim (h hσ)⟩
    · have hne : A ≠ permute σ A := fun h => hσ (permute_free h.symm)
      obtain ⟨W, V, hW, hV, hAW, hσV, hdisj⟩ := t2_separation hne
      exact ⟨W, V, hAW, hW, fun _ => ⟨hσV, hV, hdisj⟩⟩
  choose W V hAW hWopen hrest using hsep
  let U : Set (InvertibleMatrix n) :=
    ⋂ σ : Equiv.Perm (Fin n),
      if hσ : σ ≠ 1 then W σ ∩ permute σ ⁻¹' V σ else Set.univ
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, Set.mem_iInter]
    intro σ
    by_cases hσ : σ ≠ 1
    · rw [dif_pos hσ]
      exact ⟨hAW σ, (hrest σ hσ).1⟩
    · rw [dif_neg hσ]
      exact Set.mem_univ A
  · refine isOpen_iInter_of_finite fun σ => ?_
    by_cases hσ : σ ≠ 1
    · rw [dif_pos hσ]
      exact (hWopen σ).inter ((permute_continuous σ).isOpen_preimage _ (hrest σ hσ).2.1)
    · rw [dif_neg hσ]
      exact isOpen_univ
  · intro σ hσ
    rw [Set.disjoint_left]
    rintro B hBU ⟨C, hCU, rfl⟩
    have hBW : permute σ C ∈ W σ := by
      have h1 := Set.mem_iInter.mp hBU σ
      rw [dif_pos hσ] at h1
      exact h1.1
    have hCV : permute σ C ∈ V σ := by
      have h2 := Set.mem_iInter.mp hCU σ
      rw [dif_pos hσ] at h2
      exact h2.2
    exact (hrest σ hσ).2.2.le_bot ⟨hBW, hCV⟩

private lemma disjointNbhd_disjoint_of_ne {n : ℕ} {U : Set (InvertibleMatrix n)}
    (hdisj : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → Disjoint U (permute σ '' U))
    {σ τ : Equiv.Perm (Fin n)} (hst : σ ≠ τ) :
    Disjoint (permute σ '' U) (permute τ '' U) := by
  rw [Set.disjoint_left]
  rintro _ ⟨A, hA, rfl⟩ ⟨B, hB, hAB⟩
  have h1 : permute (τ⁻¹ * σ) A = B := by
    rw [permute_mul, ← hAB]
    change permute τ.symm (permute τ B) = B
    exact permute_symm τ B
  have hne : τ⁻¹ * σ ≠ 1 := by
    intro h
    apply hst
    exact (inv_mul_eq_one.mp h).symm
  exact (hdisj _ hne).le_bot ⟨hB, A, hA, h1⟩

private lemma disjointNbhd_injOn {n : ℕ} {U : Set (InvertibleMatrix n)}
    (hdisj : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → Disjoint U (permute σ '' U)) :
    Set.InjOn (Quotient.mk (rowSetoid n)) U := by
  intro A hA B hB hq
  obtain ⟨σ, rfl⟩ := Quotient.exact hq
  by_cases hσ : σ = 1
  · subst hσ; exact permute_one A
  · exact False.elim ((hdisj σ hσ).le_bot ⟨hB, A, hA, rfl⟩)

private noncomputable def localQuotHomeo {n : ℕ} (U : Set (InvertibleMatrix n))
    (hU : IsOpen U) (hinj : Set.InjOn (Quotient.mk (rowSetoid n)) U) :
    U ≃ₜ (Quotient.mk (rowSetoid n) '' U : Set (Quotient (rowSetoid n))) :=
  let q := Quotient.mk (rowSetoid n)
  let toF : U → (q '' U : Set (Quotient (rowSetoid n))) := fun u => ⟨q u.1, u.1, u.2, rfl⟩
  let invF : (q '' U : Set (Quotient (rowSetoid n))) → U := fun v =>
    ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
  { toFun := toF
    invFun := invF
    left_inv := fun u => by
      apply Subtype.ext
      apply hinj (Classical.choose_spec (toF u).2).1 u.2
      exact (Classical.choose_spec (toF u).2).2
    right_inv := fun v => by
      apply Subtype.ext
      exact (Classical.choose_spec v.2).2
    continuous_toFun := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      rw [continuous_def]
      intro S hS
      have hS_open_M : IsOpen (Subtype.val '' S : Set (InvertibleMatrix n)) := by
        rw [isOpen_induced_iff] at hS
        rcases hS with ⟨W, hW, rfl⟩
        have heq : (Subtype.val '' (Subtype.val ⁻¹' W : Set U)) = W ∩ U := by
          ext B
          constructor
          · rintro ⟨⟨B', hB'U⟩, hW', rfl⟩; exact ⟨hW', hB'U⟩
          · rintro ⟨hW', hB'U⟩; exact ⟨⟨B, hB'U⟩, hW', rfl⟩
        rw [heq]
        exact hW.inter hU
      have hpre : invF ⁻¹' S = Subtype.val ⁻¹' (q '' (Subtype.val '' S)) := by
        ext v
        constructor
        · intro hv
          refine ⟨(invF v).1, ⟨invF v, hv, rfl⟩, ?_⟩
          exact (Classical.choose_spec v.2).2
        · rintro ⟨B, ⟨u, hu, rfl⟩, hqv⟩
          have hu_eq : invF v = u := by
            apply Subtype.ext
            apply hinj (Classical.choose_spec v.2).1 u.2
            exact (Classical.choose_spec v.2).2.trans hqv.symm
          change invF v ∈ S
          rwa [hu_eq]
      rw [hpre]
      exact (q_isOpenMap _ hS_open_M).preimage continuous_subtype_val }

private lemma covering_quot {n : ℕ} : IsCoveringMap (Quotient.mk (rowSetoid n)) := by
  let q := Quotient.mk (rowSetoid n)
  intro x
  obtain ⟨A, hA_eq⟩ := Quotient.exists_rep x
  obtain ⟨U, hAU, hUopen, hdisj⟩ := exists_disjointNbhd A
  have hinj := disjointNbhd_injOn hdisj
  let V : Set (Quotient (rowSetoid n)) := q '' U
  let I : Type := ↑(q ⁻¹' {x})
  have hfib_eq : ∀ y : I, ∃ σ : Equiv.Perm (Fin n), permute σ A = y.1 := by
    intro y
    have hy : q y.1 = q A := y.2.trans hA_eq.symm
    obtain ⟨τ, hτ⟩ := Quotient.exact hy
    exact ⟨τ.symm, by rw [← hτ, permute_symm]⟩
  let e_fib : Equiv.Perm (Fin n) ≃ I :=
    { toFun := fun σ => ⟨permute σ A, by
        change q (permute σ A) = x
        rw [← hA_eq]
        exact Quotient.sound ⟨σ.symm, permute_symm σ A⟩⟩
      invFun := fun y => Classical.choose (hfib_eq y)
      left_inv := fun σ => by
        have hy_mem : permute σ A ∈ q ⁻¹' {x} := by
          change q (permute σ A) = x
          rw [← hA_eq]
          exact Quotient.sound ⟨σ.symm, permute_symm σ A⟩
        change Classical.choose (hfib_eq ⟨permute σ A, hy_mem⟩) = σ
        have hspec : permute (Classical.choose (hfib_eq ⟨permute σ A, hy_mem⟩)) A = permute σ A :=
          Classical.choose_spec (hfib_eq ⟨permute σ A, hy_mem⟩)
        have hfix : permute (σ⁻¹ * Classical.choose (hfib_eq ⟨permute σ A, hy_mem⟩)) A = A := by
          rw [permute_mul, hspec]
          change permute σ.symm (permute σ A) = A
          exact permute_symm σ A
        have heq := permute_free hfix
        exact (inv_mul_eq_one.mp heq).symm
      right_inv := fun y => Subtype.ext (Classical.choose_spec (hfib_eq y)) }
  have : Finite I := Finite.of_equiv _ e_fib
  have : DiscreteTopology I := Finite.instDiscreteTopology
  let _instPermTop : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  have hV_open : IsOpen V := q_isOpenMap U hUopen
  have hqV_open : IsOpen (q ⁻¹' V) := continuous_quotient_mk'.isOpen_preimage V hV_open
  refine ⟨inferInstance, V, ⟨A, hAU, hA_eq⟩, hV_open, hqV_open, ?_⟩
  let φ : U ≃ₜ V := localQuotHomeo U hUopen hinj
  have hy_exists : ∀ y : ↑(q ⁻¹' V), ∃ p : V × Equiv.Perm (Fin n), permute p.2 (φ.symm p.1).1 = y.1 := by
    intro y
    have hy' : y.1 ∈ ⋃ σ : Equiv.Perm (Fin n), permute σ '' U := by
      rw [← q_preimage_image]; exact y.2
    rw [Set.mem_iUnion] at hy'
    obtain ⟨σ, C, hCU, hCy⟩ := hy'
    refine ⟨(φ ⟨C, hCU⟩, σ), ?_⟩
    dsimp only
    rw [φ.symm_apply_apply ⟨C, hCU⟩]
    exact hCy
  let toG : V × Equiv.Perm (Fin n) → ↑(q ⁻¹' V) := fun p =>
    ⟨permute p.2 (φ.symm p.1).1, by
      change q (permute p.2 (φ.symm p.1).1) ∈ V
      have hq1 : q (permute p.2 (φ.symm p.1).1) = q (φ.symm p.1).1 :=
        Quotient.sound ⟨p.2.symm, permute_symm p.2 _⟩
      rw [hq1]
      exact ⟨(φ.symm p.1).1, (φ.symm p.1).2, rfl⟩⟩
  let G : (V × Equiv.Perm (Fin n)) ≃ₜ ↑(q ⁻¹' V) :=
    { toFun := toG
      invFun := fun y => Classical.choose (hy_exists y)
      left_inv := fun ⟨v, σ⟩ => by
        have hspec := Classical.choose_spec (hy_exists (toG (v, σ)))
        set p := Classical.choose (hy_exists (toG (v, σ)))
        change permute p.2 (φ.symm p.1).1 = permute σ (φ.symm v).1 at hspec
        have hp_eq : p.2 = σ := by
          by_contra hne
          exact (disjointNbhd_disjoint_of_ne hdisj hne).le_bot
            ⟨⟨(φ.symm p.1).1, (φ.symm p.1).2, rfl⟩,
             ⟨(φ.symm v).1, (φ.symm v).2, hspec.symm⟩⟩
        have hC_eq : (φ.symm p.1).1 = (φ.symm v).1 := by
          rw [hp_eq] at hspec
          exact (permuteHomeo σ).injective hspec
        have hv_eq : p.1 = v := by
          apply φ.symm.injective
          exact Subtype.ext hC_eq
        exact Prod.ext hv_eq hp_eq
      right_inv := fun y => Subtype.ext (Classical.choose_spec (hy_exists y))
      continuous_toFun := by
        rw [continuous_def]
        intro W hW
        have hpre : toG ⁻¹' W =
            ⋃ σ : Equiv.Perm (Fin n), ((fun v : V => toG (v, σ)) ⁻¹' W) ×ˢ {σ} := by
          ext ⟨v, σ⟩
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
          constructor
          · intro hv; exact ⟨σ, hv, rfl⟩
          · rintro ⟨τ, hτ, rfl⟩; exact hτ
        rw [hpre]
        refine isOpen_iUnion fun σ => ?_
        have hcontσ : Continuous (fun v : V => toG (v, σ)) :=
          ((permute_continuous σ).comp (continuous_subtype_val.comp φ.symm.continuous)).subtype_mk _
        exact (hcontσ.isOpen_preimage W hW).prod (isOpen_discrete {σ})
      continuous_invFun := by
        rw [continuous_def]
        intro S hS
        have him : (fun y : ↑(q ⁻¹' V) => Classical.choose (hy_exists y)) ⁻¹' S = toG '' S := by
          ext y
          constructor
          · intro hy
            refine ⟨Classical.choose (hy_exists y), hy, ?_⟩
            exact Subtype.ext (Classical.choose_spec (hy_exists y))
          · rintro ⟨p, hp, rfl⟩
            have hspec := Classical.choose_spec (hy_exists (toG p))
            have heq : Classical.choose (hy_exists (toG p)) = p := by
              set p' := Classical.choose (hy_exists (toG p))
              have hp2 : p'.2 = p.2 := by
                by_contra hne
                exact (disjointNbhd_disjoint_of_ne hdisj hne).le_bot
                  ⟨⟨(φ.symm p'.1).1, (φ.symm p'.1).2, rfl⟩,
                   ⟨(φ.symm p.1).1, (φ.symm p.1).2, hspec.symm⟩⟩
              have hC : (φ.symm p'.1).1 = (φ.symm p.1).1 := by
                rw [hp2] at hspec
                exact (permuteHomeo p.2).injective hspec
              exact Prod.ext (φ.symm.injective (Subtype.ext hC)) hp2
            change Classical.choose (hy_exists (toG p)) ∈ S
            rwa [heq]
        rw [him]
        have him2 : toG '' S =
            ⋃ σ : Equiv.Perm (Fin n),
              Subtype.val ⁻¹' (permute σ '' (Subtype.val '' (φ.symm '' {v : V | (v, σ) ∈ S}))) := by
          ext y
          constructor
          · rintro ⟨⟨v, σ⟩, hvσ, hvy⟩
            refine Set.mem_iUnion.mpr ⟨σ, (φ.symm v).1, ⟨φ.symm v, ⟨v, hvσ, rfl⟩, rfl⟩, ?_⟩
            exact congrArg Subtype.val hvy
          · intro hy
            rw [Set.mem_iUnion] at hy
            obtain ⟨σ, C, ⟨u, ⟨v, hvσ, rfl⟩, rfl⟩, hCy⟩ := hy
            exact ⟨(v, σ), hvσ, Subtype.ext hCy⟩
        rw [him2]
        refine isOpen_iUnion fun σ => ?_
        have hslice : IsOpen {v : V | (v, σ) ∈ S} :=
          (continuous_id.prodMk continuous_const).isOpen_preimage S hS
        have hopen_U : IsOpen (φ.symm '' {v : V | (v, σ) ∈ S}) :=
          φ.symm.isOpenMap _ hslice
        have hopen_M : IsOpen (Subtype.val '' (φ.symm '' {v : V | (v, σ) ∈ S}) : Set (InvertibleMatrix n)) := by
          rw [isOpen_induced_iff] at hopen_U
          rcases hopen_U with ⟨W, hW, hWU⟩
          have heq : Subtype.val '' (φ.symm '' {v : V | (v, σ) ∈ S}) = W ∩ U := by
            rw [← hWU]
            ext B
            constructor
            · rintro ⟨⟨B', hB'U⟩, hW', rfl⟩; exact ⟨hW', hB'U⟩
            · rintro ⟨hW', hB'U⟩; exact ⟨⟨B, hB'U⟩, hW', rfl⟩
          rw [heq]
          exact hW.inter hUopen
        exact ((permuteHomeo σ).isOpenMap _ hopen_M).preimage continuous_subtype_val }
  let e_fib_homeo : Equiv.Perm (Fin n) ≃ₜ I :=
    { toEquiv := e_fib
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let H : ↑(q ⁻¹' V) ≃ₜ (V × I) :=
    G.symm.trans (Homeomorph.prodCongr (Homeomorph.refl V) e_fib_homeo)
  refine ⟨H, fun y => ?_⟩
  obtain ⟨⟨v, σ⟩, rfl⟩ := G.surjective y
  have hGs : G.symm (G (v, σ)) = (v, σ) := G.left_inv (v, σ)
  change (Homeomorph.prodCongr (Homeomorph.refl V) e_fib_homeo (G.symm (G (v, σ)))).1.1 =
    q (G (v, σ)).1
  rw [hGs]
  have hqv : q (permute σ (φ.symm v).1) = q (φ.symm v).1 :=
    Quotient.sound ⟨σ.symm, permute_symm σ _⟩
  change v.1 = q (permute σ (φ.symm v).1)
  rw [hqv]
  exact (Classical.choose_spec v.2).2.symm

private lemma t2_quot {n : ℕ} : T2Space (Quotient (rowSetoid n)) := by
  let q := Quotient.mk (rowSetoid n)
  refine ⟨fun {x y} hxy => ?_⟩
  obtain ⟨A, rfl⟩ := Quotient.exists_rep x
  obtain ⟨B, rfl⟩ := Quotient.exists_rep y
  have hsep : ∀ σ : Equiv.Perm (Fin n),
      ∃ U V : Set (InvertibleMatrix n),
        permute σ A ∈ U ∧ B ∈ V ∧ IsOpen U ∧ IsOpen V ∧ Disjoint U V := by
    intro σ
    have hne : permute σ A ≠ B := fun h => hxy (Quotient.sound ⟨σ, h⟩)
    obtain ⟨U, V, hU, hV, hAU, hBV, hdisj⟩ := t2_separation hne
    exact ⟨U, V, hAU, hBV, hU, hV, hdisj⟩
  choose U V hAU hBV hUopen hVopen hdisj using hsep
  let U' : Set (InvertibleMatrix n) := ⋂ σ : Equiv.Perm (Fin n), permute σ ⁻¹' U σ
  let V' : Set (InvertibleMatrix n) := ⋂ σ : Equiv.Perm (Fin n), V σ
  have hU'open : IsOpen U' :=
    isOpen_iInter_of_finite fun σ => (permute_continuous σ).isOpen_preimage _ (hUopen σ)
  have hV'open : IsOpen V' := isOpen_iInter_of_finite hVopen
  refine ⟨q '' U', q '' V', q_isOpenMap U' hU'open, q_isOpenMap V' hV'open,
    ⟨A, Set.mem_iInter.mpr hAU, rfl⟩, ⟨B, Set.mem_iInter.mpr hBV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨C, hCU, rfl⟩ ⟨D, hDV, hCD⟩
  obtain ⟨σ, hσ⟩ := Quotient.exact hCD.symm
  have hC_Uσ : permute σ C ∈ U σ := Set.mem_iInter.mp hCU σ
  have hD_Vσ : D ∈ V σ := Set.mem_iInter.mp hDV σ
  rw [hσ] at hC_Uσ
  exact (hdisj σ).le_bot ⟨hC_Uσ, hD_Vσ⟩

private lemma secondCountable_quot {n : ℕ} :
    SecondCountableTopology (Quotient (rowSetoid n)) := by
  let L₁ : Mat n →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun M i j => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L₂ : (Fin n → Fin n → ℝ) →ₗ[ℝ] Mat n :=
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e_mat : Mat n ≃ₜ (Fin n → Fin n → ℝ) :=
    { toFun := L₁
      invFun := L₂
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := L₁.toContinuousLinearMap.continuous
      continuous_invFun := L₂.toContinuousLinearMap.continuous }
  have hscM : SecondCountableTopology (Mat n) := e_mat.isInducing.secondCountableTopology
  have hscInv : SecondCountableTopology (InvertibleMatrix n) := by
    haveI : SecondCountableTopology (Mat n) := hscM
    exact (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : InvertibleMatrix n → Mat n)).secondCountableTopology
  let q := Quotient.mk (rowSetoid n)
  let B := @TopologicalSpace.countableBasis (InvertibleMatrix n) _ hscInv
  have hB_count : B.Countable := @TopologicalSpace.countable_countableBasis (InvertibleMatrix n) _ hscInv
  have hB_basis := @TopologicalSpace.isBasis_countableBasis (InvertibleMatrix n) _ hscInv
  let B' : Set (Set (Quotient (rowSetoid n))) := (fun s => q '' s) '' B
  have hB'_basis : TopologicalSpace.IsTopologicalBasis B' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact q_isOpenMap s (hB_basis.isOpen hs)
    · intro x u hxu hu
      obtain ⟨A, rfl⟩ := Quotient.exists_rep x
      have hqpre : IsOpen (q ⁻¹' u) := hu.preimage continuous_quotient_mk'
      obtain ⟨s, hsB, hAs, hsu⟩ := hB_basis.exists_subset_of_mem_open hxu hqpre
      refine ⟨q '' s, ⟨s, hsB, rfl⟩, ⟨A, hAs, rfl⟩, ?_⟩
      rintro _ ⟨C, hCs, rfl⟩
      exact hsu hCs
  exact hB'_basis.secondCountableTopology (hB_count.image _)

open Classical in
private noncomputable def quotChart {n : ℕ} (x : Quotient (rowSetoid n)) :
    OpenPartialHomeomorph (Quotient (rowSetoid n)) (Mat n) :=
  let q := Quotient.mk (rowSetoid n)
  let A : InvertibleMatrix n := Classical.choose (Quotient.exists_rep x)
  let U : Set (InvertibleMatrix n) := Classical.choose (exists_disjointNbhd A)
  have hU_spec := Classical.choose_spec (exists_disjointNbhd A)
  have hUopen : IsOpen U := hU_spec.2.1
  have hinj : Set.InjOn q U := disjointNbhd_injOn hU_spec.2.2
  let φ : U ≃ₜ (q '' U : Set (Quotient (rowSetoid n))) := localQuotHomeo U hUopen hinj
  { toFun := fun y => if hy : y ∈ q '' U then (φ.symm ⟨y, hy⟩).1.1 else 0
    invFun := fun M => if hdet : M.det ≠ 0 then q ⟨M, hdet⟩ else x
    source := q '' U
    target := Subtype.val '' U
    map_source' := fun y hy => by
      refine ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, ?_⟩
      rw [dif_pos hy]
    map_target' := fun M ⟨B, hBU, hBM⟩ => by
      have hdet : M.det ≠ 0 := hBM ▸ B.property
      rw [dif_pos hdet]
      refine ⟨B, hBU, ?_⟩
      apply Quotient.sound
      exact ⟨1, by rw [permute_one]; exact Subtype.ext hBM⟩
    left_inv' := fun y hy => by
      rw [dif_pos hy]
      have hdet : (φ.symm ⟨y, hy⟩).1.1.det ≠ 0 := (φ.symm ⟨y, hy⟩).1.property
      rw [dif_pos hdet]
      have hsub : (⟨(φ.symm ⟨y, hy⟩).1.1, hdet⟩ : InvertibleMatrix n) = (φ.symm ⟨y, hy⟩).1 :=
        Subtype.ext rfl
      rw [hsub]
      have hright := φ.right_inv ⟨y, hy⟩
      exact congrArg Subtype.val hright
    right_inv' := fun M ⟨B, hBU, hBM⟩ => by
      have hdet : M.det ≠ 0 := hBM ▸ B.property
      rw [dif_pos hdet]
      have hqmem : q ⟨M, hdet⟩ ∈ q '' U :=
        ⟨B, hBU, Quotient.sound ⟨1, by rw [permute_one]; exact Subtype.ext hBM⟩⟩
      rw [dif_pos hqmem]
      have heq : (⟨M, hdet⟩ : InvertibleMatrix n) = B := Subtype.ext hBM.symm
      have hinv : φ.symm ⟨q ⟨M, hdet⟩, hqmem⟩ = ⟨B, hBU⟩ := by
        apply φ.injective
        rw [φ.apply_symm_apply]
        apply Subtype.ext
        exact congrArg q heq
      rw [hinv, hBM]
    open_source := q_isOpenMap U hUopen
    open_target := val_image_isOpen hUopen
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrest : (q '' U).domRestrict (fun y => if hy : y ∈ q '' U then (φ.symm ⟨y, hy⟩).1.1 else 0) =
          fun y : (q '' U : Set (Quotient (rowSetoid n))) => (φ.symm y).1.1 := by
        funext y; exact dif_pos y.2
      rw [hrest]
      exact continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous)
    continuousOn_invFun := by
      have hsub : (Subtype.val '' U : Set (Mat n)) ⊆ {M : Mat n | M.det ≠ 0} := by
        rintro M ⟨B, _, rfl⟩; exact B.property
      refine ContinuousOn.mono ?_ hsub
      rw [continuousOn_iff_continuous_domRestrict]
      have hrest : {M : Mat n | M.det ≠ 0}.domRestrict (fun M : Mat n => if hdet : M.det ≠ 0 then q ⟨M, hdet⟩ else x) =
          fun M : {M : Mat n | M.det ≠ 0} => q M := by
        funext M; exact dif_pos M.2
      rw [hrest]
      exact continuous_quotient_mk' }

open Classical in
/-- Proof of `OMA.S_mo_478118.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  refine ⟨covering_quot, t2_quot, secondCountable_quot, ?_, ?_⟩
  · rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  · let C : ChartedSpace (Mat n) (Quotient (rowSetoid n)) :=
      { atlas := Set.range quotChart
        chartAt := quotChart
        mem_chart_source := fun x => by
          dsimp [quotChart]
          let A := Classical.choose (Quotient.exists_rep x)
          have hA_eq : Quotient.mk (rowSetoid n) A = x := Classical.choose_spec (Quotient.exists_rep x)
          have hAU : A ∈ Classical.choose (exists_disjointNbhd A) :=
            (Classical.choose_spec (exists_disjointNbhd A)).1
          exact ⟨A, hAU, hA_eq⟩
        chart_mem_atlas := fun x => ⟨x, rfl⟩ }
    refine ⟨C, ?_⟩
    rintro e ⟨x, rfl⟩ e' ⟨y, rfl⟩ M hM
    let q := Quotient.mk (rowSetoid n)
    let A := Classical.choose (Quotient.exists_rep x)
    let U := Classical.choose (exists_disjointNbhd A)
    have hUopen : IsOpen U := (Classical.choose_spec (exists_disjointNbhd A)).2.1
    let A' := Classical.choose (Quotient.exists_rep y)
    let U' := Classical.choose (exists_disjointNbhd A')
    have hU'open : IsOpen U' := (Classical.choose_spec (exists_disjointNbhd A')).2.1
    have hM_tgt : M ∈ (quotChart x).target := hM.1
    have hM_src : (quotChart x).symm M ∈ (quotChart y).source := hM.2
    dsimp only [quotChart] at hM_tgt
    obtain ⟨B, hBU, hBM⟩ := hM_tgt
    have hdetM : M.det ≠ 0 := hBM ▸ B.property
    have hsymm_eq : (quotChart x).symm M = q B := by
      change (if hdet : M.det ≠ 0 then q ⟨M, hdet⟩ else x) = q B
      rw [dif_pos hdetM]
      exact Quotient.sound ⟨1, by rw [permute_one]; exact Subtype.ext hBM.symm⟩
    rw [hsymm_eq] at hM_src
    dsimp only [quotChart] at hM_src
    obtain ⟨C', hC'U', hBC'⟩ := hM_src
    obtain ⟨σ, hσ⟩ := Quotient.exact hBC'.symm
    let O : Set (Mat n) := Subtype.val '' (U ∩ permute σ ⁻¹' U')
    have hO_open : IsOpen O :=
      val_image_isOpen (hUopen.inter ((permute_continuous σ).isOpen_preimage U' hU'open))
    have hMO : M ∈ O := ⟨B, ⟨hBU, by change permute σ B ∈ U'; rwa [hσ]⟩, hBM⟩
    have hev : ((quotChart x).symm.trans (quotChart y)) =ᶠ[nhds M] permuteCLM n σ := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hO_open.mem_nhds hMO, fun M' hM' => ?_⟩
      obtain ⟨B', ⟨hB'U, hB'U'⟩, hB'M'⟩ := hM'
      have hdetM' : M'.det ≠ 0 := hB'M' ▸ B'.property
      change (quotChart y) ((quotChart x).symm M') = permuteCLM n σ M'
      have h1 : (quotChart x).symm M' = q (permute σ B') := by
        change (if hdet : M'.det ≠ 0 then q ⟨M', hdet⟩ else x) = q (permute σ B')
        rw [dif_pos hdetM']
        have hsub : (⟨M', hdetM'⟩ : InvertibleMatrix n) = B' := Subtype.ext hB'M'.symm
        rw [hsub]
        exact Quotient.sound ⟨σ, rfl⟩
      rw [h1]
      have hinj' : Set.InjOn q U' := disjointNbhd_injOn (Classical.choose_spec (exists_disjointNbhd A')).2.2
      let φ' := localQuotHomeo U' hU'open hinj'
      have hqmem : q (permute σ B') ∈ q '' U' := ⟨permute σ B', hB'U', rfl⟩
      change (if hy : q (permute σ B') ∈ q '' U' then (φ'.symm ⟨q (permute σ B'), hy⟩).1.1 else 0) =
        permuteCLM n σ M'
      rw [dif_pos hqmem]
      have hleft := φ'.symm_apply_apply ⟨permute σ B', hB'U'⟩
      have hφeq : φ' ⟨permute σ B', hB'U'⟩ = ⟨q (permute σ B'), hqmem⟩ := rfl
      rw [hφeq] at hleft
      rw [congrArg (fun u : U' => u.1.1) hleft]
      rw [← hB'M']
      rfl
    exact ((permuteCLM n σ).contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
