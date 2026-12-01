import OMAStatements.S_mo_134660

namespace MO134660

open OMA.S_mo_134660
open CategoryTheory TopologicalSpace Opposite Limits
open scoped Classical

private def β : unitIntervalTop := ⟨0, by norm_num⟩

private noncomputable def J (n : ℕ) : unitIntervalTop :=
  ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma φ (n : ℕ) : (0 : ℝ) < (J n).1 := by
  dsimp [J]
  positivity

private lemma υ (n : ℕ) : J n ≠ β := by
  intro h
  have := congrArg Subtype.val h
  dsimp [J, β] at this
  exact (div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' this

private lemma ν : StrictAnti (fun n => (J n).1) := by
  intro a b hab
  dsimp [J]
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)

private lemma ζ {a b : ℕ} (h : a ≠ b) : (J a).1 ≠ (J b).1 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (ν hlt).ne'
  · exact absurd rfl h
  · exact (ν hgt).ne

private def Y : Set unitIntervalTop := {β} ∪ Set.range J

private lemma K : β ∈ Y := Or.inl rfl

private lemma B (n : ℕ) : J n ∈ Y := Or.inr ⟨n, rfl⟩

private abbrev ε (U : Opens unitIntervalTop) : Type :=
  {y : Y // y.1 ∈ (U : Set unitIntervalTop)}

private noncomputable abbrev ω (U : Opens unitIntervalTop) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (LocallyConstant (ε U) ℚ)

private noncomputable def η {U V : Opens unitIntervalTop} (h : V ≤ U) :
    ω U ⟶ ω V :=
  ModuleCat.ofHom
    { toFun := fun f =>
        f.comap ⟨fun y => ⟨y.1, h y.2⟩, continuous_subtype_val.subtype_mk _⟩
      map_add' := fun f g => by ext y; rfl
      map_smul' := fun c f => by ext y; rfl }

private noncomputable abbrev θ :
    TopCat.Presheaf (ModuleCat.{0} ℚ) unitIntervalTop where
  obj U := ω U.unop
  map {U V} i := η i.unop.le
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun f => by ext y; rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun f => by ext y; rfl)

private lemma π : θ.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcpt
  have hcompat : ∀ (i j : ι) (y : Y) (hi : y.1 ∈ (U i : Set unitIntervalTop))
      (hj : y.1 ∈ (U j : Set unitIntervalTop)),
      sf i ⟨y, hi⟩ = sf j ⟨y, hj⟩ := by
    intro i j y hi hj
    exact congrArg (fun (f : LocallyConstant (ε (U i ⊓ U j)) ℚ) =>
      f ⟨y, ⟨hi, hj⟩⟩) (hcpt i j)
  have hmem : ∀ y : ε (iSup U), ∃ i : ι, y.1.1 ∈ (U i : Set unitIntervalTop) :=
    fun y => Opens.mem_iSup.mp y.2
  let gFun : ε (iSup U) → ℚ := fun y => sf (hmem y).choose ⟨y.1, (hmem y).choose_spec⟩
  have hgFun_eq : ∀ (y : ε (iSup U)) (i : ι) (hi : y.1.1 ∈ (U i : Set unitIntervalTop)),
      gFun y = sf i ⟨y.1, hi⟩ :=
    fun y i hi => hcompat (hmem y).choose i y.1 (hmem y).choose_spec hi
  have hgFun_lc : IsLocallyConstant gFun := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    let i := (hmem y).choose
    have hi : y.1.1 ∈ (U i : Set unitIntervalTop) := (hmem y).choose_spec
    obtain ⟨W0, hW0_open, hyW0, hW0_const⟩ :=
      (IsLocallyConstant.iff_exists_open (sf i)).mp (sf i).isLocallyConstant ⟨y.1, hi⟩
    rw [isOpen_induced_iff] at hW0_open
    obtain ⟨V0, hV0_open, hV0_eq⟩ := hW0_open
    refine ⟨{y' : ε (iSup U) | y'.1.1 ∈ (U i : Set unitIntervalTop) ∧ y'.1 ∈ V0},
      ?_, ?_, ?_⟩
    · refine IsOpen.inter ?_ (hV0_open.preimage continuous_subtype_val)
      exact (U i).isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
    · refine ⟨hi, ?_⟩
      change ⟨y.1, hi⟩ ∈ (Subtype.val ⁻¹' V0 : Set (ε (U i)))
      rw [hV0_eq]
      exact hyW0
    · intro y' ⟨hy'i, hy'V0⟩
      rw [hgFun_eq y' i hy'i, hgFun_eq y i hi]
      refine hW0_const ⟨y'.1, hy'i⟩ ?_
      rw [← hV0_eq]
      exact hy'V0
  let g : ω (iSup U) := ⟨gFun, hgFun_lc⟩
  refine ⟨g, fun i => ?_, fun g' hg' => ?_⟩
  · ext y
    exact hgFun_eq ⟨y.1, (Opens.leSupr U i).le y.2⟩ i y.2
  · ext y
    obtain ⟨i, hi⟩ := hmem y
    have h1 := congrArg (fun (f : ω (U i)) => f ⟨y.1, hi⟩) (hg' i)
    dsimp [θ, η] at h1
    rw [h1]
    exact (hgFun_eq y i hi).symm

private noncomputable abbrev ℱ : TopCat.Sheaf (ModuleCat.{0} ℚ) unitIntervalTop :=
  ⟨θ, π⟩

private lemma ξ (n : ℕ) : IsOpen ({⟨J n, B n⟩} : Set Y) := by
  have h1 : IsOpen ({x : unitIntervalTop | 1 / ((n : ℝ) + 2) < x.1 ∧
      (n = 0 ∨ x.1 < 1 / (n : ℝ))} : Set unitIntervalTop) := by
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, zero_add, true_or, and_true]
      exact isOpen_lt continuous_const continuous_subtype_val
    · simp only [hn, false_or]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
  rw [isOpen_induced_iff]
  refine ⟨{x : unitIntervalTop | 1 / ((n : ℝ) + 2) < x.1 ∧
      (n = 0 ∨ x.1 < 1 / (n : ℝ))}, h1, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · rintro ⟨hlt1, hlt2⟩
    rcases hy with hy0 | ⟨k, rfl⟩
    · exfalso
      have hx : y = β := hy0
      subst hx
      dsimp [β] at hlt1
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    · have hk_le : k ≤ n := by
        by_contra hgt
        have hkn : n + 1 ≤ k := Nat.lt_of_not_ge hgt
        have hle : (J k).1 ≤ 1 / ((n : ℝ) + 2) := by
          dsimp [J]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn 1)
        linarith
      rcases hlt2 with rfl | hlt2'
      · have hk0 : k = 0 := by omega
        subst hk0; rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by
          subst h; dsimp [J] at hlt2'; simp at hlt2'
          exact absurd hlt2' (not_lt.mpr (by positivity))
        have hlt_k : n ≤ k := by
          by_contra hlt_n
          have hkn : k + 1 ≤ n := Nat.lt_of_not_ge hlt_n
          have hge : 1 / (n : ℝ) ≤ (J k).1 := by
            dsimp [J]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkn)
          linarith
        have hkn : k = n := by omega
        subst hkn; rfl
  · rintro rfl
    refine ⟨?_, ?_⟩
    · dsimp [J]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · by_cases hn : n = 0
      · exact Or.inl hn
      · refine Or.inr ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        dsimp [J]
        exact one_div_lt_one_div_of_lt hn_pos (by linarith)

private lemma κ (n : ℕ) :
    IsLocallyConstant (fun y : Y => if y = ⟨J n, B n⟩ then (1 : ℚ) else 0) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  by_cases hy : y = ⟨J n, B n⟩
  · refine ⟨{⟨J n, B n⟩}, ξ n, hy, fun y' hy' => ?_⟩
    rw [Set.mem_singleton_iff.mp hy', hy]
  · refine ⟨({⟨J n, B n⟩} : Set Y)ᶜ, isClosed_singleton.isOpen_compl, hy,
      fun y' hy' => ?_⟩
    rw [if_neg hy, if_neg (mt Set.mem_singleton_iff.mpr hy')]

private noncomputable def χ (n : ℕ) : LocallyConstant Y ℚ :=
  ⟨fun y => if y = ⟨J n, B n⟩ then 1 else 0, κ n⟩

private noncomputable def X : LocallyConstant Y ℚ :=
  LocallyConstant.const Y 1

private noncomputable def ο (g : LocallyConstant Y ℚ) : ℱ.obj.obj (op ⊤) :=
  g.comap ⟨fun y => y.1, continuous_subtype_val⟩

private lemma R {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → LocallyConstant α ℚ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [hx, ih]

private lemma Q {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 / (N : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, Nat.le_add_left 1 N, ?_⟩
  simpa using hN

private lemma Γ : IsSoftSheaf ℱ := by
  intro Z hZ U hZU s
  by_cases hx0 : β ∈ Z
  · have hx0U : β ∈ (U : Set unitIntervalTop) := hZU hx0
    have hopenU : IsOpen {y : ε U | s y = s ⟨⟨β, K⟩, hx0U⟩} :=
      s.isLocallyConstant.isOpen_fiber _
    rw [isOpen_induced_iff] at hopenU
    obtain ⟨V0, hV0_open, hV0_eq⟩ := hopenU
    rw [isOpen_induced_iff] at hV0_open
    obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
    have hx0W0 : β ∈ W0 := by
      have hmem : (⟨⟨β, K⟩, hx0U⟩ : ε U) ∈
          {y : ε U | s y = s ⟨⟨β, K⟩, hx0U⟩} := rfl
      rw [← hV0_eq] at hmem
      change (⟨β, K⟩ : Y) ∈ V0 at hmem
      rw [← hW0_eq] at hmem
      exact hmem
    have hWU_open : IsOpen ((U : Set unitIntervalTop) ∩ W0) := U.isOpen.inter hW0_open
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hWU_open β ⟨hx0U, hx0W0⟩
    obtain ⟨N, hN1, hNlt⟩ := Q hδ_pos
    let c : ℚ := s ⟨⟨β, K⟩, hx0U⟩
    let finN := (Finset.range N).filter (fun k => J k ∈ (U : Set unitIntervalTop))
    let g : LocallyConstant Y ℚ :=
      c • X +
        ∑ k ∈ finN, (if hk : J k ∈ (U : Set unitIntervalTop) then
          s ⟨⟨J k, B k⟩, hk⟩ - c else 0) • χ k
    refine ⟨ο g, U, hZU, le_rfl, ?_⟩
    ext y
    dsimp [ℱ, θ, η, ο]
    have hg_eval : ∀ z : Y, g z =
        c + ∑ k ∈ finN, (if hk : J k ∈ (U : Set unitIntervalTop) then
          s ⟨⟨J k, B k⟩, hk⟩ - c else 0) *
            (if z = ⟨J k, B k⟩ then 1 else 0) := by
      intro z
      simp only [g, LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, X, LocallyConstant.coe_const, Function.const_apply,
        mul_one]
      congr 1
      rw [R]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : J k ∈ (U : Set unitIntervalTop) <;>
        by_cases hzk : z = ⟨J k, B k⟩ <;> simp [χ, hk, hzk]
    change g y.1 = s y
    rw [hg_eval y.1]
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · have hyx0 : y.1 = ⟨β, K⟩ := Subtype.ext hy0
      have hsum0 : ∑ k ∈ finN, (if hk : J k ∈ (U : Set unitIntervalTop) then
            s ⟨⟨J k, B k⟩, hk⟩ - c else 0) *
            (if y.1 = ⟨J k, B k⟩ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : y.1 ≠ ⟨J k, B k⟩ := by
          rw [hyx0]
          intro heq
          exact (υ k) (congrArg Subtype.val heq).symm
        simp [hne]
      rw [hsum0, add_zero]
      have hy_eq : y = ⟨⟨β, K⟩, hx0U⟩ := Subtype.ext hyx0
      rw [hy_eq]
    · have hyseq : y.1 = ⟨J k0, B k0⟩ := Subtype.ext hk0.symm
      by_cases hk0N : k0 < N
      · have hk0_fin : k0 ∈ finN := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk0N, hk0.symm ▸ y.2⟩
        rw [Finset.sum_eq_single k0]
        · have hyU : J k0 ∈ (U : Set unitIntervalTop) := hk0.symm ▸ y.2
          rw [dif_pos hyU, if_pos hyseq, mul_one]
          have hyeq : y = ⟨⟨J k0, B k0⟩, hyU⟩ := Subtype.ext hyseq
          rw [hyeq]
          ring
        · intro k _ hk_ne
          have hne : y.1 ≠ ⟨J k, B k⟩ := by
            rw [hyseq]
            intro heq
            exact ζ hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        · intro hnot
          exact absurd hk0_fin hnot
      · have hsum0 : ∑ k ∈ finN, (if hk : J k ∈ (U : Set unitIntervalTop) then
              s ⟨⟨J k, B k⟩, hk⟩ - c else 0) *
              (if y.1 = ⟨J k, B k⟩ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hne : y.1 ≠ ⟨J k, B k⟩ := by
            rw [hyseq]
            intro heq
            exact ζ (by omega : k0 ≠ k) (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        rw [hsum0, add_zero]
        have hdist : dist y.1.1 β < δ := by
          have hk0_ge : N ≤ k0 := Nat.le_of_not_lt hk0N
          have hle : (J k0).1 < δ := by
            have h1 : (J k0).1 ≤ 1 / (N : ℝ) := by
              dsimp [J]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by exact_mod_cast by omega)
            exact h1.trans_lt hNlt
          have hval : y.1.1.1 = (J k0).1 := by
            have := congrArg (fun z : Y => z.1.1) hyseq
            exact this
          change |y.1.1.1 - β.1| < δ
          rw [hval]
          dsimp [β]
          rw [sub_zero, abs_of_pos (φ k0)]
          exact hle
        have hyW0 : y.1.1 ∈ W0 := (hδ_ball hdist).2
        have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
        have hyS : y ∈ {y : ε U | s y = s ⟨⟨β, K⟩, hx0U⟩} := by
          rw [← hV0_eq]; exact hyV0
        exact hyS.symm
  · have hx0Zc : β ∈ Zᶜ := hx0
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl β hx0Zc
    obtain ⟨N, hN1, hNlt⟩ := Q hδ_pos
    let Vopen : Opens unitIntervalTop :=
      ⟨{x : unitIntervalTop | 1 / (N : ℝ) < x.1},
        isOpen_lt continuous_const continuous_subtype_val⟩
    let V : Opens unitIntervalTop := U ⊓ Vopen
    have hZV : Z ⊆ (V : Set unitIntervalTop) := by
      intro z hz
      refine ⟨hZU hz, ?_⟩
      change 1 / (N : ℝ) < z.1
      by_contra hle
      push Not at hle
      have hdist : dist z β < δ := by
        change |z.1 - β.1| < δ
        dsimp [β]
        rw [sub_zero, abs_of_nonneg z.2.1]
        exact hle.trans_lt hNlt
      exact (hδ_ball hdist) hz
    let finN := (Finset.range N).filter (fun k => J k ∈ (V : Set unitIntervalTop))
    let g : LocallyConstant Y ℚ :=
      ∑ k ∈ finN, (if hk : J k ∈ (V : Set unitIntervalTop) then
        s ⟨⟨J k, B k⟩, hk.1⟩ else 0) • χ k
    refine ⟨ο g, V, hZV, inf_le_left, ?_⟩
    ext y
    dsimp [ℱ, θ, η, ο]
    have hg_eval : ∀ z : Y, g z =
        ∑ k ∈ finN, (if hk : J k ∈ (V : Set unitIntervalTop) then
          s ⟨⟨J k, B k⟩, hk.1⟩ else 0) *
            (if z = ⟨J k, B k⟩ then 1 else 0) := by
      intro z
      rw [R]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : J k ∈ (V : Set unitIntervalTop) <;>
        by_cases hzk : z = ⟨J k, B k⟩ <;> simp [χ, hk, hzk]
    change g y.1 = s ⟨y.1, y.2.1⟩
    rw [hg_eval y.1]
    have hyV : 1 / (N : ℝ) < y.1.1.1 := y.2.2
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · exfalso
      have := congrArg Subtype.val hy0
      dsimp [β] at this
      linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    · have hyseq : y.1 = ⟨J k0, B k0⟩ := Subtype.ext hk0.symm
      have hk0N : k0 < N := by
        by_contra hge
        have hle : (J k0).1 ≤ 1 / (N : ℝ) := by
          dsimp [J]
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1)
            (by exact_mod_cast (by omega : N ≤ k0 + 1))
        have hval : y.1.1.1 = (J k0).1 := congrArg (fun z : Y => z.1.1) hyseq
        linarith
      have hk0_fin : k0 ∈ finN := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk0N, hk0.symm ▸ y.2⟩
      rw [Finset.sum_eq_single k0]
      · have hyV' : J k0 ∈ (V : Set unitIntervalTop) := hk0.symm ▸ y.2
        rw [dif_pos hyV', if_pos hyseq, mul_one]
        congr 1
        exact (Subtype.ext hyseq).symm
      · intro k _ hk_ne
        have hne : y.1 ≠ ⟨J k, B k⟩ := by
          rw [hyseq]
          intro heq
          exact ζ hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
        simp [hne]
      · intro hnot
        exact absurd hk0_fin hnot

private lemma τ :
    ∃ S : Set (ℱ.obj.obj (op ⊤)), S.Countable ∧ Submodule.span ℚ S = ⊤ := by
  let topToY : LocallyConstant Y ℚ →ₗ[ℚ] ℱ.obj.obj (op ⊤) :=
    { toFun := fun f => f.comap ⟨fun y => y.1, continuous_subtype_val⟩
      map_add' := fun _ _ => by ext y; rfl
      map_smul' := fun _ _ => by ext y; rfl }
  let S : Set (ℱ.obj.obj (op ⊤)) := {topToY X} ∪ Set.range (fun n : ℕ => topToY (χ n))
  refine ⟨S, (Set.countable_singleton _).union (Set.countable_range _), ?_⟩
  rw [eq_top_iff]
  intro f _
  have hx0_top : β ∈ (⊤ : Opens unitIntervalTop) := trivial
  have hopen : IsOpen {y : ε ⊤ | f y = f ⟨⟨β, K⟩, hx0_top⟩} :=
    f.isLocallyConstant.isOpen_fiber _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V0, hV0_open, hV0_eq⟩ := hopen
  rw [isOpen_induced_iff] at hV0_open
  obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
  have hx0W0 : β ∈ W0 := by
    have hmem : (⟨⟨β, K⟩, hx0_top⟩ : ε ⊤) ∈
        {y : ε ⊤ | f y = f ⟨⟨β, K⟩, hx0_top⟩} := rfl
    rw [← hV0_eq] at hmem
    change (⟨β, K⟩ : Y) ∈ V0 at hmem
    rw [← hW0_eq] at hmem
    exact hmem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hW0_open β hx0W0
  obtain ⟨N, hN1, hNlt⟩ := Q hδ_pos
  let c : ℚ := f ⟨⟨β, K⟩, hx0_top⟩
  have hf_eq : f = c • topToY X +
      ∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) • topToY (χ k) := by
    ext y
    have hrhs : (c • topToY X +
        ∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) • topToY (χ k)) y =
        c + ∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) *
          (if y.1 = ⟨J k, B k⟩ then 1 else 0) := by
      change (c • topToY X) y +
        (∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) • topToY (χ k)) y = _
      congr 1
      · simp [topToY, X]
      · rw [R]
        simp [topToY, χ]
    rw [hrhs]
    rcases y.1.2 with hy0 | ⟨k0, hk0⟩
    · have hyx0 : y.1 = ⟨β, K⟩ := Subtype.ext hy0
      have hsum0 : ∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) *
            (if y.1 = ⟨J k, B k⟩ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : y.1 ≠ ⟨J k, B k⟩ := by
          rw [hyx0]
          intro heq
          exact (υ k) (congrArg Subtype.val heq).symm
        simp [hne]
      rw [hsum0, add_zero]
      exact congrArg f (Subtype.ext hyx0)
    · have hyseq : y.1 = ⟨J k0, B k0⟩ := Subtype.ext hk0.symm
      by_cases hk0N : k0 < N
      · rw [Finset.sum_eq_single k0]
        · rw [if_pos hyseq, mul_one]
          have hyeq : y = ⟨⟨J k0, B k0⟩, trivial⟩ := Subtype.ext hyseq
          rw [hyeq]
          ring
        · intro k _ hk_ne
          have hne : y.1 ≠ ⟨J k, B k⟩ := by
            rw [hyseq]
            intro heq
            exact ζ hk_ne.symm (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hk0N) hnot
      · have hsum0 : ∑ k ∈ Finset.range N, (f ⟨⟨J k, B k⟩, trivial⟩ - c) *
              (if y.1 = ⟨J k, B k⟩ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have hne : y.1 ≠ ⟨J k, B k⟩ := by
            rw [hyseq]
            intro heq
            exact ζ (by omega : k0 ≠ k) (congrArg (fun z : Y => z.1.1) heq)
          simp [hne]
        rw [hsum0, add_zero]
        have hdist : dist y.1.1 β < δ := by
          have hk0_ge : N ≤ k0 := Nat.le_of_not_lt hk0N
          have hle : (J k0).1 < δ := by
            have h1 : (J k0).1 ≤ 1 / (N : ℝ) := by
              dsimp [J]
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by exact_mod_cast by omega)
            exact h1.trans_lt hNlt
          have hval : y.1.1.1 = (J k0).1 := congrArg (fun z : Y => z.1.1) hyseq
          change |y.1.1.1 - β.1| < δ
          rw [hval]
          dsimp [β]
          rw [sub_zero, abs_of_pos (φ k0)]
          exact hle
        have hyW0 : y.1.1 ∈ W0 := hδ_ball hdist
        have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
        have hmem : y ∈ Subtype.val ⁻¹' V0 := hyV0
        rw [hV0_eq] at hmem
        exact hmem
  rw [hf_eq]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩))

private lemma γ {T : ModuleCat.{0} ℚ} (hT : IsTerminal T) :
    Subsingleton T := by
  have hid0 : 𝟙 T = (0 : T ⟶ T) := hT.hom_ext (𝟙 T) 0
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx := ConcreteCategory.congr_hom hid0 x
  simpa using hx

private lemma μ :
    (TopCat.Presheaf.germ ℱ.obj ⊤ β trivial)
      (X.comap ⟨fun y => y.1, continuous_subtype_val⟩) ≠ 0 := by
  let evCocone : Cocone ((OpenNhds.inclusion β).op ⋙ ℱ.obj) :=
    { pt := ModuleCat.of ℚ ℚ
      ι :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun f => (f : LocallyConstant (ε U.unop.1) ℚ) ⟨⟨β, K⟩, U.unop.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun U V inc => by
            apply ModuleCat.hom_ext
            ext f
            rfl } }
  let ev : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) β).obj ℱ.obj ⟶ ModuleCat.of ℚ ℚ :=
    colimit.desc _ evCocone
  intro h0
  have hev := congrArg (fun z => ev z) h0
  have hdesc : ev (TopCat.Presheaf.germ ℱ.obj ⊤ β trivial
      (X.comap ⟨fun y => y.1, continuous_subtype_val⟩)) = 1 := by
    have h1 := ConcreteCategory.congr_hom (colimit.ι_desc evCocone (op ⟨⊤, trivial⟩))
      (X.comap ⟨fun y => y.1, continuous_subtype_val⟩)
    exact h1
  have hz0 : (ConcreteCategory.hom ev) 0 = 0 := map_zero (ConcreteCategory.hom ev)
  exact one_ne_zero (hdesc.symm.trans (hev.trans hz0))

private lemma ρ :
    ¬ ∃ (ι : Type) (p : ι → unitIntervalTop) (V : ι → ModuleCat.{0} ℚ),
      Nonempty (ℱ ≅ ∐ fun i => skyscraperSheaf (p i) (V i)) := by
  rintro ⟨ι, p, V, ⟨iso⟩⟩
  let L := TopCat.Sheaf.forget (ModuleCat.{0} ℚ) unitIntervalTop ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) β
  let F : Discrete ι ⥤ TopCat.Sheaf (ModuleCat.{0} ℚ) unitIntervalTop :=
    Discrete.functor fun i => skyscraperSheaf (p i) (V i)
  let hc : IsColimit (L.mapCocone (colimit.cocone F)) :=
    Limits.isColimitOfPreserves L (colimit.isColimit F)
  have hmap_ne : L.map iso.inv ≠ 0 := by
    intro h0
    let s0 := (TopCat.Presheaf.germ ℱ.obj ⊤ β trivial)
      (X.comap ⟨fun y => y.1, continuous_subtype_val⟩)
    have hcomp : (L.map iso.hom ≫ L.map iso.inv) s0 = s0 := by
      rw [← L.map_comp, iso.hom_inv_id, L.map_id]
      rfl
    rw [h0] at hcomp
    have hs0 : (0 : L.obj ℱ) = s0 := hcomp
    exact μ hs0.symm
  have hex_i : ∃ i0 : ι, L.map (Sigma.ι (fun i => skyscraperSheaf (p i) (V i)) i0 ≫ iso.inv) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hmap_ne
    refine hc.hom_ext fun ⟨i⟩ => ?_
    have h1 := hall i
    rw [L.map_comp] at h1
    exact h1.trans (Limits.comp_zero).symm
  rcases hex_i with ⟨i0, hi0⟩
  have hpi0 : p i0 = β := by
    by_contra hne
    have hns : ¬ p i0 ⤳ β := by
      rw [specializes_iff_eq]
      exact hne
    have hterm : IsTerminal ((skyscraperPresheaf (p i0) (V i0)).stalk β) :=
      skyscraperPresheafStalkOfNotSpecializesIsTerminal (p i0) (V i0) hns
    have : Subsingleton (L.obj (skyscraperSheaf (p i0) (V i0))) :=
      γ hterm
    apply hi0
    apply ModuleCat.hom_ext
    ext w
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  let ψ : skyscraperSheaf (p i0) (V i0) ⟶ ℱ :=
    Sigma.ι (fun i => skyscraperSheaf (p i) (V i)) i0 ≫ iso.inv
  have hex_U : ∃ (U : Opens unitIntervalTop) (hxU : β ∈ U)
      (w : (skyscraperSheaf (p i0) (V i0)).obj.obj (op U)),
      TopCat.Presheaf.germ ℱ.obj U β hxU (ψ.hom.app (op U) w) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hi0
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU => ?_
    apply ModuleCat.hom_ext
    ext w
    have h2 : TopCat.Presheaf.germ (skyscraperSheaf (p i0) (V i0)).obj U β hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) β).map ψ.hom =
        ψ.hom.app (op U) ≫ TopCat.Presheaf.germ ℱ.obj U β hxU :=
      TopCat.Presheaf.stalkFunctor_map_germ U β hxU ψ.hom
    have h3 := ConcreteCategory.congr_hom h2 w
    change (ConcreteCategory.hom
      (TopCat.Presheaf.germ (skyscraperSheaf (p i0) (V i0)).obj U β hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) β).map ψ.hom)) w = 0
    rw [h3]
    exact hall U hxU w
  rcases hex_U with ⟨U, hxU, w, hgerm_ne⟩
  let σ : LocallyConstant (ε U) ℚ := ψ.hom.app (op U) w
  let U0 : Opens unitIntervalTop :=
    ⟨{x : unitIntervalTop | (0 : ℝ) < x.1}, isOpen_lt continuous_const continuous_subtype_val⟩
  have hx0_nmem : p i0 ∉ (U ⊓ U0 : Opens unitIntervalTop) := by
    rw [hpi0]
    intro hmem
    have hgt : (0 : ℝ) < β.1 := hmem.2
    dsimp [β] at hgt
    linarith
  have hterm0 : IsTerminal ((skyscraperSheaf (p i0) (V i0)).obj.obj (op (U ⊓ U0))) :=
    isTerminalSkyscraperSheafObjObjOfNotMem hx0_nmem
  have : Subsingleton ((skyscraperSheaf (p i0) (V i0)).obj.obj (op (U ⊓ U0))) :=
    γ hterm0
  have hres0 : ℱ.obj.map (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op σ = 0 := by
    have hnat := ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op) w
    dsimp [σ] at hnat ⊢
    rw [← hnat]
    have hw0 : ((skyscraperSheaf (p i0) (V i0)).obj.map (homOfLE (inf_le_left : U ⊓ U0 ≤ U)).op) w = 0 :=
      Subsingleton.elim _ 0
    rw [hw0, map_zero]
  have hσ_pos : ∀ (n : ℕ) (hn : J n ∈ (U : Set unitIntervalTop)),
      σ ⟨⟨J n, B n⟩, hn⟩ = 0 := by
    intro n hn
    have hnU0 : J n ∈ (U ⊓ U0 : Opens unitIntervalTop) := ⟨hn, φ n⟩
    have h1 := congrArg (fun (f : LocallyConstant (ε (U ⊓ U0)) ℚ) => f ⟨⟨J n, B n⟩, hnU0⟩) hres0
    exact h1
  have hopen_σ : IsOpen {y : ε U | σ y = σ ⟨⟨β, K⟩, hxU⟩} :=
    σ.isLocallyConstant.isOpen_fiber _
  rw [isOpen_induced_iff] at hopen_σ
  obtain ⟨V0, hV0_open, hV0_eq⟩ := hopen_σ
  rw [isOpen_induced_iff] at hV0_open
  obtain ⟨W0, hW0_open, hW0_eq⟩ := hV0_open
  have hx0W0 : β ∈ W0 := by
    have hmem : (⟨⟨β, K⟩, hxU⟩ : ε U) ∈
        {y : ε U | σ y = σ ⟨⟨β, K⟩, hxU⟩} := rfl
    rw [← hV0_eq] at hmem
    change (⟨β, K⟩ : Y) ∈ V0 at hmem
    rw [← hW0_eq] at hmem
    exact hmem
  have hWU_open : IsOpen ((U : Set unitIntervalTop) ∩ W0) := U.isOpen.inter hW0_open
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hWU_open β ⟨hxU, hx0W0⟩
  obtain ⟨N, hN1, hNlt⟩ := Q hδ_pos
  have hN_dist : dist (J N) β < δ := by
    change |(J N).1 - β.1| < δ
    dsimp [J, β]
    rw [sub_zero, abs_of_pos (by positivity)]
    have hle : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by linarith)
    exact hle.trans_lt hNlt
  have hNU : J N ∈ (U : Set unitIntervalTop) := (hδ_ball hN_dist).1
  have hNW0 : J N ∈ W0 := (hδ_ball hN_dist).2
  have hNV0 : (⟨J N, B N⟩ : Y) ∈ V0 := by rw [← hW0_eq]; exact hNW0
  have hNσ : σ ⟨⟨J N, B N⟩, hNU⟩ = σ ⟨⟨β, K⟩, hxU⟩ := by
    have hmem : (⟨⟨J N, B N⟩, hNU⟩ : ε U) ∈ Subtype.val ⁻¹' V0 := hNV0
    rw [hV0_eq] at hmem
    exact hmem
  have hσ_x0 : σ ⟨⟨β, K⟩, hxU⟩ = 0 := hNσ.symm.trans (hσ_pos N hNU)
  let Vnb : Opens unitIntervalTop := U ⊓ ⟨W0, hW0_open⟩
  have hxVnb : β ∈ Vnb := ⟨hxU, hx0W0⟩
  have hσ_Vnb : ℱ.obj.map (homOfLE (inf_le_left : Vnb ≤ U)).op σ = 0 := by
    dsimp [ℱ, θ, η]
    apply LocallyConstant.ext
    intro y
    have hyW0 : y.1.1 ∈ W0 := y.2.2
    have hyV0 : y.1 ∈ V0 := by rw [← hW0_eq]; exact hyW0
    have hy_eq : σ ⟨y.1, y.2.1⟩ = σ ⟨⟨β, K⟩, hxU⟩ := by
      have hmem : (⟨y.1, y.2.1⟩ : ε U) ∈ Subtype.val ⁻¹' V0 := hyV0
      rw [hV0_eq] at hmem
      exact hmem
    exact hy_eq.trans hσ_x0
  apply hgerm_ne
  have hgerm_eq : TopCat.Presheaf.germ ℱ.obj U β hxU σ =
      TopCat.Presheaf.germ ℱ.obj Vnb β hxVnb (ℱ.obj.map (homOfLE (inf_le_left : Vnb ≤ U)).op σ) := by
    have hnat := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res ℱ.obj (homOfLE (inf_le_left : Vnb ≤ U)) β hxVnb) σ
    exact hnat.symm
  rw [hgerm_eq, hσ_Vnb, map_zero]

theorem main_proof : type_of% @OMA.S_mo_134660.main :=
  ⟨ℱ, Γ, τ, ρ⟩

end MO134660

theorem OMA.solution : type_of% @OMA.S_mo_134660.main := MO134660.main_proof
