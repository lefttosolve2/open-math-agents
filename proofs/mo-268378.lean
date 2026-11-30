import OMAStatements.S_mo_268378
import Mathlib

-- Problem: MathOverflow 268378 (Categorical Description of Open Subspaces)
-- Credit: @scott-cmd11

namespace OMA.P_mo_268378

open OMA.S_mo_268378

universe u v w

/-- Sierpiński topology on `Bool`: the open sets are `∅`, `{true}`, and `Set.univ`. -/
private def sierpTop : TopologicalSpace Bool where
  IsOpen s := s = ∅ ∨ s = {true} ∨ s = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · right; right
      exact Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv)
    · by_cases htrue : ({true} : Set Bool) ∈ S
      · right; left
        apply Set.Subset.antisymm
        · intro b hb
          obtain ⟨t, htS, hbt⟩ := hb
          rcases hS t htS with rfl | rfl | rfl
          · exact False.elim hbt
          · exact hbt
          · exact False.elim (huniv htS)
        · exact Set.subset_sUnion_of_mem htrue
      · left
        rw [Set.sUnion_eq_empty]
        intro t htS
        rcases hS t htS with rfl | rfl | rfl
        · rfl
        · exact False.elim (htrue htS)
        · exact False.elim (huniv htS)

private lemma isTestPoint_sierp : @IsTestPoint Bool sierpTop true := by
  letI : TopologicalSpace Bool := sierpTop
  refine ⟨⟨false, by decide, fun t => by cases t <;> simp⟩, ?_, ?_, ?_⟩
  · -- Not discrete: `id : (Bool, sierpTop) → (Bool, ⊥)` is not continuous
    intro h
    obtain ⟨g, hg⟩ := @h Bool ⊥ id
    have hcont : @Continuous Bool Bool sierpTop ⊥ g :=
      @ContinuousMap.continuous Bool Bool sierpTop ⊥ g
    have hopen : @IsOpen Bool sierpTop (g ⁻¹' {false}) :=
      @Continuous.isOpen_preimage Bool Bool sierpTop ⊥ g hcont {false} trivial
    have hpre : g ⁻¹' {false} = {false} := by
      ext b
      simp [hg b]
    rw [hpre] at hopen
    rcases hopen with h1 | h1 | h1
    · have : false ∈ (∅ : Set Bool) := h1 ▸ rfl; exact this
    · have : false ∈ ({true} : Set Bool) := h1 ▸ rfl; simp at this
    · have : true ∈ ({false} : Set Bool) := h1.symm ▸ trivial; simp at this
  · -- Not indiscrete: `id : (Bool, ⊤) → (Bool, sierpTop)` is not continuous
    intro h
    obtain ⟨g, hg⟩ := @h Bool ⊤ id
    have hcont : @Continuous Bool Bool ⊤ sierpTop g :=
      @ContinuousMap.continuous Bool Bool ⊤ sierpTop g
    have hopen : @IsOpen Bool ⊤ (g ⁻¹' {true}) :=
      @Continuous.isOpen_preimage Bool Bool ⊤ sierpTop g hcont {true} (Or.inr (Or.inl rfl))
    have hpre : g ⁻¹' {true} = {true} := by
      ext b
      simp [hg b]
    rw [hpre] at hopen
    rw [TopologicalSpace.isOpen_top_iff] at hopen
    rcases hopen with h1 | h1
    · have : true ∈ (∅ : Set Bool) := h1 ▸ rfl; exact this
    · have : false ∈ ({true} : Set Bool) := h1.symm ▸ trivial; simp at this
  · -- Continuous `F : (ℕ → Bool) → Bool` with `F x = true ↔ ∃ n, x n = true`
    classical
    let Ffun : (ℕ → Bool) → Bool := fun x => decide (∃ n, x n = true)
    have hF_cont : Continuous Ffun := by
      rw [continuous_def]
      intro s hs
      rcases hs with rfl | rfl | rfl
      · simp
      · have hpre : Ffun ⁻¹' {true} = ⋃ n : ℕ, (fun x : ℕ → Bool => x n) ⁻¹' {true} := by
          ext x
          simp [Ffun]
        rw [hpre]
        exact isOpen_iUnion fun n =>
          (continuous_apply (A := fun _ : ℕ => Bool) n).isOpen_preimage
            ({true} : Set Bool) (Or.inr (Or.inl rfl))
      · rw [Set.preimage_univ]
        exact isOpen_univ
    refine ⟨⟨Ffun, hF_cont⟩, fun x => ?_⟩
    simp [Ffun]

/-- Every test point `p` in `T` gives the Sierpiński topology: `{p}` is open and `{q}` is not. -/
private lemma isOpen_singleton_of_isTestPoint {T : Type w} [TopologicalSpace T] {p q : T}
    (hp : IsTestPoint T p) (hpq : p ≠ q) (hpair : ∀ t : T, t = p ∨ t = q) :
    IsOpen ({p} : Set T) ∧ ¬ IsOpen ({q} : Set T) := by
  obtain ⟨_, hnotdisc, hnotindisc, F, hF⟩ := hp
  have hnotboth : ¬ (IsOpen ({p} : Set T) ∧ IsOpen ({q} : Set T)) := by
    rintro ⟨hop, hoq⟩
    apply hnotdisc
    intro B _ f
    refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
    rw [continuous_def]
    intro s _
    have hsub : ∀ t : T, IsOpen ({t} : Set T) := fun t => by
      rcases hpair t with rfl | rfl <;> assumption
    have hunion : f ⁻¹' s = ⋃ t ∈ f ⁻¹' s, {t} := by
      ext t; simp
    rw [hunion]
    exact isOpen_biUnion fun t _ => hsub t
  have hor : IsOpen ({p} : Set T) ∨ IsOpen ({q} : Set T) := by
    by_contra hneither
    push Not at hneither
    obtain ⟨hnop, hnoq⟩ := hneither
    apply hnotindisc
    intro B _ f
    refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
    rw [continuous_def]
    intro s hs
    by_cases hp_in : p ∈ s
    · by_cases hq_in : q ∈ s
      · have hs_univ : s = Set.univ := by
          ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in]
        rw [hs_univ]; simp
      · have hs_p : s = {p} := by
          ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in, hpq.symm]
        exact False.elim (hnop (hs_p ▸ hs))
    · by_cases hq_in : q ∈ s
      · have hs_q : s = {q} := by
          ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in, hpq]
        exact False.elim (hnoq (hs_q ▸ hs))
      · have hs_emp : s = ∅ := by
          ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in]
        rw [hs_emp]; simp
  have hnoq : ¬ IsOpen ({q} : Set T) := by
    intro hoq
    -- Then `F ⁻¹' {q} = {fun _ => q}` is open in the product topology `ℕ → T`!
    have hpre_open : IsOpen (F ⁻¹' {q}) := F.continuous.isOpen_preimage {q} hoq
    have hpre_eq : F ⁻¹' {q} = {fun _ : ℕ => q} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hxq
        funext n
        rcases hpair (x n) with hxn | hxn
        · exfalso
          have hxp : F x = p := (hF x).mpr ⟨n, hxn⟩
          exact hpq (hxp.symm.trans hxq)
        · exact hxn
      · rintro rfl
        rcases hpair (F (fun _ => q)) with h1 | h1
        · obtain ⟨_, h2⟩ := (hF (fun _ => q)).mp h1
          exact False.elim (hpq h2.symm)
        · exact h1
    rw [hpre_eq] at hpre_open
    rw [isOpen_pi_iff] at hpre_open
    obtain ⟨I, u, hu, hsub⟩ := hpre_open (fun _ => q) rfl
    -- Pick `m ∉ I` and modify `fun _ => q` at `m` to `p`!
    let m : ℕ := I.sup id + 1
    have hm : m ∉ I := by
      intro hmI
      have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI
      omega
    let y : ℕ → T := Function.update (fun _ => q) m p
    have hy_in : y ∈ Set.pi (I : Set ℕ) u := by
      intro n hn
      have hne : n ≠ m := fun h => hm (h ▸ hn)
      simpa [y, hne] using (hu n hn).2
    have hy_eq : y = fun _ => q := hsub hy_in
    have hpm : y m = q := congrFun hy_eq m
    simp [y] at hpm
    exact hpq hpm
  exact ⟨hor.resolve_right hnoq, hnoq⟩

end OMA.P_mo_268378

theorem OMA.solution : type_of% @OMA.S_mo_268378.main := by
  open OMA.S_mo_268378 OMA.P_mo_268378 in
  refine ⟨⟨Bool, sierpTop, true, isTestPoint_sierp⟩, ?_⟩
  intro T _ p hp U X _ _ i
  obtain ⟨q, hpq, hpair⟩ := hp.1
  obtain ⟨hop, hnoq⟩ := isOpen_singleton_of_isTestPoint hp hpq hpair
  have hcont_iff : ∀ χ : X → T, Continuous χ ↔ IsOpen {x : X | χ x = p} := by
    intro χ
    constructor
    · intro hχ
      exact hχ.isOpen_preimage {p} hop
    · intro hopen
      rw [continuous_def]
      intro s hs
      by_cases hp_in : p ∈ s
      · by_cases hq_in : q ∈ s
        · have hs_univ : s = Set.univ := by
            ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in]
          rw [hs_univ]; simp
        · have hs_p : s = {p} := by
            ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in, hpq.symm]
          rw [hs_p]
          exact hopen
      · by_cases hq_in : q ∈ s
        · have hs_q : s = {q} := by
            ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in, hpq]
          exact False.elim (hnoq (hs_q ▸ hs))
        · have hs_emp : s = ∅ := by
            ext t; rcases hpair t with rfl | rfl <;> simp [hp_in, hq_in]
          rw [hs_emp]; simp
  constructor
  · intro hi
    classical
    let χfun : X → T := fun x => if x ∈ Set.range i then p else q
    have hpre : {x : X | χfun x = p} = Set.range i := by
      ext x
      simp only [Set.mem_ofPred_eq, χfun]
      by_cases hx : x ∈ Set.range i
      · simp [hx]
      · simp [hx, hpq.symm]
    have hχ_cont : Continuous χfun := (hcont_iff χfun).mpr (hpre ▸ hi.isOpen_range)
    let χ : C(X, T) := ⟨χfun, hχ_cont⟩
    refine ⟨χ, ?_, ?_⟩
    · -- Homeomorphism `U ≃ₜ {x : X // χ x = p}`
      let e1 : U ≃ₜ Set.range i :=
        { toEquiv := Equiv.ofInjective i hi.injective
          continuous_toFun := i.continuous.subtype_mk _
          continuous_invFun := by
            rw [hi.toIsEmbedding.continuous_iff]
            have hcomp : (i : U → X) ∘ (Equiv.ofInjective i hi.injective).invFun = Subtype.val := by
              funext y
              exact Equiv.apply_ofInjective_symm hi.injective y
            rw [hcomp]
            exact continuous_subtype_val }
      let e2 : Set.range i ≃ₜ {x : X // χ x = p} := Homeomorph.setCongr hpre.symm
      refine ⟨e1.trans e2, fun u => ?_⟩
      rfl
    · -- Uniqueness of `χ'`
      rintro χ' ⟨e', he'⟩
      ext x
      have hset : {y : X | χ' y = p} = Set.range i := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · intro hy
          exact ⟨e'.symm ⟨y, hy⟩, by rw [← he', e'.apply_symm_apply]⟩
        · rintro ⟨u, rfl⟩
          rw [← he' u]
          exact (e' u).2
      by_cases hx : x ∈ Set.range i
      · have hx1 : χ' x = p := by
          have : x ∈ {y : X | χ' y = p} := hset ▸ hx
          exact this
        have hx2 : χ x = p := if_pos hx
        exact hx1.trans hx2.symm
      · have hx1 : χ' x ≠ p := by
          intro h
          have : x ∈ Set.range i := hset ▸ h
          exact hx this
        have hx1q : χ' x = q := (hpair (χ' x)).resolve_left hx1
        have hx2q : χ x = q := if_neg hx
        exact hx1q.trans hx2q.symm
  · rintro ⟨χ, ⟨e, he⟩, _⟩
    have hopen : IsOpen {x : X | χ x = p} := (hcont_iff χ).mp χ.continuous
    have hi_eq : (i : U → X) = Subtype.val ∘ (e : U → {x : X // χ x = p}) := by
      funext u
      exact (he u).symm
    rw [hi_eq]
    exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
