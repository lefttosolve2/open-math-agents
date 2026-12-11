import OMAStatements.S_mo_248173
import Mathlib

-- Problem: Property FM, icc groups, and conjugation-invariant means
-- Upstream: statements/mo-248173.lean (declaration OMA.S_mo_248173.main)
-- Credit: @taka12167

namespace OMA.M248173

open OMA.S_mo_248173 Filter Topology Set

section unif
variable {X : Type*}

lemma unif_mean (S : Set X) (hS : S.Finite) (hne : S.Nonempty) :
    IsMean (fun A : Set X => ((A ∩ S).ncard : ℝ) / S.ncard) := by
  refine ⟨fun A => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  · have h : (S.ncard : ℝ) ≠ 0 := by
      have := (Set.ncard_pos hS).2 hne
      exact_mod_cast this.ne'
    simp only [Set.univ_inter]
    exact div_self h
  · intro A B hAB
    simp only
    rw [Set.union_inter_distrib_right,
      Set.ncard_union_eq (hAB.mono Set.inter_subset_left Set.inter_subset_left)
        (hS.subset Set.inter_subset_right) (hS.subset Set.inter_subset_right)]
    push_cast
    exact add_div _ _ _

lemma unif_inv (S : Set X) (f : X → X) (hf : Function.Injective f)
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) (A : Set X) :
    ((f '' A) ∩ S).ncard = (A ∩ S).ncard := by
  have : (f '' A) ∩ S = f '' (A ∩ S) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (hS x).1 hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hS x).2 hxS⟩
  rw [this, Set.ncard_image_of_injective _ hf]

end unif

section group
variable {G : Type} [Group G]

lemma conj_mem_iff (g c x : G) : g * x * g⁻¹ ∈ conjClass c ↔ x ∈ conjClass c := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨g⁻¹ * y, ?_⟩
    calc g⁻¹ * y * c * (g⁻¹ * y)⁻¹ = g⁻¹ * (y * c * y⁻¹) * g := by group
      _ = x := by rw [hy]; group
  · rintro ⟨y, hy⟩
    refine ⟨g * y, ?_⟩
    rw [← hy]; group

lemma mem_conjClass_self (g : G) : g ∈ conjClass g := ⟨1, by group⟩

lemma conjClass_eq {g x : G} (hx : x ∈ conjClass g) : conjClass x = conjClass g := by
  obtain ⟨y, rfl⟩ := hx
  ext h
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z * y, by group⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z * y⁻¹, by group⟩

lemma conj_ne_one {g x : G} (hx : x ≠ 1) : g * x * g⁻¹ ≠ 1 := by
  intro h
  apply hx
  calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
    _ = 1 := by rw [h]; group

/-- Conjugation action on a conjugation-closed subtype. -/
def conjAct (P : G → Prop) (hP : ∀ g x, P x → P (g * x * g⁻¹)) : MulAction G {x : G // P x} where
  smul g x := ⟨g * x.1 * g⁻¹, hP g x.1 x.2⟩
  one_smul x := Subtype.ext (by show 1 * x.1 * 1⁻¹ = x.1; group)
  mul_smul g h x := Subtype.ext (by show g * h * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹; group)

lemma conjClass_sub_orbit (P : G → Prop) (hP : ∀ g x, P x → P (g * x * g⁻¹))
    (x : {x : G // P x}) :
    conjClass x.1 ⊆ Subtype.val '' (@MulAction.orbit G {x : G // P x} (conjAct P hP).toSMul x) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨y * x.1 * y⁻¹, hP y x.1 x.2⟩, ⟨y, rfl⟩, rfl⟩

/-- Means vanish on finite sets when atomless. -/
lemma mean_empty {X : Type*} {m : Set X → ℝ} (hm : IsMean m) : m ∅ = 0 := by
  have := hm.2.2 ∅ ∅ (disjoint_empty _)
  simp at this
  linarith

lemma mean_finite {X : Type*} {m : Set X → ℝ} (hm : IsMean m) (h0 : ∀ x, m {x} = 0)
    {S : Set X} (hS : S.Finite) : m S = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact mean_empty hm
  | @insert a s ha _ ih =>
    rw [Set.insert_eq, hm.2.2 _ _ (Set.disjoint_singleton_left.2 ha), h0, ih, add_zero]

/-! Ultrafilter limits. -/

noncomputable def L (u : ℕ → ℝ) : ℝ :=
  @lim ℝ _ ⟨0⟩ (Filter.map u (Filter.hyperfilter ℕ : Filter ℕ))

lemma tendsto_L (u : ℕ → ℝ) (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) :
    Tendsto u (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (L u)) := by
  have hle : ((Ultrafilter.map u (Filter.hyperfilter ℕ)) : Filter ℝ) ≤ 𝓟 (Icc (0 : ℝ) 1) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' fun k => hu k)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hx
  exact le_nhds_lim ⟨x, hx⟩

lemma atomless_mean (C : ℕ → Set G) (hfin : ∀ k, (C k).Finite) (hne : ∀ k, (C k).Nonempty)
    (hcl : ∀ k g x, g * x * g⁻¹ ∈ C k ↔ x ∈ C k)
    (hsub : ∀ x : G, ∀ j k, x ∈ C j → x ∈ C k → j = k) :
    ∃ m : Set G → ℝ, IsMean m ∧ IsConjInvariant m ∧ ∀ x : G, m {x} = 0 := by
  set f : ℕ → Set G → ℝ := fun k A => ((A ∩ C k).ncard : ℝ) / (C k).ncard with hf
  have fm : ∀ k, IsMean (f k) := fun k => unif_mean (C k) (hfin k) (hne k)
  have fI : ∀ k A, f k A ∈ Icc (0 : ℝ) 1 := by
    intro k A
    refine ⟨(fm k).1 A, ?_⟩
    have hpos : (0 : ℝ) < (C k).ncard := by exact_mod_cast (Set.ncard_pos (hfin k)).2 (hne k)
    rw [hf, div_le_one hpos]
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (hfin k)
  let m : Set G → ℝ := fun A => L (fun k => f k A)
  have ht : ∀ A, Tendsto (fun k => f k A) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (m A)) :=
    fun A => tendsto_L _ (fun k => fI k A)
  refine ⟨m, ⟨fun A => ?_, ?_, fun A B hAB => ?_⟩, fun g A => ?_, fun x => ?_⟩
  · exact ge_of_tendsto' (ht A) fun k => (fm k).1 A
  · have h1 : Tendsto (fun k => f k Set.univ) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 1) := by
      simp only [fun k => (fm k).2.1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (ht _) h1
  · have h2 : Tendsto (fun k => f k (A ∪ B)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (m A + m B)) := by
      simp only [fun k => (fm k).2.2 A B hAB]
      exact (ht A).add (ht B)
    exact tendsto_nhds_unique (ht _) h2
  · have h3 : (fun k => f k ((fun x => g * x * g⁻¹) '' A)) = fun k => f k A := by
      funext k
      simp only [hf]
      rw [unif_inv (C k) (fun x => g * x * g⁻¹) (fun a b h => by simpa using h)
        (fun x => hcl k g x) A]
    exact tendsto_nhds_unique (ht _) (h3 ▸ ht A)
  · have hev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), f k {x} = 0 := by
      have hfinset : {k | x ∈ C k}.Finite :=
        Set.Subsingleton.finite fun j hj k hk => hsub x j k hj hk
      refine Filter.mem_of_superset (Filter.mem_hyperfilter_of_finite_compl (s := {k | x ∉ C k})
        (by rw [show ({k | x ∉ C k} : Set ℕ)ᶜ = {k | x ∈ C k} by ext; simp]; exact hfinset)) ?_
      intro k hk
      have hk' : x ∉ C k := hk
      simp only [hf, Set.mem_ofPred_eq]
      rw [Set.singleton_inter_eq_empty.2 hk', Set.ncard_empty]
      simp
    exact tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))

end group

end OMA.M248173

open OMA.M248173 OMA.S_mo_248173 in
theorem OMA.solution : type_of% @OMA.S_mo_248173.main := by
  intro G _ hFM
  constructor
  · -- part 1
    constructor
    · intro hno g hg
      by_contra hfin
      rw [Set.not_infinite] at hfin
      apply hno
      let S : Set {x : G // x ≠ 1} := Subtype.val ⁻¹' conjClass g
      have hS : S.Finite := hfin.preimage Subtype.val_injective.injOn
      have hSne : S.Nonempty := ⟨⟨g, hg⟩, mem_conjClass_self g⟩
      refine ⟨fun A => ((A ∩ S).ncard : ℝ) / S.ncard, unif_mean S hS hSne, fun h A => ?_⟩
      simp only
      rw [unif_inv S _ (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
        (fun x => conj_mem_iff h g x.1) A]
    · rintro hicc ⟨m, hm, hinv⟩
      let _ := conjAct (G := G) (fun x => x ≠ 1) (fun g x hx => conj_ne_one hx)
      obtain ⟨x, hx⟩ := hFM {x : G // x ≠ 1} m hm (fun g A => hinv g A)
      exact hicc x.1 x.2 ((hx.image Subtype.val).subset
        (conjClass_sub_orbit (fun x => x ≠ 1) (fun g x hx => conj_ne_one hx) x))
  · -- part 2
    constructor
    · intro hno
      by_contra hinf
      apply hno
      have hR : (conjClass '' fcCenter G).Infinite := by
        intro hR
        apply hinf
        refine (hR.sUnion ?_).subset ?_
        · rintro _ ⟨g, hg, rfl⟩; exact hg
        · intro g hg
          exact Set.mem_sUnion.2 ⟨conjClass g, ⟨g, hg, rfl⟩, mem_conjClass_self g⟩
      let e := hR.natEmbedding
      have he : ∀ k, ∃ g ∈ fcCenter G, conjClass g = (e k).1 := fun k => (e k).2
      choose g hg hge using he
      refine atomless_mean (fun k => (e k).1) (fun k => hge k ▸ hg k)
        (fun k => ⟨g k, hge k ▸ mem_conjClass_self (g k)⟩)
        (fun k h x => by rw [← hge k]; exact conj_mem_iff h (g k) x) ?_
      intro x j k hj hk
      rw [← hge j] at hj
      rw [← hge k] at hk
      apply e.injective
      apply Subtype.ext
      rw [← hge j, ← hge k, ← conjClass_eq hj, ← conjClass_eq hk]
    · rintro hfin ⟨m, hm, hinv, h0⟩
      have hP : ∀ (g x : G), x ∉ fcCenter G → g * x * g⁻¹ ∉ fcCenter G := by
        intro g x hx hgx
        apply hx
        have : conjClass (g * x * g⁻¹) = conjClass x := conjClass_eq ⟨g, rfl⟩
        show (conjClass x).Finite
        rw [← this]; exact hgx
      let _ := conjAct (G := G) (fun x => x ∉ fcCenter G) hP
      have hmF : m (fcCenter G) = 0 := mean_finite hm h0 hfin
      have hmC : m (fcCenter G)ᶜ = 1 := by
        have := hm.2.2 (fcCenter G) (fcCenter G)ᶜ disjoint_compl_right
        rw [Set.union_compl_self, hm.2.1, hmF] at this
        linarith
      let m' : Set {x : G // x ∉ fcCenter G} → ℝ := fun A => m (Subtype.val '' A)
      have hm' : IsMean m' := by
        refine ⟨fun A => hm.1 _, ?_, fun A B hAB => ?_⟩
        · show m (Subtype.val '' Set.univ) = 1
          rw [Set.image_univ, Subtype.range_coe_subtype]
          exact hmC
        · show m (Subtype.val '' (A ∪ B)) = m (Subtype.val '' A) + m (Subtype.val '' B)
          rw [Set.image_union]
          exact hm.2.2 _ _ ((Set.disjoint_image_iff Subtype.val_injective).2 hAB)
      have hinv' : IsActionInvariant G m' := by
        intro g A
        show m (Subtype.val '' ((fun x => g • x) '' A)) = m (Subtype.val '' A)
        rw [Set.image_image]
        have : (fun x : {x : G // x ∉ fcCenter G} => (g • x).1) = (fun y => g * y * g⁻¹) ∘ Subtype.val :=
          rfl
        rw [this, Set.image_comp]
        exact hinv g _
      obtain ⟨x, hx⟩ := hFM _ m' hm' hinv'
      exact x.2 ((hx.image Subtype.val).subset (conjClass_sub_orbit _ hP x))
