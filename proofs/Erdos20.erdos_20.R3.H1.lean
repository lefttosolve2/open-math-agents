import OMAReductions.R_Erdos20_erdos_20_R3
import Mathlib

/-!
# Proof of Erdos20.erdos_20.R3.H1

Proves ground-set compression to `Finset (Finset ℕ)` and the Erdős–Rado transversal bound
`U.card ≤ (k - 1) * n` for `k`-sunflower-free `n`-uniform families:

1. **Finite subfamily extraction**: Since `1 ≤ m ≤ F.ncard`, `F` is finite (`Set.finite_of_ncard_ne_zero`),
   so its `toFinset` contains an `m`-element subfamily `F₀ ⊆ F.toFinset`. Each `A ∈ F₀` has
   `A.ncard = n ≥ 1`, hence is finite (`A.toFinset` of cardinality `n`).
2. **Ground-set compression**: The finite union `V = F₀.biUnion (fun A => A.toFinset)` has
   an equivalence `e : V ≃ Fin V.card` (`Finset.equivFin`). Mapping each `A ∈ F₀` to
   `φ A = (A.toFinset).attach.image (fun x => (e ⟨x.1, ...⟩).val)` yields an `n`-uniform
   `G : Finset (Finset ℕ)` of size `m` that preserves intersections (`φ A ∩ φ B = φ (A ∩ B)`)
   and is therefore `k`-sunflower-free.
3. **Erdős–Rado transversal extraction**: Choose a maximum-cardinality pairwise-disjoint
   subfamily `M ⊆ G`. Since `M` is a sunflower with kernel `∅`, `M.card ≤ k - 1`. Letting
   `U = M.biUnion id`, we have `U.card ≤ M.card * n ≤ (k - 1) * n`, and by maximality of `M`,
   every `A ∈ G` intersects `U` (otherwise `insert A M` would be a strictly larger pairwise-disjoint
   subfamily of `G`).
-/

open Finset Set
open scoped Classical

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R3.H1 := by
  classical
  unfold OMA.R_Erdos20_erdos_20_R3.H1
  intro α n k m F hn hk hm hunif hcard hnosun
  -- Step 1: Extract an `m`-element finite subfamily `F₀ ⊆ F`.
  have hF_fin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hF_card : m ≤ hF_fin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card F hF_fin]
  obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := Finset.exists_subset_card_eq hF_card
  have hF₀_mem : ∀ A ∈ F₀, A ∈ F := fun A hA => hF_fin.mem_toFinset.mp (hF₀_sub hA)
  have hA_fin : ∀ A ∈ F₀, A.Finite := fun A hA =>
    Set.finite_of_ncard_ne_zero (by rw [hunif A (hF₀_mem A hA)]; omega)
  -- Step 2: Compress the finite union of `F₀` into `ℕ`.
  let toFin : Set α → Finset α := fun A =>
    if h : A.Finite then h.toFinset else ∅
  have htoFin_mem : ∀ A ∈ F₀, ∀ x : α, x ∈ toFin A ↔ x ∈ A := by
    intro A hA x
    simp [toFin, hA_fin A hA]
  have htoFin_card : ∀ A ∈ F₀, (toFin A).card = n := by
    intro A hA
    have hfin := hA_fin A hA
    simp only [toFin, dif_pos hfin]
    rw [← Set.ncard_eq_toFinset_card A hfin]
    exact hunif A (hF₀_mem A hA)
  let V : Finset α := F₀.biUnion toFin
  let e : V ≃ Fin V.card := V.equivFin
  let code : α → ℕ := fun x =>
    if hx : x ∈ V then (e ⟨x, hx⟩).val else 0
  have hcode_inj : Set.InjOn code (V : Set α) := by
    intro x hx y hy hxy
    have hx' : x ∈ V := Finset.mem_coe.mp hx
    have hy' : y ∈ V := Finset.mem_coe.mp hy
    simp only [code, dif_pos hx', dif_pos hy'] at hxy
    have heq : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := Fin.ext hxy
    exact congrArg Subtype.val (e.injective heq)
  let φ : Set α → Finset ℕ := fun A => (toFin A).image code
  have hφ_inj : Set.InjOn φ (F₀ : Set (Set α)) := by
    intro A hA B hB hAB
    have hA' : A ∈ F₀ := Finset.mem_coe.mp hA
    have hB' : B ∈ F₀ := Finset.mem_coe.mp hB
    ext x
    rw [← htoFin_mem A hA' x, ← htoFin_mem B hB' x]
    constructor
    · intro hxA
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨A, hA', hxA⟩
      have hmem : code x ∈ φ B := hAB ▸ Finset.mem_image_of_mem code hxA
      obtain ⟨y, hyB, hy_eq⟩ := Finset.mem_image.mp hmem
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨B, hB', hyB⟩
      have hxy : y = x := hcode_inj (Finset.mem_coe.mpr hyV) (Finset.mem_coe.mpr hxV) hy_eq
      rwa [← hxy]
    · intro hxB
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨B, hB', hxB⟩
      have hmem : code x ∈ φ A := hAB.symm ▸ Finset.mem_image_of_mem code hxB
      obtain ⟨y, hyA, hy_eq⟩ := Finset.mem_image.mp hmem
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨A, hA', hyA⟩
      have hxy : y = x := hcode_inj (Finset.mem_coe.mpr hyV) (Finset.mem_coe.mpr hxV) hy_eq
      rwa [← hxy]
  let G : Finset (Finset ℕ) := F₀.image φ
  have hG_card : G.card = m := by
    rw [Finset.card_image_of_injOn hφ_inj, hF₀_card]
  have hG_unif : ∀ B ∈ G, B.card = n := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    have hinjA : Set.InjOn code (toFin A : Set α) :=
      hcode_inj.mono (fun x hx => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_coe.mp hx⟩))
    rw [Finset.card_image_of_injOn hinjA, htoFin_card A hA]
  have hG_nosun : ¬ ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K := by
    rintro ⟨S, hSG, hSc, K, hSK⟩
    let S₀ : Finset (Set α) := F₀.filter (fun A => φ A ∈ S)
    have hS₀_img : S₀.image φ = S := by
      ext B
      simp only [Finset.mem_image, S₀, Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨_, hφA⟩, rfl⟩; exact hφA
      · intro hBS
        obtain ⟨A, hAF₀, rfl⟩ := Finset.mem_image.mp (hSG hBS)
        exact ⟨A, ⟨hAF₀, hBS⟩, rfl⟩
    have hS₀_card : S₀.card = k := by
      have hinj : Set.InjOn φ (S₀ : Set (Set α)) :=
        hφ_inj.mono (fun A hA => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1)
      rw [← Finset.card_image_of_injOn hinj, hS₀_img, hSc]
    have hS₀_sub : (S₀ : Set (Set α)) ⊆ F := fun A hA =>
      hF₀_mem A (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1
    let K₀ : Set α := {x ∈ (V : Set α) | code x ∈ K}
    apply hnosun
    refine ⟨(S₀ : Set (Set α)), hS₀_sub, by rw [Set.ncard_coe_finset, hS₀_card], ⟨K₀, ?_⟩⟩
    intro A hA B hB hAB
    have hAF₀ : A ∈ F₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1
    have hBF₀ : B ∈ F₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).1
    have hφA : φ A ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hφB : φ B ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hφne : φ A ≠ φ B := fun h => hAB (hφ_inj (Finset.mem_coe.mpr hAF₀) (Finset.mem_coe.mpr hBF₀) h)
    have hinter : φ A ∩ φ B = K := hSK (φ A) hφA (φ B) hφB hφne
    ext x
    simp only [Set.mem_inter_iff, K₀, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxA, hxB⟩
      have hxA' : x ∈ toFin A := (htoFin_mem A hAF₀ x).mpr hxA
      have hxB' : x ∈ toFin B := (htoFin_mem B hBF₀ x).mpr hxB
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨A, hAF₀, hxA'⟩
      have hcode_mem : code x ∈ φ A ∩ φ B :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem code hxA', Finset.mem_image_of_mem code hxB'⟩
      exact ⟨Finset.mem_coe.mpr hxV, hinter ▸ hcode_mem⟩
    · rintro ⟨hxV, hcodeK⟩
      have hcode_mem : code x ∈ φ A ∩ φ B := hinter.symm ▸ hcodeK
      obtain ⟨y₁, hy₁, hy₁_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hcode_mem).1
      obtain ⟨y₂, hy₂, hy₂_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hcode_mem).2
      have hy₁V : y₁ ∈ V := Finset.mem_biUnion.mpr ⟨A, hAF₀, hy₁⟩
      have hy₂V : y₂ ∈ V := Finset.mem_biUnion.mpr ⟨B, hBF₀, hy₂⟩
      have heq1 : y₁ = x := hcode_inj (Finset.mem_coe.mpr hy₁V) hxV hy₁_eq
      have heq2 : y₂ = x := hcode_inj (Finset.mem_coe.mpr hy₂V) hxV hy₂_eq
      exact ⟨(htoFin_mem A hAF₀ x).mp (heq1 ▸ hy₁), (htoFin_mem B hBF₀ x).mp (heq2 ▸ hy₂)⟩
  -- Step 3: Choose a maximum pairwise-disjoint subfamily `M ⊆ G` and form `U = M.biUnion id`.
  let DisjFams : Finset (Finset (Finset ℕ)) :=
    G.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hempty_mem : ∅ ∈ DisjFams := by
    simp [DisjFams]
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image DisjFams Finset.card ⟨∅, hempty_mem⟩
  have hMG : M ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM_disj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hM_mem).2
  have hM_lt_k : M.card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨S, hSM, hSc⟩ := Finset.exists_subset_card_eq hge
    apply hG_nosun
    refine ⟨S, hSM.trans hMG, hSc, ∅, fun A hA B hB hne => ?_⟩
    exact Finset.disjoint_iff_inter_eq_empty.mp (hM_disj A (hSM hA) B (hSM hB) hne)
  let U : Finset ℕ := M.biUnion id
  have hU_card : U.card ≤ (k - 1) * n := by
    calc U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
      _ = ∑ _A ∈ M, n := Finset.sum_congr rfl fun A hA => hG_unif A (hMG hA)
      _ = M.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k - 1) * n := Nat.mul_le_mul_right n (by omega)
  have hU_hit : ∀ A ∈ G, (A ∩ U).Nonempty := by
    intro A hAG
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj_all : ∀ B ∈ M, Disjoint A B := by
      intro B hBM
      rw [Finset.disjoint_iff_inter_eq_empty]
      apply Finset.subset_empty.mp
      rw [← hempty]
      intro x hx
      have hx' := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_biUnion.mpr ⟨B, hBM, hx'.2⟩⟩
    have hA_notM : A ∉ M := by
      intro hAM
      have hdisjAA : Disjoint A A := hdisj_all A hAM
      have hA_empty : A = ∅ := disjoint_self.mp hdisjAA
      have hAc : A.card = n := hG_unif A hAG
      rw [hA_empty, Finset.card_empty] at hAc
      omega
    have hM'_mem : insert A M ∈ DisjFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAG hMG), ?_⟩
      intro X hX Y hY hne
      rcases Finset.mem_insert.mp hX with rfl | hXM <;>
        rcases Finset.mem_insert.mp hY with rfl | hYM
      · exact absurd rfl hne
      · exact hdisj_all Y hYM
      · exact (hdisj_all X hXM).symm
      · exact hM_disj X hXM Y hYM hne
    have hle := hM_max (insert A M) hM'_mem
    rw [Finset.card_insert_of_notMem hA_notM] at hle
    omega
  exact ⟨G, U, hG_card, hG_unif, hU_card, hU_hit, hG_nosun⟩
