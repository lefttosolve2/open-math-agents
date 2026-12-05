import OMAStatements.S_mo_162178
import Mathlib

open OMA.S_mo_162178

lemma oma162178_good {d : ℕ} (S B : Finset (Space d)) (hB : fullClosed S B) (hne : B ≠ S) :
    ∃ x, x ∈ S ∧ x ∉ B ∧ ∀ B' : Finset (Space d), (∀ z, z ∈ B' ↔ z = x ∨ z ∈ B) →
      fullClosed S B' := by
  classical
  obtain ⟨hBS, hcl, hspan⟩ := hB
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    apply hne
    symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 : x ∈ spanPts S := subset_affineSpan ℝ _ (Finset.mem_coe.2 hx)
    rw [← hspan] at h1
    simp [spanPts] at h1
    exact AffineSubspace.notMem_bot _ _ x h1
  have hX : (S \ B).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hSB
    exact hne (Finset.Subset.antisymm hBS hSB)
  obtain ⟨x, hxX, hmin⟩ := Finset.exists_min_image (S \ B)
    (fun x => (S.filter (fun z => z ∈ hull (insert x B))).card) hX
  have hxS : x ∈ S := (Finset.mem_sdiff.1 hxX).1
  have hxB : x ∉ B := (Finset.mem_sdiff.1 hxX).2
  refine ⟨x, hxS, hxB, ?_⟩
  intro B' hB'
  have hB'eq : B' = insert x B := by
    ext z
    rw [hB', Finset.mem_insert]
  subst hB'eq
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hxS
    · exact hBS hz
  · intro y hyS hyhull
    by_contra hyB'
    have hyx : y ≠ x := fun h => hyB' (h ▸ Finset.mem_insert_self _ _)
    have hyB : y ∉ B := fun h => hyB' (Finset.mem_insert_of_mem h)
    have hyX : y ∈ S \ B := Finset.mem_sdiff.2 ⟨hyS, hyB⟩
    have hsub : hull (insert y B) ⊆ hull (insert x B) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact hyhull
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hz))
    have hxnot : x ∉ hull (insert y B) := by
      intro hxin
      unfold OMA.S_mo_162178.hull at hxin hyhull
      rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hBne), mem_convexJoin]
        at hxin hyhull
      obtain ⟨y1, hy1, b, hb, a1, a2, ha1, ha2, ha12, hxeq⟩ := hxin
      obtain ⟨x1, hx1, b', hb', c1, c2, hc1, hc2, hc12, hyeq⟩ := hyhull
      rw [Set.mem_singleton_iff] at hy1 hx1
      subst hy1
      subst hx1
      by_cases ha2z : a2 = 0
      · have ha1one : a1 = 1 := by linarith
        rw [ha2z, ha1one, one_smul, zero_smul, add_zero] at hxeq
        exact hyx hxeq
      · have ha2pos : 0 < a2 := lt_of_le_of_ne ha2 (Ne.symm ha2z)
        have hc : 0 < 1 - a1 * c1 := by nlinarith
        have hx2 : a1 • (c1 • x1 + c2 • b') + a2 • b = x1 := by
          rw [hyeq]
          exact hxeq
        have h1 : (1 - a1 * c1) • x1 = (a1 * c2) • b' + a2 • b := by
          have h2 : (a1 * c2) • b' + a2 • b
              = (a1 • (c1 • x1 + c2 • b') + a2 • b) - (a1 * c1) • x1 := by module
          rw [h2, hx2]
          module
        have hxe : x1 = (a1 * c2 / (1 - a1 * c1)) • b' + (a2 / (1 - a1 * c1)) • b := by
          have h3 : x1 = (1 - a1 * c1)⁻¹ • ((1 - a1 * c1) • x1) := by
            rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          rw [h3, h1, smul_add, smul_smul, smul_smul]
          congr 2 <;> ring
        have hconv := convex_convexHull ℝ (B : Set (Space d))
        have hsum : a1 * c2 / (1 - a1 * c1) + a2 / (1 - a1 * c1) = 1 := by
          rw [← add_div, div_eq_one_iff_eq hc.ne']
          linear_combination a1 * hc12 + ha12
        have hxmem : x1 ∈ convexHull ℝ (B : Set (Space d)) := by
          rw [hxe]
          exact hconv hb' hb (div_nonneg (mul_nonneg ha1 hc2) hc.le)
            (div_nonneg ha2 hc.le) hsum
        exact hxB (hcl x1 hxS hxmem)
    have hlt : (S.filter (fun z => z ∈ hull (insert y B))).card
        < (S.filter (fun z => z ∈ hull (insert x B))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right _ (fun z _ hz => hsub hz))]
      exact ⟨x, Finset.mem_filter.2 ⟨hxS, subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_insert_self x B))⟩,
        fun h => hxnot (Finset.mem_filter.1 h).2⟩
    exact absurd (hmin y hyX) (not_le.2 hlt)
  · apply le_antisymm
    · apply affineSpan_mono ℝ
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact Finset.mem_coe.2 hxS
      · exact Finset.mem_coe.2 (hBS hz)
    · rw [← hspan]
      apply affineSpan_mono ℝ
      intro z hz
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hz))

theorem OMA.solution : type_of% @OMA.S_mo_162178.main := by
  classical
  intro d S hS
  have hSint : ∀ x ∈ S, integral x := fun x hx => ((hS x).1 hx).1
  constructor
  · have hcont : ∀ B : {B // fullClosed S B}, contained S (hull B.val) := by
      intro B
      obtain ⟨hBS, hcl, hspan⟩ := B.2
      refine And.intro ?_ (And.intro ?_ ⟨B.val, fun v hv => hSint v (hBS hv), rfl⟩)
      · exact convexHull_mono (Finset.coe_subset.2 hBS)
      · show affineSpan ℝ (convexHull ℝ (B.val : Set (Space d))) = spanPts S
        rw [affineSpan_convexHull]
        exact hspan
    have hinj : Function.Injective
        (fun B : {B // fullClosed S B} => (⟨hull B.val, hcont B⟩ : {K // contained S K})) := by
      intro B1 B2 h
      have h' : hull B1.val = hull B2.val := congrArg Subtype.val h
      obtain ⟨h1S, h1cl, -⟩ := B1.2
      obtain ⟨h2S, h2cl, -⟩ := B2.2
      apply Subtype.ext
      apply Finset.Subset.antisymm
      · intro x hx
        exact h2cl x (h1S hx) (by rw [← h']; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
      · intro x hx
        exact h1cl x (h2S hx) (by rw [h']; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    have hsurj : Function.Surjective
        (fun B : {B // fullClosed S B} => (⟨hull B.val, hcont B⟩ : {K // contained S K})) := by
      rintro ⟨K, hK1, hK2, V, hVint, rfl⟩
      have hVB : V ⊆ S.filter (fun z => z ∈ hull V) := by
        intro v hv
        have hvK : v ∈ hull V := subset_convexHull ℝ _ (Finset.mem_coe.2 hv)
        exact Finset.mem_filter.2 ⟨(hS v).2 ⟨hVint v hv, hK1 hvK⟩, hvK⟩
      have hBK : hull (S.filter (fun z => z ∈ hull V)) = hull V := by
        apply Set.Subset.antisymm
        · apply convexHull_min _ (convex_convexHull ℝ _)
          intro z hz
          exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
        · exact convexHull_mono (Finset.coe_subset.2 hVB)
      have hfc : fullClosed S (S.filter (fun z => z ∈ hull V)) := by
        refine And.intro (Finset.filter_subset _ _) (And.intro ?_ ?_)
        · intro x hxS hxh
          rw [hBK] at hxh
          exact Finset.mem_filter.2 ⟨hxS, hxh⟩
        · show affineSpan ℝ ((S.filter (fun z => z ∈ hull V) : Finset (Space d)) : Set (Space d))
            = spanPts S
          rw [← affineSpan_convexHull, ← hK2]
          exact congrArg (affineSpan ℝ) hBK
      exact ⟨⟨_, hfc⟩, Subtype.ext hBK⟩
    exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun B => rfl⟩
  · have hgood : ∀ B : {B // fullClosed S B}, B.val ≠ S →
        ∃ x ∈ S \ B.val, fullClosed S (insert x B.val) := by
      intro B hne
      obtain ⟨x, hxS, hxB, hx⟩ := oma162178_good S B.val B.2 hne
      exact ⟨x, Finset.mem_sdiff.2 ⟨hxS, hxB⟩, hx _ (fun z => Finset.mem_insert)⟩
    have hp : ∃ parent : {B // fullClosed S B} → {B // fullClosed S B},
        (∀ B, B.val = S → (parent B).val = S) ∧
        (∀ B, B.val ≠ S → ∃ x ∈ S \ B.val, (parent B).val = insert x B.val) := by
      refine ⟨fun B => if h : B.val = S then B else
        ⟨insert (Classical.choose (hgood B h)) B.val,
          (Classical.choose_spec (hgood B h)).2⟩, ?_, ?_⟩
      · intro B h
        simp only [dif_pos h]
        exact h
      · intro B h
        refine ⟨Classical.choose (hgood B h), (Classical.choose_spec (hgood B h)).1, ?_⟩
        simp only [dif_neg h]
    obtain ⟨parent, hp1, hp2⟩ := hp
    refine ⟨parent, hp1, hp2, ?_⟩
    have hiter : ∀ n : ℕ, ∀ B : {B // fullClosed S B}, S.card - B.val.card = n →
        (parent^[n] B).val = S := by
      intro n
      induction n with
      | zero =>
        intro B hn
        obtain ⟨hBS, -, -⟩ := B.2
        have h1 : B.val = S := Finset.eq_of_subset_of_card_le hBS (by omega)
        simpa using h1
      | succ n ih =>
        intro B hn
        have hne : B.val ≠ S := by
          intro h
          rw [h] at hn
          omega
        obtain ⟨x, hx, hpx⟩ := hp2 B hne
        rw [Function.iterate_succ_apply]
        apply ih
        rw [hpx, Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hx).2]
        omega
    intro B
    exact hiter _ B rfl
