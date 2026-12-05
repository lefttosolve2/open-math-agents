import OMAStatements.S_mo_162178
import Mathlib

open OMA.S_mo_162178 Set
open scoped Classical

namespace G4aux162178

lemma cvx_aux {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (hs : Convex ℝ s)
    (x y p q : E) (hp : p ∈ s) (hq : q ∈ s) (a1 b1 a2 b2 : ℝ)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hab1 : a1 + b1 = 1)
    (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) (hab2 : a2 + b2 = 1)
    (hy : a1 • x + b1 • p = y) (hxe : a2 • y + b2 • q = x) (hxs : x ∉ s) : y = x := by
  have ha1' : a1 ≤ 1 := by linarith
  have ha2' : a2 ≤ 1 := by linarith
  have hb1' : b1 = 1 - a1 := by linarith
  have hb2' : b2 = 1 - a2 := by linarith
  have hle : a2 * a1 ≤ 1 := by nlinarith [mul_nonneg ha2 (sub_nonneg.2 ha1')]
  by_cases h : a2 * a1 = 1
  · have h3 : a2 = 1 := by nlinarith [mul_nonneg ha2 (sub_nonneg.2 ha1')]
    have h4 : a1 = 1 := by rw [h3] at h; linarith
    have h5 : b1 = 0 := by linarith
    rw [← hy, h4, h5]
    simp
  · exfalso
    apply hxs
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 - a2 * a1 := ⟨_, rfl⟩
    have hc : 0 < c := by
      rw [hcdef]
      rcases lt_or_eq_of_le hle with h' | h'
      · linarith
      · exact absurd h' h
    have e : x = a2 • (a1 • x + b1 • p) + b2 • q := by rw [hy, hxe]
    have h2 : c • x = (a2 * b1) • p + b2 • q := by
      have e1 : c • x = x - (a2 * a1) • x := by rw [hcdef]; module
      have e2 : x - (a2 * a1) • x = (a2 • (a1 • x + b1 • p) + b2 • q) - (a2 * a1) • x := by
        rw [← e]
      rw [e1, e2]
      module
    have e3 : x = (a2 * b1 / c) • p + (b2 / c) • q := by
      calc x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        _ = c⁻¹ • ((a2 * b1) • p + b2 • q) := by rw [h2]
        _ = (a2 * b1 / c) • p + (b2 / c) • q := by
          rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    rw [e3]
    refine hs hp hq (div_nonneg (mul_nonneg ha2 hb1) hc.le) (div_nonneg hb2 hc.le) ?_
    rw [← add_div, div_eq_one_iff_eq hc.ne', hcdef, hb1', hb2']
    ring

lemma key {d : ℕ} (S B : Finset (Space d)) (hB : fullClosed S B) (hne : B ≠ S) :
    ∃ x ∈ S \ B, fullClosed S (insert x B) := by
  obtain ⟨hBS, hcl, hspan⟩ := hB
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hne
      have h1 : affineSpan ℝ ((S : Finset (Space d)) : Set (Space d)) = ⊥ := by
        have h0 : spanPts (∅ : Finset (Space d)) = spanPts S := hspan
        unfold spanPts at h0
        rw [← h0]
        simp
      have h2 := (affineSpan_eq_bot ℝ).1 h1
      exact (Finset.coe_eq_empty.1 h2).symm
    · exact h
  have hT : (S \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (Finset.Subset.antisymm hBS (Finset.sdiff_eq_empty_iff_subset.1 h))
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (S \ B)
    (fun x => (S.filter (fun y => y ∈ hull (insert x B))).card) hT
  have hxS : x ∈ S := (Finset.mem_sdiff.1 hx).1
  have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
  have hxH : x ∉ convexHull ℝ (B : Set (Space d)) := fun h => hxB (hcl x hxS h)
  have hins : ∀ z : Space d, hull (insert z B) =
      convexJoin ℝ {z} (convexHull ℝ (B : Set (Space d))) := by
    intro z
    unfold hull
    rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hBne)]
  refine ⟨x, hx, Finset.insert_subset hxS hBS, ?_, ?_⟩
  · intro y hyS hy
    by_contra hyn
    have hyx : y ≠ x := fun h => hyn (h ▸ Finset.mem_insert_self _ _)
    have hyB : y ∉ B := fun h => hyn (Finset.mem_insert_of_mem h)
    have hy' : y ∈ S \ B := Finset.mem_sdiff.2 ⟨hyS, hyB⟩
    have hsub : hull (insert y B) ⊆ hull (insert x B) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro z hz
      rw [Finset.coe_insert] at hz
      rcases hz with rfl | hz
      · exact hy
      · exact subset_convexHull ℝ _ (by rw [Finset.coe_insert]; exact Or.inr hz)
    have hle := hmin y hy'
    have hfs : S.filter (fun z => z ∈ hull (insert y B)) ⊆
        S.filter (fun z => z ∈ hull (insert x B)) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hsub hz.2⟩
    have heq := Finset.eq_of_subset_of_card_le hfs hle
    have hxy : x ∈ hull (insert y B) := by
      have h1 : x ∈ S.filter (fun z => z ∈ hull (insert x B)) :=
        Finset.mem_filter.2 ⟨hxS, subset_convexHull ℝ _
          (by rw [Finset.coe_insert]; exact Or.inl rfl)⟩
      rw [← heq] at h1
      exact (Finset.mem_filter.1 h1).2
    rw [hins x, mem_convexJoin] at hy
    rw [hins y, mem_convexJoin] at hxy
    obtain ⟨x', hx', p, hp, a1, b1, ha1, hb1, hab1, hyeq⟩ := hy
    obtain ⟨y', hy'', q, hq, a2, b2, ha2, hb2, hab2, hxeq⟩ := hxy
    rw [mem_singleton_iff] at hx' hy''
    subst hx' hy''
    exact hyx (cvx_aux _ (convex_convexHull ℝ _) x' y' p q hp hq a1 b1 a2 b2 ha1 hb1 hab1
      ha2 hb2 hab2 hyeq hxeq hxH)
  · show affineSpan ℝ ((insert x B : Finset (Space d)) : Set (Space d)) = spanPts S
    apply le_antisymm
    · exact affineSpan_mono ℝ (Finset.coe_subset.2 (Finset.insert_subset hxS hBS))
    · have h0 : spanPts B = spanPts S := hspan
      rw [← h0]
      exact affineSpan_mono ℝ (Finset.coe_subset.2 (Finset.subset_insert _ _))

end G4aux162178

open G4aux162178 in
theorem OMA.solution : type_of% @OMA.S_mo_162178.main := by
  intro d S hS
  constructor
  · have hcont : ∀ B : Finset (Space d), fullClosed S B → contained S (hull B) := by
      intro B hB
      refine ⟨convexHull_mono (Finset.coe_subset.2 hB.1), ?_, ⟨B, fun v hv => ((hS v).1 (hB.1 hv)).1, rfl⟩⟩
      exact (affineSpan_convexHull _).trans hB.2.2
    refine ⟨Equiv.ofBijective (fun B => ⟨hull B.1, hcont B.1 B.2⟩) ⟨?_, ?_⟩, fun B => rfl⟩
    · intro B B' h
      have h' : hull B.1 = hull B'.1 := congrArg Subtype.val h
      apply Subtype.ext
      apply Finset.Subset.antisymm
      · intro x hx
        have h1 : x ∈ hull B.1 := subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
        rw [h'] at h1
        exact B'.2.2.1 x (B.2.1 hx) h1
      · intro x hx
        have h1 : x ∈ hull B'.1 := subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
        rw [← h'] at h1
        exact B.2.2.1 x (B'.2.1 hx) h1
    · rintro ⟨K, hK1, hK2, V, hV, rfl⟩
      obtain ⟨B0, hB0def⟩ : ∃ B0 : Finset (Space d), B0 = S.filter (fun x => x ∈ hull V) :=
        ⟨_, rfl⟩
      have hVB : (V : Set (Space d)) ⊆ (B0 : Set (Space d)) := by
        intro v hv
        rw [hB0def]
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨(hS v).2 ⟨hV v (Finset.mem_coe.1 hv), hK1 (subset_convexHull ℝ _ hv)⟩,
            subset_convexHull ℝ _ hv⟩)
      have hB0K : hull B0 ⊆ hull V := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        rw [hB0def] at hx
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have hEq : hull B0 = hull V := Subset.antisymm hB0K (convexHull_mono hVB)
      refine ⟨⟨B0, ?_, ?_, ?_⟩, Subtype.ext hEq⟩
      · rw [hB0def]; exact Finset.filter_subset _ _
      · intro x hxS hx
        rw [hB0def]
        exact Finset.mem_filter.2 ⟨hxS, hB0K hx⟩
      · show affineSpan ℝ (B0 : Set (Space d)) = spanPts S
        rw [← hK2, ← hEq]
        exact (affineSpan_convexHull _).symm
  · have hkey : ∀ (B : {B // fullClosed S B}), B.val ≠ S →
        ∃ x ∈ S \ B.val, fullClosed S (insert x B.val) :=
      fun B h => key S B.val B.2 h
    obtain ⟨parent, hparent⟩ : ∃ parent : {B // fullClosed S B} → {B // fullClosed S B},
        parent = fun B => if h : B.val = S then B else
          ⟨insert (Classical.choose (hkey B h)) B.val, (Classical.choose_spec (hkey B h)).2⟩ :=
      ⟨_, rfl⟩
    have hp1 : ∀ B, B.val = S → (parent B).val = S := by
      intro B h
      rw [hparent]
      simp only [dif_pos h]
      exact h
    have hp2 : ∀ B, B.val ≠ S → ∃ x ∈ S \ B.val, (parent B).val = insert x B.val := by
      intro B h
      refine ⟨Classical.choose (hkey B h), (Classical.choose_spec (hkey B h)).1, ?_⟩
      rw [hparent]
      simp only [dif_neg h]
    refine ⟨parent, hp1, hp2, ?_⟩
    have hit : ∀ n (B : {B // fullClosed S B}), S.card - B.val.card = n →
        (parent^[n] B).val = S := by
      intro n
      induction n with
      | zero =>
        intro B hB
        have h1 : B.val = S := Finset.eq_of_subset_of_card_le B.2.1 (by omega)
        simpa using h1
      | succ n ih =>
        intro B hB
        have hne : B.val ≠ S := by
          intro h
          rw [h] at hB
          omega
        obtain ⟨x, hx, hxe⟩ := hp2 B hne
        rw [Function.iterate_succ_apply]
        apply ih
        rw [hxe]
        first | rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hx).2] | rw [Finset.card_insert_of_not_mem (Finset.mem_sdiff.1 hx).2]
        omega
    intro B
    exact hit _ B rfl
