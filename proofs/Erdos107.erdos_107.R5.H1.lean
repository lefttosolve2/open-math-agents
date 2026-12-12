import OMAReductions.R_Erdos107_erdos_107_R5

-- Proof of Erdos107.erdos_107.R5.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos107.erdos_107.R5.H1`

Constructs an explicit invertible linear shear `φ_t : (x, y) ↦ (x + t * y, y)` avoiding all
pairwise slopes of `P : Finset ℝ²` (using `t = (∑ s ∈ badSlopes, |s|) + 1`), proves affine
invariance of `NonTrilinear` and `HasConvexNGon`, and sorts the sheared points by their strictly
distinct first coordinates via `Finset.orderEmbOfFin`.
-/

namespace OMA.P_Erdos107_erdos_107_R5_H1

open EuclideanGeometry Finset

noncomputable def shearLinear (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 - t * p 1 else p 1)
  map_add' p q := by
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp <;> ring
  map_smul' c p := by
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp <;> ring
  left_inv p := by
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp
  right_inv p := by
    ext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp

lemma shearLinear_apply_zero (t : ℝ) (p : ℝ²) :
    shearLinear t p 0 = p 0 + t * p 1 := by
  simp [shearLinear]

lemma shearLinear_apply_one (t : ℝ) (p : ℝ²) :
    shearLinear t p 1 = p 1 := by
  simp [shearLinear]

lemma affineEquiv_preserves_nonTrilinear (φ : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Set ℝ²}
    (hS : NonTrilinear S) : NonTrilinear (φ '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab hbc hac hcoll
  have hab' : a ≠ b := fun h => hab (congrArg φ h)
  have hbc' : b ≠ c := fun h => hbc (congrArg φ h)
  have hac' : a ≠ c := fun h => hac (congrArg φ h)
  have hcoll' : Collinear ℝ ({a, b, c} : Set ℝ²) := by
    rw [collinear_iff_of_mem (by simp : φ a ∈ ({φ a, φ b, φ c} : Set ℝ²))] at hcoll
    obtain ⟨v, hv⟩ := hcoll
    rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))]
    refine ⟨φ.symm.linear v, fun x hx => ?_⟩
    have hφx : φ x ∈ ({φ a, φ b, φ c} : Set ℝ²) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    obtain ⟨r, hr⟩ := hv (φ x) hφx
    refine ⟨r, ?_⟩
    have h1 := congrArg φ.symm hr
    rw [φ.symm_apply_apply] at h1
    rw [h1]
    simp only [AffineEquiv.map_vadd, map_smul, φ.symm_apply_apply]
  exact hS ha hb hc hab' hbc' hac' hcoll'

lemma affineEquiv_pulls_back_convexNGon (φ : ℝ² ≃ᵃ[ℝ] ℝ²) {P : Finset ℝ²} {n : ℕ}
    (hgon : HasConvexNGon n (P.image φ)) : HasConvexNGon n P := by
  obtain ⟨S, hScard, hSsub, hSconv⟩ := hgon
  let T : Finset ℝ² := S.image φ.symm
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, hScard]
  have hTsub : (T : Set ℝ²) ⊆ (P : Set ℝ²) := by
    intro x hx
    simp only [T, Finset.coe_image, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyP : y ∈ ((P.image φ : Finset ℝ²) : Set ℝ²) := hSsub hy
    simp only [Finset.coe_image, Set.mem_image] at hyP
    obtain ⟨p, hp, rfl⟩ := hyP
    simpa using hp
  have hTconv : ConvexIndep (T : Set ℝ²) := by
    intro x hx hmem
    simp only [T, Finset.coe_image, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply hSconv y hy
    have hdiff : (T : Set ℝ²) \ {φ.symm y} = φ.symm.toAffineMap '' ((S : Set ℝ²) \ {y}) := by
      ext z
      simp only [T, Finset.coe_image, Set.mem_diff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hne⟩
        exact ⟨w, ⟨hw, fun h => hne (congrArg φ.symm h)⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, fun h => hne (φ.symm.injective h)⟩
    rw [hdiff, ← AffineMap.image_convexHull φ.symm.toAffineMap] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    have hwy : w = y := φ.symm.injective hweq
    rwa [hwy] at hw
  exact ⟨T, hTcard, hTsub, hTconv⟩

end OMA.P_Erdos107_erdos_107_R5_H1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R5.H1 := by
  intro P n hPnt
  classical
  let bad : Finset ℝ := (P ×ˢ P).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let t : ℝ := (∑ x ∈ bad, |x|) + 1
  have ht_not_mem : t ∉ bad := by
    intro hmem
    have hle : t ≤ ∑ x ∈ bad, |x| :=
      (le_abs_self t).trans (Finset.single_le_sum (fun x _ => abs_nonneg x) hmem)
    linarith
  let φ : ℝ² ≃ᵃ[ℝ] ℝ² := (OMA.P_Erdos107_erdos_107_R5_H1.shearLinear t).toAffineEquiv
  let Q : Finset ℝ² := P.image φ
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ φ.injective
  have hx_inj : Set.InjOn (fun q : ℝ² => q 0) (Q : Set ℝ²) := by
    rintro _ hq1 _ hq2 heq
    simp only [Q, Finset.coe_image, Set.mem_image] at hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := hq1
    obtain ⟨p2, hp2, rfl⟩ := hq2
    have hlin : p1 0 + t * p1 1 = p2 0 + t * p2 1 := by
      simpa [φ, OMA.P_Erdos107_erdos_107_R5_H1.shearLinear_apply_zero] using heq
    by_cases h1eq : p1 1 = p2 1
    · have h0eq : p1 0 = p2 0 := by rw [h1eq] at hlin; linarith
      have hp_eq : p1 = p2 := by
        ext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> assumption
      rw [hp_eq]
    · exfalso
      have hne : p1 1 - p2 1 ≠ 0 := sub_ne_zero.mpr h1eq
      have ht_eq : t = -(p1 0 - p2 0) / (p1 1 - p2 1) := by
        rw [eq_div_iff hne]
        linarith
      apply ht_not_mem
      rw [ht_eq]
      exact Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_product.mpr ⟨hp1, hp2⟩, rfl⟩
  let X : Finset ℝ := Q.image (fun q => q 0)
  have hXcard : X.card = P.card := by
    rw [Finset.card_image_of_injOn hx_inj, hQcard]
  let ordX : Fin P.card ↪o ℝ := X.orderEmbOfFin hXcard
  have hex : ∀ i : Fin P.card, ∃ q ∈ Q, q 0 = ordX i := by
    intro i
    exact Finset.mem_image.mp (X.orderEmbOfFin_mem hXcard i)
  let pts : Fin P.card → ℝ² := fun i => (hex i).choose
  have hpts_mem : ∀ i : Fin P.card, pts i ∈ Q := fun i => (hex i).choose_spec.1
  have hpts_zero : ∀ i : Fin P.card, pts i 0 = ordX i := fun i => (hex i).choose_spec.2
  have hmono : StrictMono (fun i => pts i 0) := by
    intro i j hij
    dsimp only
    rw [hpts_zero i, hpts_zero j]
    exact ordX.strictMono hij
  have himg : Finset.univ.image pts = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hpts_mem i
    · have hpts_inj : Function.Injective pts := fun i j hij =>
        hmono.injective (congrArg (fun p : ℝ² => p 0) hij)
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin, hQcard]
  refine ⟨pts, hmono, ?_, ?_⟩
  · rw [himg]
    have hQcoe : (Q : Set ℝ²) = φ '' (P : Set ℝ²) := by simp [Q]
    rw [hQcoe]
    exact OMA.P_Erdos107_erdos_107_R5_H1.affineEquiv_preserves_nonTrilinear φ hPnt
  · rw [himg]
    exact OMA.P_Erdos107_erdos_107_R5_H1.affineEquiv_pulls_back_convexNGon φ
