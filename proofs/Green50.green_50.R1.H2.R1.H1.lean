import OMAReductions.R_Green50_green_50_R1_H2_R1

-- Step Green50.green_50.R1.H2.R1.H1: hypothesis H1 of reduction Green50.green_50.R1.H2.R1
-- Credit: @aren209
-- H1 := ∀ C : ℕ, 0 < C →     (∀ n : ℕ, ∀ A : Finset (𝔽₂ n), 0 ∈ A →       Submodule.span (ZMod 2) (A : Set (𝔽₂ n)) = ⊤ →       ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),         v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧         2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)) →     ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), A.Nonempty →       ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),         v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧         2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

/-!
# Translation and span normalization for Green's Problem 50

Reduces arbitrary nonempty finite subsets of `𝔽₂ n` to centered spanning subsets by translating
to the origin and transporting along a linear equivalence from the spanned subspace to `𝔽₂ k`.
-/

open scoped Pointwise

namespace OMA.R_Green50_green_50_R1_H2_R1_H1_Proof

private lemma image_add_hom {k n : ℕ} (ι : 𝔽₂ k →ₗ[ZMod 2] 𝔽₂ n) (S T : Finset (𝔽₂ k)) :
    (S + T).image ι = S.image ι + T.image ι := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨ι a, ⟨a, ha, rfl⟩, ι b, ⟨b, hb, rfl⟩, (map_add ι a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add ι a b⟩

private lemma image_nsmul_finset {k n : ℕ} (ι : 𝔽₂ k →ₗ[ZMod 2] 𝔽₂ n)
    (m : ℕ) (S : Finset (𝔽₂ k)) :
    (m • S).image ι = m • (S.image ι) := by
  classical
  induction m with
  | zero =>
    ext x
    simp only [zero_nsmul, Finset.mem_image, Finset.mem_zero]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact map_zero ι
    · rintro rfl
      exact ⟨0, rfl, map_zero ι⟩
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, image_add_hom, ih]

private lemma vadd_add_finset {n : ℕ} (x y : 𝔽₂ n) (S T : Finset (𝔽₂ n)) :
    (x +ᵥ S) + (y +ᵥ T) = (x + y) +ᵥ (S + T) := by
  classical
  ext z
  simp only [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨x + a, ⟨a, ha, rfl⟩, y + b, ⟨b, hb, rfl⟩, ?_⟩
    abel

private lemma nsmul_vadd_finset {n : ℕ} (m : ℕ) (a : 𝔽₂ n) (S : Finset (𝔽₂ n)) :
    m • (a +ᵥ S) = (m • a) +ᵥ (m • S) := by
  classical
  induction m with
  | zero =>
    ext x
    simp
  | succ m ih =>
    rw [succ_nsmul, ih, succ_nsmul (M := 𝔽₂ n), succ_nsmul, vadd_add_finset, add_comm (m • a) a]

end OMA.R_Green50_green_50_R1_H2_R1_H1_Proof

theorem OMA.solution : OMA.R_Green50_green_50_R1_H2_R1.H1 := by
  classical
  intro C hC hyp n A hA
  obtain ⟨a₀, ha₀⟩ := hA
  let A' : Finset (𝔽₂ n) := (-a₀) +ᵥ A
  have h0A' : (0 : 𝔽₂ n) ∈ A' := Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, by simp⟩
  have hcardA' : A'.card = A.card := Finset.card_vadd_finset (-a₀) A
  let U : Submodule (ZMod 2) (𝔽₂ n) := Submodule.span (ZMod 2) (A' : Set (𝔽₂ n))
  let k : ℕ := Module.finrank (ZMod 2) U
  have hk : k ≤ n := by
    have hle : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (𝔽₂ n) :=
      Submodule.finrank_le U
    simpa [k, Module.finrank_fin_fun] using hle
  let e : U ≃ₗ[ZMod 2] 𝔽₂ k := (Module.finBasis (ZMod 2) U).equivFun
  let ι : 𝔽₂ k →ₗ[ZMod 2] 𝔽₂ n := U.subtype.comp e.symm.toLinearMap
  have hι : Function.Injective ι := U.injective_subtype.comp e.symm.injective
  let B : Finset (𝔽₂ k) := A'.attach.image fun x => e ⟨x.1, Submodule.subset_span x.2⟩
  have hB_img : B.image ι = A' := by
    ext a
    simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      change (e.symm (e ⟨a', Submodule.subset_span ha'⟩) : 𝔽₂ n) ∈ A'
      simpa using ha'
    · intro ha
      refine ⟨e ⟨a, Submodule.subset_span ha⟩, ⟨a, ha, rfl⟩, ?_⟩
      change (e.symm (e ⟨a, Submodule.subset_span ha⟩) : 𝔽₂ n) = a
      simp
  have h0B : (0 : 𝔽₂ k) ∈ B := by
    simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨0, h0A', ?_⟩
    exact map_zero e
  have hcardB : B.card = A.card := by
    rw [← hcardA', ← hB_img, Finset.card_image_of_injective B hι]
  have hSpanB : Submodule.span (ZMod 2) (B : Set (𝔽₂ k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxU : ι x ∈ U := (e.symm x).2
    have hxSpan : ι x ∈ Submodule.span (ZMod 2) (ι '' (B : Set (𝔽₂ k))) := by
      rw [← Finset.coe_image, hB_img]
      exact hxU
    rw [Submodule.span_image] at hxSpan
    obtain ⟨y, hy, hyx⟩ := hxSpan
    exact hι hyx ▸ hy
  obtain ⟨W₀, v₀, hv₀, hbound₀⟩ := hyp k B h0B hSpanB
  let W : Submodule (ZMod 2) (𝔽₂ n) := W₀.map ι
  let v : 𝔽₂ n := ι v₀ + (10 : ℕ) • a₀
  refine ⟨W, v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    have hmem : v₀ + w₀ ∈ (10 • B : Finset (𝔽₂ k)) := hv₀ ⟨w₀, hw₀, rfl⟩
    have himg : ι (v₀ + w₀) ∈ (10 • A' : Finset (𝔽₂ n)) := by
      rw [← hB_img, ← OMA.R_Green50_green_50_R1_H2_R1_H1_Proof.image_nsmul_finset ι 10 B]
      exact Finset.mem_image_of_mem ι hmem
    rw [OMA.R_Green50_green_50_R1_H2_R1_H1_Proof.nsmul_vadd_finset] at himg
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_vadd_finset.mp himg
    change (10 : ℕ) • (-a₀) + y = ι (v₀ + w₀) at hy_eq
    have hsub : v +ᵥ ι w₀ = y := by
      rw [map_add] at hy_eq
      dsimp only [v]
      rw [vadd_eq_add]
      have hneg : (10 : ℕ) • (-a₀) + (10 : ℕ) • a₀ = 0 := by
        rw [← nsmul_add, neg_add_cancel, nsmul_zero]
      calc
        ι v₀ + (10 : ℕ) • a₀ + ι w₀ = ι v₀ + ι w₀ + (10 : ℕ) • a₀ := by abel
        _ = (10 : ℕ) • (-a₀) + y + (10 : ℕ) • a₀ := by rw [hy_eq]
        _ = y + ((10 : ℕ) • (-a₀) + (10 : ℕ) • a₀) := by abel
        _ = y := by rw [hneg, add_zero]
    simpa only [hsub] using Finset.mem_coe.mpr hy
  · have hrank : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W₀ :=
      (W₀.equivMapOfInjective ι hι).finrank_eq.symm
    rw [hrank, ← hcardB]
    have h1 : 2 ^ n * B.card ^ C = 2 ^ (n - k) * (2 ^ k * B.card ^ C) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    have h2 : 2 ^ (n - k) * (2 ^ k * B.card ^ C) ≤
        2 ^ (n - k) * 2 ^ (Module.finrank (ZMod 2) W₀ + C * k) :=
      Nat.mul_le_mul_left _ hbound₀
    have h3 : 2 ^ (n - k) * 2 ^ (Module.finrank (ZMod 2) W₀ + C * k) =
        2 ^ (n - k + (Module.finrank (ZMod 2) W₀ + C * k)) := (pow_add 2 _ _).symm
    have h4 : n - k + (Module.finrank (ZMod 2) W₀ + C * k) ≤
        Module.finrank (ZMod 2) W₀ + C * n := by
      have hmul : n - k ≤ C * (n - k) := Nat.le_mul_of_pos_left (n - k) hC
      have hdist : C * (n - k) + C * k = C * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hk]
      omega
    exact h1 ▸ h2.trans (h3 ▸ Nat.pow_le_pow_right (by decide) h4)
