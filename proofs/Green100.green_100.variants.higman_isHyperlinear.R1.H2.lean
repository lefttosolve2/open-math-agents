import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R1

namespace Green100HigmanH2

open Green100

private abbrev rels : Set (FreeGroup (ZMod 4)) :=
  Set.range fun i : ZMod 4 ↦
    (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹

private lemma hsDist_self {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ) : hsDist u u = 0 := by
  simp [hsDist]

private lemma hsDist_comm {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u v = hsDist v u := by
  unfold hsDist
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_sub_rev]

private lemma normalClosure_bound
    (hmet : ∀ {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist (w * u) (w * v) = hsDist u v ∧
      hsDist (u * w) (v * w) = hsDist u v ∧
      hsDist u w ≤ hsDist u v + hsDist v w)
    (z : FreeGroup (ZMod 4)) (hz : z ∈ Subgroup.normalClosure rels) :
    ∃ k : ℕ, ∀ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ), 0 ≤ δ →
      (∀ i : ZMod 4, hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) →
      hsDist (FreeGroup.lift U z) 1 ≤ (k : ℝ) * δ := by
  rw [Subgroup.normalClosure] at hz
  refine Subgroup.closure_induction
    (p := fun z _ => ∃ k : ℕ, ∀ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ),
      0 ≤ δ → (∀ i : ZMod 4, hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) →
      hsDist (FreeGroup.lift U z) 1 ≤ (k : ℝ) * δ)
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases Group.mem_conjugatesOfSet_iff.mp hx with ⟨r, ⟨i, rfl⟩, hconj⟩
    rcases isConj_iff.mp hconj with ⟨g, rfl⟩
    refine ⟨1, fun n U δ _ hU => ?_⟩
    rw [Nat.cast_one, one_mul]
    let φ := FreeGroup.lift U
    let w := (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹
    have h1 : hsDist (φ (g * w * g⁻¹)) 1 = hsDist (φ w) 1 := by
      rw [map_mul, map_mul, map_inv]
      have hL := (hmet (φ w * (φ g)⁻¹) ((φ g)⁻¹) (φ g)).1
      rw [mul_inv_cancel] at hL
      rw [mul_assoc, hL]
      have hR := (hmet (φ w) 1 ((φ g)⁻¹)).2.1
      rw [one_mul] at hR
      exact hR
    rw [h1]
    have h2 : hsDist (φ w) 1 = hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) := by
      have hR := (hmet (φ w) 1 (U i ^ 2)).2.1
      rw [← hR, one_mul]
      congr 1
      simp [φ, w, mul_assoc]
    rw [h2]
    exact (hU i).le
  · refine ⟨0, fun n U δ _ _ => ?_⟩
    simp [hsDist_self]
  · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, fun n U δ hδ hU => ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    have htri := (hmet (FreeGroup.lift U x * FreeGroup.lift U y) (FreeGroup.lift U x) 1).2.2
    have hleft : hsDist (FreeGroup.lift U x * FreeGroup.lift U y) (FreeGroup.lift U x) =
        hsDist (FreeGroup.lift U y) 1 := by
      have hL := (hmet (FreeGroup.lift U y) 1 (FreeGroup.lift U x)).1
      simpa only [mul_one] using hL
    rw [hleft] at htri
    linarith [hkx n U δ hδ hU, hky n U δ hδ hU]
  · rintro x _ ⟨kx, hkx⟩
    refine ⟨kx, fun n U δ hδ hU => ?_⟩
    rw [map_inv]
    have hL := (hmet ((FreeGroup.lift U x)⁻¹) 1 (FreeGroup.lift U x)).1
    rw [mul_inv_cancel, mul_one, hsDist_comm] at hL
    rw [← hL]
    exact hkx n U δ hδ hU

end Green100HigmanH2

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1.H2 := by
  classical
  intro hmet hwords F ε hε
  have hsurj : Function.Surjective (PresentedGroup.mk Green100HigmanH2.rels) :=
    QuotientGroup.mk'_surjective _
  let rep : Green100.HigmanGroup → FreeGroup (ZMod 4) := fun g =>
    if g = 1 then 1 else Classical.choose (hsurj g)
  have hrep : ∀ g : Green100.HigmanGroup, PresentedGroup.mk Green100HigmanH2.rels (rep g) = g := by
    intro g
    dsimp only [rep]
    split_ifs with hg
    · subst hg
      exact map_one _
    · exact Classical.choose_spec (hsurj g)
  have hrep1 : rep 1 = 1 := by simp [rep]
  have hrel_bound : ∀ p : Green100.HigmanGroup × Green100.HigmanGroup,
      ∃ k : ℕ, ∀ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ), 0 ≤ δ →
        (∀ i : ZMod 4, Green100.hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) →
        Green100.hsDist (FreeGroup.lift U (rep p.1) * FreeGroup.lift U (rep p.2))
          (FreeGroup.lift U (rep (p.1 * p.2))) ≤ (k : ℝ) * δ := by
    intro p
    let z : FreeGroup (ZMod 4) := rep p.1 * rep p.2 * (rep (p.1 * p.2))⁻¹
    have hz : z ∈ Subgroup.normalClosure Green100HigmanH2.rels := by
      have hker : z ∈ MonoidHom.ker (PresentedGroup.mk Green100HigmanH2.rels) := by
        rw [MonoidHom.mem_ker]
        dsimp only [z]
        rw [map_mul, map_mul, map_inv, hrep p.1, hrep p.2, hrep (p.1 * p.2), mul_inv_cancel]
      change z ∈ (QuotientGroup.mk' (Subgroup.normalClosure Green100HigmanH2.rels)).ker at hker
      rwa [QuotientGroup.ker_mk'] at hker
    obtain ⟨k, hk⟩ := Green100HigmanH2.normalClosure_bound hmet z hz
    refine ⟨k, fun n U δ hδ hU => ?_⟩
    have hR := (hmet (FreeGroup.lift U z) 1 (FreeGroup.lift U (rep (p.1 * p.2)))).2.1
    have hmul : FreeGroup.lift U z * FreeGroup.lift U (rep (p.1 * p.2)) =
        FreeGroup.lift U (rep p.1) * FreeGroup.lift U (rep p.2) := by
      dsimp only [z]
      simp [mul_assoc]
    rw [hmul, one_mul] at hR
    rw [hR]
    exact hk n U δ hδ hU
  choose K hK using hrel_bound
  let M : ℕ := (F ×ˢ F).sup K + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let δ : ℝ := ε / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let S : Finset (FreeGroup (ZMod 4)) :=
    ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).image (fun p => (rep p.1)⁻¹ * rep p.2)
  have hS_ne : ∀ w ∈ S, (PresentedGroup.mk _ w : Green100.HigmanGroup) ≠ 1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [map_mul, map_inv, hrep p.1, hrep p.2]
    intro h1
    exact hpne (inv_mul_eq_one.mp h1)
  obtain ⟨n, U, hUrel, hUsep⟩ := hwords S δ hδ_pos hS_ne
  let θ : Green100.HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ := fun g => FreeGroup.lift U (rep g)
  refine ⟨n, θ, ?_, ?_, ?_⟩
  · intro g hg h hh _
    have hle := hK (g, h) n U δ hδ_pos.le hUrel
    have hKM : K (g, h) < M := by
      have hsup : K (g, h) ≤ (F ×ˢ F).sup K :=
        Finset.le_sup (f := K) (Finset.mem_product.mpr ⟨hg, hh⟩)
      omega
    have hKMR : (K (g, h) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM.le
    calc
      Green100.hsDist (θ g * θ h) (θ (g * h)) ≤ (K (g, h) : ℝ) * δ := hle
      _ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hKMR hδ_pos.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
      _ < ε := by linarith
  · intro _
    change Green100.hsDist (FreeGroup.lift U (rep 1)) 1 < ε
    rw [hrep1, map_one, Green100HigmanH2.hsDist_self]
    exact hε
  · intro x hx y hy hxy
    have hw : (rep x)⁻¹ * rep y ∈ S :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
    have hsep := hUsep _ hw
    have hL := (hmet (FreeGroup.lift U ((rep x)⁻¹ * rep y)) 1 (θ x)).1
    have hmul : θ x * FreeGroup.lift U ((rep x)⁻¹ * rep y) = θ y := by
      dsimp only [θ]
      simp [← mul_assoc]
    rw [hmul, mul_one, Green100HigmanH2.hsDist_comm] at hL
    rw [hL]
    exact hsep
