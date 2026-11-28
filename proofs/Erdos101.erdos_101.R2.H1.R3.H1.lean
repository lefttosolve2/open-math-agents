import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3
import Mathlib

/-!
# Pre-verified proof of PR #41293 H1 (`Erdos101.erdos_101.R2.H1.R3.H1`)
Credit: @DPS0340
-/

namespace Scratch41293H1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma exists_barycentric {x y z : ℝ²}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ line[ℝ, x, y]) :
    ∃ a b : ℝˣ, (a : ℝ) + (b : ℝ) = 1 ∧ (a : ℝ) • x + (b : ℝ) • y = z := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module] at ht
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at ht
    exact hxz ht
  have h1t0 : 1 - t ≠ 0 := by
    intro h0
    have ht1 : t = 1 := by linarith
    rw [ht1, sub_self, zero_smul, one_smul, zero_add] at ht
    exact hyz ht
  refine ⟨Units.mk0 (1 - t) h1t0, Units.mk0 t ht0, ?_, ?_⟩
  · simp
  · simpa using ht

theorem h1 :
    ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ N₀ : ℕ,
      ∀ S : Finset ℝ², N₀ ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η₀*(S.card : ℝ)^2 ≤ T.card ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      ∃ a b d : S → S → ℝˣ,
        ∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
          (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
          d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2 := by
  intro δ hδ
  refine ⟨δ, hδ, 0, ?_⟩
  intro S _ _ hnc
  let hfin := four_lines_finite S
  let A := hfin.toFinset
  have hnc_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  let pickE : ∀ L (hL : L ∈ A), Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, four_points (hA_mem L hL), Fintype.card_fin])).symm
  have hpick_mem : ∀ L (hL : L ∈ A) (i : Fin 4),
      (pickE L hL i : ℝ²) ∈ S ∧ (pickE L hL i : ℝ²) ∈ L := fun L hL i =>
    Finset.mem_filter.mp (pickE L hL i).2
  have hpick_ne : ∀ L (hL : L ∈ A) {i j : Fin 4}, i ≠ j →
      (pickE L hL i : ℝ²) ≠ (pickE L hL j : ℝ²) := by
    intro L hL i j hij heq
    exact hij ((pickE L hL).injective (Subtype.ext heq))
  let mkTriple : ↥A → ↥S × ↥S × ↥S := fun x =>
    (⟨(pickE x.1 x.2 0 : ℝ²), (hpick_mem x.1 x.2 0).1⟩,
     ⟨(pickE x.1 x.2 1 : ℝ²), (hpick_mem x.1 x.2 1).1⟩,
     ⟨(pickE x.1 x.2 2 : ℝ²), (hpick_mem x.1 x.2 2).1⟩)
  have hmk_line01 : ∀ x : ↥A, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 0).2 (hpick_mem x.1 x.2 1).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_line02 : ∀ x : ↥A, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.2 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 0).2 (hpick_mem x.1 x.2 2).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_line12 : ∀ x : ↥A, line[ℝ, ((mkTriple x).2.1 : ℝ²), ((mkTriple x).2.2 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 1).2 (hpick_mem x.1 x.2 2).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_inj : Function.Injective mkTriple := by
    intro x y hxy
    apply Subtype.ext
    calc x.1 = line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := (hmk_line01 x).symm
      _ = line[ℝ, ((mkTriple y).1 : ℝ²), ((mkTriple y).2.1 : ℝ²)] := by rw [hxy]
      _ = y.1 := hmk_line01 y
  let T : Finset (↥S × ↥S × ↥S) := A.attach.image mkTriple
  have hTcard : T.card = A.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_attach]
  have hED : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y z x' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).2.1 : ℝ²), ((mkTriple L₁).2.2 : ℝ²)] := (hmk_line12 L₁).symm
          _ = line[ℝ, (y : ℝ²), (z : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).2.1 : ℝ²), ((mkTriple L₂).2.2 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line12 L₂
      have htrip : (x, y, z) = (x', y, z) := hL₁.symm.trans (by rw [hEqL, hL₂])
      exact congrArg Prod.fst htrip
    · intro x y z y' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).1 : ℝ²), ((mkTriple L₁).2.2 : ℝ²)] := (hmk_line02 L₁).symm
          _ = line[ℝ, (x : ℝ²), (z : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).1 : ℝ²), ((mkTriple L₂).2.2 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line02 L₂
      have htrip : (x, y, z) = (x, y', z) := hL₁.symm.trans (by rw [hEqL, hL₂])
      exact congrArg (fun p => p.2.1) htrip
    · intro x y z z' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).1 : ℝ²), ((mkTriple L₁).2.1 : ℝ²)] := (hmk_line01 L₁).symm
          _ = line[ℝ, (x : ℝ²), (y : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).1 : ℝ²), ((mkTriple L₂).2.1 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line01 L₂
      have htrip : (x, y, z) = (x, y, z') := hL₁.symm.trans (by rw [hEqL, hL₂])
      exact congrArg (fun p => p.2.2) htrip
  have hT_props : ∀ e ∈ T,
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hpick_ne x.1 x.2 (i := 0) (j := 1) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · intro h; exact hpick_ne x.1 x.2 (i := 0) (j := 2) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · intro h; exact hpick_ne x.1 x.2 (i := 1) (j := 2) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · rw [hmk_line01 x]; exact hA_mem x.1 x.2
    · rw [hmk_line01 x]; exact (hpick_mem x.1 x.2 2).2
  have hbary : ∀ e : ↥S × ↥S × ↥S, e ∈ T →
      ∃ α β : ℝˣ, (α : ℝ) + (β : ℝ) = 1 ∧ (α : ℝ) • (e.1 : ℝ²) + (β : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) := by
    intro e he
    obtain ⟨_, h02, h12, _, hmem⟩ := hT_props e he
    exact exists_barycentric (fun h => h02 (Subtype.ext h)) (fun h => h12 (Subtype.ext h)) hmem
  let αof (e : ↥S × ↥S × ↥S) : ℝˣ := if h : e ∈ T then (hbary e h).choose else 1
  let βof (e : ↥S × ↥S × ↥S) : ℝˣ := if h : e ∈ T then (hbary e h).choose_spec.choose else 1
  let a : ↥S → ↥S → ℝˣ := fun u w =>
    if h : ∃ y, (u, y, w) ∈ T then αof (u, h.choose, w) else 1
  let b : ↥S → ↥S → ℝˣ := fun v w =>
    if h : ∃ x, (x, v, w) ∈ T then βof (h.choose, v, w) else 1
  let d : ↥S → ↥S → ℝˣ := fun u v =>
    if h : ∃ z, (u, v, z) ∈ T then b v h.choose / a u h.choose else 1
  refine ⟨T, hED, ?_, ?_, ?_, a, b, d, ?_⟩
  · rw [hTcard, ← hnc_eq]
    exact hnc
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hx : x₁ = x₂ := by
      apply Subtype.ext
      dsimp only at heq
      rw [hmk_line01 x₁, hmk_line01 x₂] at heq
      exact heq
    rw [hx]
  · intro e he
    obtain ⟨h01, h02, h12, hL4, _⟩ := hT_props e he
    exact ⟨h01, h02, h12, hL4⟩
  · rintro ⟨x, y, z⟩ he
    have ha_ex : ∃ y', (x, y', z) ∈ T := ⟨y, he⟩
    have hb_ex : ∃ x', (x', y, z) ∈ T := ⟨x, he⟩
    have hd_ex : ∃ z', (x, y, z') ∈ T := ⟨z, he⟩
    have ha_eq : a x z = αof (x, y, z) := by
      simp only [a, dif_pos ha_ex]
      have hy : ha_ex.choose = y := hED.inj₁ ha_ex.choose_spec he
      rw [hy]
    have hb_eq : b y z = βof (x, y, z) := by
      simp only [b, dif_pos hb_ex]
      have hx : hb_ex.choose = x := hED.inj₀ hb_ex.choose_spec he
      rw [hx]
    have hd_eq : d x y = b y z / a x z := by
      simp only [d, dif_pos hd_ex]
      have hz : hd_ex.choose = z := hED.inj₂ hd_ex.choose_spec he
      rw [hz]
    have hspec := (hbary (x, y, z) he).choose_spec.choose_spec
    have hα_eq : αof (x, y, z) = (hbary (x, y, z) he).choose := dif_pos he
    have hβ_eq : βof (x, y, z) = (hbary (x, y, z) he).choose_spec.choose := dif_pos he
    refine ⟨?_, ?_, hd_eq⟩
    · rw [ha_eq, hb_eq, hα_eq, hβ_eq]
      exact hspec.1
    · rw [ha_eq, hb_eq, hα_eq, hβ_eq]
      exact hspec.2

end Scratch41293H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3.H1 := Scratch41293H1.h1
