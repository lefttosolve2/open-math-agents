import OMAStatements.S_arxiv_1803_00416
import Mathlib

namespace Ax180300416

open OMA.S_arxiv_1803_00416

theorem gen_comm {U : Type} (K : SimpleGraph U) (a b : U) (h : K.Adj a b) :
    generator K a * generator K b = generator K b * generator K a := by
  have hmem : FreeGroup.of a * FreeGroup.of b * (FreeGroup.of b * FreeGroup.of a)⁻¹ ∈ relations K :=
    show ∃ u v, K.Adj u v ∧ FreeGroup.of a * FreeGroup.of b * (FreeGroup.of b * FreeGroup.of a)⁻¹
      = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹ from ⟨a, b, h, rfl⟩
  have h1 := PresentedGroup.one_of_mem hmem
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h1
  exact h1

theorem rel_ok {U : Type} {K : SimpleGraph U} {Γ : Type} [Group Γ] (g : U → Γ)
    (hg : ∀ a b, K.Adj a b → g a * g b = g b * g a) :
    ∀ r ∈ relations K, FreeGroup.lift g r = 1 := by
  rintro r ⟨u, v, huv, rfl⟩
  have e : FreeGroup.lift g (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹)
      = g u * g v * (g v * g u)⁻¹ := by simp
  rw [e, mul_inv_eq_one]
  exact hg u v huv

theorem main' {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (f : G ↪g H) :
    Nonempty (extensionGraph G ↪g extensionGraph H) := by
  classical
  let φ : ArtinGroup G →* ArtinGroup H :=
    PresentedGroup.toGroup (f := fun v => generator H (f v))
      (rel_ok _ (fun a b hab => gen_comm H (f a) (f b) (f.map_rel_iff.mpr hab)))
  have hφ : ∀ v, φ (generator G v) = generator H (f v) := fun v => PresentedGroup.toGroup.of _
  let g₀ : W → ArtinGroup G := fun w => if h : ∃ v, f v = w then generator G h.choose else 1
  have hg₀ : ∀ v, g₀ (f v) = generator G v := by
    intro v
    have hex : ∃ v', f v' = f v := ⟨v, rfl⟩
    show (if h : ∃ v', f v' = f v then generator G h.choose else 1) = generator G v
    rw [dif_pos hex]
    congr 1
    exact f.injective hex.choose_spec
  let ρ : ArtinGroup H →* ArtinGroup G :=
    PresentedGroup.toGroup (f := g₀) (rel_ok _ (by
      intro a b hab
      by_cases ha : ∃ v, f v = a
      · by_cases hb : ∃ v, f v = b
        · obtain ⟨va, rfl⟩ := ha
          obtain ⟨vb, rfl⟩ := hb
          rw [hg₀, hg₀]
          exact gen_comm G va vb (f.map_rel_iff.mp hab)
        · have h1 : g₀ b = 1 := dif_neg hb
          rw [h1, mul_one, one_mul]
      · have h1 : g₀ a = 1 := dif_neg ha
        rw [h1, mul_one, one_mul]))
  have hρ : ∀ w, ρ (generator H w) = g₀ w := fun w => PresentedGroup.toGroup.of _
  have hinv : ρ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    show ρ (φ (generator G v)) = generator G v
    rw [hφ, hρ, hg₀]
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have h1 := congrArg ρ hxy
    have hx : ρ (φ x) = x := DFunLike.congr_fun hinv x
    have hy : ρ (φ y) = y := DFunLike.congr_fun hinv y
    rw [hx, hy] at h1
    exact h1
  have hmem : ∀ a : ExtensionVertex G, ∃ w g, φ a.1 = g⁻¹ * generator H w * g := by
    rintro ⟨a, v, g, rfl⟩
    exact ⟨f v, φ g, by rw [map_mul, map_mul, map_inv, hφ]⟩
  refine ⟨⟨⟨fun a => ⟨φ a.1, hmem a⟩, ?_⟩, ?_⟩⟩
  · intro a b hab
    have h1 : φ a.1 = φ b.1 := congrArg Subtype.val hab
    exact Subtype.ext (hφinj h1)
  · intro a b
    show (extensionGraph H).Adj ⟨φ a.1, hmem a⟩ ⟨φ b.1, hmem b⟩ ↔ (extensionGraph G).Adj a b
    constructor
    · rintro ⟨hne, hc⟩
      refine ⟨fun hab => hne (by rw [hab]), ?_⟩
      have h2 : φ (a.1 * b.1) = φ (b.1 * a.1) := by
        rw [map_mul, map_mul]
        exact hc
      exact hφinj h2
    · rintro ⟨hne, hc⟩
      refine ⟨fun hab => hne ?_, ?_⟩
      · have h1 : φ a.1 = φ b.1 := congrArg Subtype.val hab
        exact Subtype.ext (hφinj h1)
      · show φ a.1 * φ b.1 = φ b.1 * φ a.1
        rw [← map_mul, ← map_mul, hc.eq]

end Ax180300416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := fun V W G H f => Ax180300416.main' G H f
