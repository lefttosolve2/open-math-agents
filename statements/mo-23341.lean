import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Character

/-!
# MathOverflow 23341 — An inequality for certain characters

Source: https://mathoverflow.net/questions/23341
Asked: 2010-05-03

Let `cd(G)` be the set of degrees of irreducible complex characters of a finite group `G`,
enumerated strictly increasingly as `1 = f_1 < f_2 < ... < f_t`. Let `X` be the class of finite
groups such that `{1} ∈ X` and whenever `G` is a finite group such that for each `n ∈ cd(G)`,
`G` has a subgroup `H` of index `n` with `H ∈ X`, then `G ∈ X` (defined as the greatest such
class of finite groups, avoiding the trivial self-loop at `n = 1` and agreeing with the
well-founded induction over `1 < n ∈ cd(G)` on all finite groups).

For a complex character `χ` of `G`, let `s(χ)` be the 1-indexed position `k` such that the
smallest degree among irreducible constituents of `χ` is `f_k`, and let `v(χ)` be the 1-indexed
position `k` such that the largest degree among irreducible constituents of `χ` is `f_k`
(the intended definition from the question and its follow-up; the literal typo `ψ(1) = k` in
the post is at least as large since `f_k ≥ k`).

Question: If `G ∈ X` and `χ ∈ Irr(G)` has degree `n = f_k` (`k ≥ 2`, i.e., `1 < n`), must `G`
have a subgroup `H` of index `n` with `H ∈ X` and `s(χ_H) + min {v(ψ^G) | ψ ∈ Irr(H)} ≤ k`?
-/

namespace OMA.S_mo_23341

universe u

/-- The set `cd(G)` of degrees of irreducible finite-dimensional complex representations
of a group `G`. -/
def charDegSet (G : Type u) [Group G] : Set ℕ :=
  {d : ℕ | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ Module.finrank ℂ V.V = d}

/-- The 1-indexed position `k` of `d = f_k` in the strictly increasing enumeration
`1 = f_1 < f_2 < ... < f_t` of `cd(G)`. -/
noncomputable def charDegPos (G : Type u) [Group G] (d : ℕ) : ℕ :=
  ({n : ℕ | n ∈ charDegSet G ∧ n ≤ d}).ncard

/-- The class `X` of finite groups possessing, for every irreducible character degree
`n ∈ cd(G)`, a subgroup `H` of index `n` that also belongs to `X`. -/
def InClassX (G : Type u) [Group G] : Prop :=
  Finite G ∧
    ∃ P : ∀ (K : Type u) [Group K], Prop,
      (∀ (K : Type u) [Group K], Finite K → P K →
        ∀ n ∈ charDegSet K, ∃ H : Subgroup K, H.index = n ∧ P H) ∧
      P G

/-- The standard character inner product `⟨χ₁, χ₂⟩_G = |G|⁻¹ ∑_{g ∈ G} χ₁(g) χ₂(g⁻¹)`. -/
noncomputable def charInner (G : Type u) [Group G] [Fintype G] (χ₁ χ₂ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ₁ g * χ₂ g⁻¹

/-- Restriction of a finite-dimensional complex representation of `G` to a subgroup `H`. -/
noncomputable def resRep {G : Type u} [Group G] (H : Subgroup G) (V : FDRep ℂ G) :
    FDRep ℂ H :=
  FDRep.of (V.ρ.comp H.subtype)

open Classical in
/-- The induced character `ψ^G` from a subgroup `H` of a finite group `G`, given by
`ψ^G(g) = |H|⁻¹ ∑_{x ∈ G, x g x⁻¹ ∈ H} ψ(x g x⁻¹)`. -/
noncomputable def indChar {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0

/-- `U` is an irreducible constituent of a complex class function `χ` on `G`. -/
def IsConstituent (G : Type u) [Group G] [Fintype G] (χ : G → ℂ) (U : FDRep ℂ G) : Prop :=
  CategoryTheory.Simple U ∧ charInner G χ U.character ≠ 0

/-- `s(χ)`: the 1-indexed position in `cd(G)` of the smallest degree among irreducible
constituents of `χ`. -/
noncomputable def sChar (G : Type u) [Group G] [Fintype G] (χ : G → ℂ) : ℕ :=
  sInf {k : ℕ | ∃ U : FDRep ℂ G, IsConstituent G χ U ∧
    k = charDegPos G (Module.finrank ℂ U.V)}

/-- `v(χ)`: the 1-indexed position in `cd(G)` of the largest degree among irreducible
constituents of `χ`. -/
noncomputable def vChar (G : Type u) [Group G] [Fintype G] (χ : G → ℂ) : ℕ :=
  sSup {k : ℕ | ∃ U : FDRep ℂ G, IsConstituent G χ U ∧
    k = charDegPos G (Module.finrank ℂ U.V)}

/-- Conjectured inequality of MathOverflow 23341 for nonlinear irreducible complex characters
(`1 < deg χ`, i.e., `k ≥ 2`) of finite groups `G ∈ X`. -/
theorem main :
    ∀ (G : Type u) [Group G] [Fintype G],
      InClassX G →
      ∀ (V : FDRep ℂ G), CategoryTheory.Simple V →
        1 < Module.finrank ℂ V.V →
        ∃ H : Subgroup G,
          H.index = Module.finrank ℂ V.V ∧
          InClassX H ∧
          @sChar H _ (Fintype.ofFinite H) (resRep H V).character +
            sInf {m : ℕ | ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
              m = vChar G (indChar H W.character)} ≤
            charDegPos G (Module.finrank ℂ V.V) := by
  sorry

end OMA.S_mo_23341
