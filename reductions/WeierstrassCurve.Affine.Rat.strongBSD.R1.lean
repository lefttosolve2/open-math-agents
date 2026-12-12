import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.Rat.strongBSD.R1
-- Credit: @ilakkmanoharan
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA
-- ORCID 0009-0008-8073-5416
-- OpenAI Codex assisted with Lean drafting.

namespace OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1

/-- Weak BSD supplies a continuation and identifies the order at the central point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    WeierstrassCurve.Affine.NumberField.WeakBSD E

/-- Every positive integer annihilates only finitely many classes of Sha. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ), 0 < n →
    Finite {x : E.tateShafarevich // n • x = 0}

/-- For each curve there is a common positive annihilator of the classes of Sha. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ n : ℕ, 0 < n ∧ ∀ x : E.tateShafarevich, n • x = 0

/-- The leading coefficient of the continued L-series agrees with the BSD quotient. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicTrailingCoeffAt L 1 = WeierstrassCurve.Affine.NumberField.bsdQuotient E

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.strongBSD := by
  intro hWeak hLayers hExponent hLeading E hE
  obtain ⟨L, hL, hOrder⟩ := hWeak E
  obtain ⟨n, hn, hnKills⟩ := hExponent E
  letI : Finite {x : E.tateShafarevich // n • x = 0} := hLayers E n hn
  have hSha : Finite E.tateShafarevich :=
    Finite.of_injective
      (fun x ↦ (⟨x, hnKills x⟩ : {y : E.tateShafarevich // n • y = 0}))
      (fun _ _ h ↦ congrArg Subtype.val h)
  exact ⟨L, hL, hOrder, hSha, hLeading E L hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1
