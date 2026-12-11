import OMAStatements.S_mo_315780

namespace OMA.R_mo_315780_R1

open OMA.S_mo_315780

private def virtual (G : Type) [Group G] : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure {f | ∃ W : FDRep ℂ G, CategoryTheory.Simple W ∧ f = W.character}

private def HasDivisor {G : Type} [Group G] [Fintype G] (f : G → ℂ) : Prop :=
  ∃ β ∈ virtual G, ∀ g : G, f g * β g = regChar G g

open Classical in
private noncomputable def induce {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    (f : H → ℂ) (g : G) : ℂ :=
  (∑ x : G, if hx : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, hx⟩ else 0) /
    (Nat.card H : ℂ)

private def conjugate {G : Type} [Group G] {H : Subgroup G} (hH : H.Normal)
    (x : G) (h : H) : H :=
  ⟨x⁻¹ * h.val * x, by simpa using hH.conj_mem h.val h.property x⁻¹⟩

private def InertiaIsSubgroup {G : Type} [Group G] {H : Subgroup G}
    (hH : H.Normal) (f : H → ℂ) : Prop :=
  ∀ x : G, (∀ h : H, f (conjugate hH x h) = f h) → x ∈ H

/-- The degree-one case and the two prime-index alternatives of Clifford theory. -/
def H1 : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G] [Fintype G], p.Prime → IsPGroup p G →
    ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      V.character 1 = 1 ∨
      ∃ (H : Subgroup G) (hH : H.Normal), H.index = p ∧
        ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
          ((∀ h : H, V.character h.val = W.character h) ∨
            (V.character = induce H W.character ∧ InertiaIsSubgroup hH W.character))

/-- The regular character is a virtual character over the complex numbers. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], regChar G ∈ virtual G

/-- Induction takes a virtual character of a subgroup to a virtual character. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (f : H → ℂ),
    f ∈ virtual H → induce H f ∈ virtual G

/-- For a full orbit at prime index, a divisor of a constituent suffices for
    divisibility by the restricted induced character, which is the orbit sum. -/
def H4 : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G] [Fintype G], p.Prime → IsPGroup p G →
    ∀ (H : Subgroup G) (hH : H.Normal), H.index = p →
      ∀ [Fintype H] (W : FDRep ℂ H), CategoryTheory.Simple W →
        InertiaIsSubgroup hH W.character → HasDivisor W.character →
          HasDivisor (fun h : H => induce H W.character h.val)

theorem inducedRegular {G : Type} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (g : G) : induce H (regChar H) g = regChar G g := by
  classical
  have hcard : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hg : g = 1
  · subst g
    simp [induce, regChar, nsmul_eq_mul, hcard]
  · have hconj (x : G) : x⁻¹ * g * x ≠ 1 := by
      intro hx
      have hh := congrArg (fun y : G => x * y * x⁻¹) hx
      exact hg (by simpa [mul_assoc] using hh)
    rw [induce]
    have hzero (x : G) : (if hx : x⁻¹ * g * x ∈ H then
        regChar H ⟨x⁻¹ * g * x, hx⟩ else 0) = 0 := by
      split
      · have hn : (⟨x⁻¹ * g * x, ‹x⁻¹ * g * x ∈ H›⟩ : H) ≠ 1 :=
          fun h => hconj x (congrArg Subtype.val h)
        simp [regChar, hn]
      · rfl
    rw [Finset.sum_eq_zero (fun x _ => hzero x), zero_div]
    simp [regChar, hg]

private theorem liftDivisor {G : Type} [Group G] [Fintype G] (hInd : H3)
    (H : Subgroup G) [Fintype H] (V : FDRep ℂ G)
    (h : HasDivisor (fun x : H => V.character x.val)) : HasDivisor V.character := by
  classical
  obtain ⟨β, hβ, hprod⟩ := h
  refine ⟨induce H β, hInd G H β hβ, fun g => ?_⟩
  rw [← inducedRegular H g, induce, induce, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split
  · rename_i hx
    have hc : V.character (x⁻¹ * g * x) = V.character g := by
      simpa using V.char_conj g x⁻¹
    rw [← hc]
    exact hprod ⟨x⁻¹ * g * x, hx⟩
  · simp

private theorem bySize (hClifford : H1) (hRegular : H2) (hInd : H3) (hOrbit : H4)
    (p : ℕ) (hp : p.Prime) : ∀ m : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      Nat.card G = m → IsPGroup p G →
      ∀ V : FDRep ℂ G, CategoryTheory.Simple V → HasDivisor V.character := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ hcard hP V hV
    classical
    rcases hClifford p G hp hP V hV with hdegree | ⟨H, hH, hindex, W, hW, hcases⟩
    · refine ⟨regChar G, hRegular G, fun g => ?_⟩
      by_cases hg : g = 1
      · subst g
        rw [hdegree, one_mul]
      · simp [regChar, hg]
    · let hfinite : Fintype H := Fintype.ofFinite H
      have hsmall : Nat.card H < m := by
        rw [← hcard, ← H.card_mul_index]
        exact lt_mul_of_one_lt_right Nat.card_pos (hindex.symm ▸ hp.one_lt)
      have hw : HasDivisor W.character := ih (Nat.card H) hsmall H rfl (hP.to_subgroup H) W hW
      apply liftDivisor hInd H V
      rcases hcases with hres | ⟨hind, hinertia⟩
      · have heq : (fun h : H => V.character h.val) = W.character := funext hres
        rwa [heq]
      · rw [hind]
        exact hOrbit p G hp hP H hH hindex W hW hinertia hw

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315780.main := by
  intro h1 h2 h3 h4 p G _ _ hp hG V hV
  exact bySize h1 h2 h3 h4 p hp (Nat.card G) G rfl hG V hV

end OMA.R_mo_315780_R1
