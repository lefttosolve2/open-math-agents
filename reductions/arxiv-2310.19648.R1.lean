import OMAStatements.S_arxiv_2310_19648
import Mathlib

-- Credit: @chaselario
-- Source: Boninger and Greene, https://arxiv.org/abs/2310.19648,
-- Corollary 1.2 and Conjecture 1.3.
namespace OMA.R_arxiv_2310_19648_R1

open OMA.S_arxiv_2310_19648
open scoped ContDiff

/-- Elementary factorization is the open geometric step. Starting at the
special alternating end, seek a sequence of *knots* joined by tracks of
isotopies or one birth and one saddle. This asks for replacement annuli,
not that arbitrarily cutting the original annulus produces knots. -/
def H1 : Prop := ∀ J K : Knot, IsSpecialAlternating K → RibbonBelow J K →
    ∃ (n : ℕ) (Q : ℕ → Knot), Q 0 = K ∧ Q n = J ∧ ∀ i < n,
      ∃ A : Plane → Space × ℝ,
        ContDiff ℝ ∞ A ∧
        (∀ h, Function.Periodic (fun θ => A (θ, h)) turn) ∧
        (∀ u v : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → v.2 ∈ Set.Icc (0 : ℝ) 1 →
          A u = A v → SameAngle u.1 v.1 ∧ u.2 = v.2) ∧
        (∀ u : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → Function.Injective (fderiv ℝ A u)) ∧
        (∀ u : Plane, u.2 ∈ Set.Ioo (0 : ℝ) 1 → (A u).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ θ, (A (θ, 0)).2 = 0 ∧ (A (θ, 1)).2 = 1) ∧
        Set.range (fun θ => (A (θ, 0)).1) = Set.range (Q (i + 1)).param ∧
        Set.range (fun θ => (A (θ, 1)).1) = Set.range (Q i).param ∧
        (∀ θ, 0 < deriv (fun s => (A (θ, s)).2) 0 ∧
          0 < deriv (fun s => (A (θ, s)).2) 1) ∧
        IsRibbonHeight (fun u => (A u).2) ∧
        ((∀ u : Plane, (A u).2 = u.2) ∨ (∃ p q : Plane, p ≠ q ∧
          {u : Plane | u.1 ∈ Set.Ico 0 turn ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            fderiv ℝ (fun v : Plane => (A v).2) u = 0} = {p, q}))

/-- Parametrized isotopy extension for a level-preserving embedded cylinder.
This does not require alternation, a diagram, or any Morse theory. -/
def H2 : Prop := ∀ A : Plane → Space × ℝ, ContDiff ℝ ∞ A →
    (∀ h, Function.Periodic (fun θ => A (θ, h)) turn) →
    (∀ u v : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → v.2 ∈ Set.Icc (0 : ℝ) 1 →
      A u = A v → SameAngle u.1 v.1 ∧ u.2 = v.2) →
    (∀ u : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → Function.Injective (fderiv ℝ A u)) →
    (∀ u : Plane, (A u).2 = u.2) →
    ∃ F G : ℝ × Space → Space, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, F (t, G (t, x)) = x ∧ G (t, F (t, x)) = x) ∧
      (∀ x, F (0, x) = x) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, F (t, (A (θ, 0)).1) = (A (θ, t)).1

/-- The two-critical-point case of Boninger–Greene, Corollary 1.2.
The half-open period counts each geometric critical point exactly once. -/
def H3 : Prop := ∀ J K : Knot, IsSpecialAlternating K →
  (
  ∃ A : Plane → Space × ℝ,
    ContDiff ℝ ∞ A ∧
    (∀ h, Function.Periodic (fun θ => A (θ, h)) turn) ∧
    (∀ u v : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → v.2 ∈ Set.Icc (0 : ℝ) 1 →
      A u = A v → SameAngle u.1 v.1 ∧ u.2 = v.2) ∧
    (∀ u : Plane, u.2 ∈ Set.Icc (0 : ℝ) 1 → Function.Injective (fderiv ℝ A u)) ∧
    (∀ u : Plane, u.2 ∈ Set.Ioo (0 : ℝ) 1 → (A u).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ θ, (A (θ, 0)).2 = 0 ∧ (A (θ, 1)).2 = 1) ∧
    Set.range (fun θ => (A (θ, 0)).1) = Set.range J.param ∧
    Set.range (fun θ => (A (θ, 1)).1) = Set.range K.param ∧
    (∀ θ, 0 < deriv (fun s => (A (θ, s)).2) 0 ∧
      0 < deriv (fun s => (A (θ, s)).2) 1) ∧
    IsRibbonHeight (fun u => (A u).2) ∧
    (∃ p q : Plane, p ≠ q ∧
      {u : Plane | u.1 ∈ Set.Ico 0 turn ∧ u.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        fderiv ℝ (fun v : Plane => (A v).2) u = 0} = {p, q})) →
  AmbientlyIsotopic J K

/-- Simultaneous composition avoids gluing two smooth isotopies at a seam. -/
lemma compose {J K L : Knot} (h : AmbientlyIsotopic J K) (k : AmbientlyIsotopic K L) :
    AmbientlyIsotopic J L := by
  obtain ⟨F, G, hF, hG, hinv, hstart, hend⟩ := h
  obtain ⟨P, R, hP, hR, pinv, pstart, pend⟩ := k
  refine ⟨fun z => P (z.1, F z), fun z => G (z.1, R z),
    hP.comp (contDiff_fst.prodMk hF), hG.comp (contDiff_fst.prodMk hR), ?_, ?_, ?_⟩
  · intro t ht x
    dsimp only
    constructor
    · rw [(hinv t ht _).1, (pinv t ht _).1]
    · rw [(pinv t ht _).2, (hinv t ht _).2]
  · intro x
    dsimp only
    rw [hstart, pstart]
  · rw [← hend, Set.image_image] at pend
    exact pend

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2310_19648.main := by
  intro factor extend pair J K hK hJK
  obtain ⟨n, Q, h₀, hn, hsteps⟩ := factor J K hK hJK
  have reach (i : ℕ) (hi : i ≤ n) : AmbientlyIsotopic (Q i) K := by
    induction i with
    | zero =>
      rw [h₀]
      exact ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd,
        fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl, Set.image_id _⟩
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      obtain ⟨A, hs, hp, he, hd, hint, hb, hj, hk, ht, hm, hc⟩ := hsteps i hi
      apply compose _ prev
      rcases hc with hgraph | hpair
      · obtain ⟨F, G, hF, hG, hinv, hstart, htrack⟩ := extend A hs hp he hd hgraph
        refine ⟨F, G, hF, hG, hinv, hstart, ?_⟩
        rw [← hj, ← hk]
        ext x
        constructor
        · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
          exact ⟨θ, (htrack 1 ⟨zero_le_one, le_rfl⟩ θ).symm⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨_, ⟨θ, rfl⟩, htrack 1 ⟨zero_le_one, le_rfl⟩ θ⟩
      · -- Only the original upper knot was assumed special alternating.
        -- Transport its diagram through the already assembled isotopy.
        obtain ⟨D, hD, hdiag⟩ := hK
        exact pair _ _ ⟨D, compose prev hD, hdiag⟩
          ⟨A, hs, hp, he, hd, hint, hb, hj, hk, ht, hm, hpair⟩
  exact hn ▸ reach n le_rfl

end OMA.R_arxiv_2310_19648_R1
