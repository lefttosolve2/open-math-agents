import OMAStatements.S_mo_458318
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_458318.Helper

private lemma c2_eq_true (a b : Bool) : c2Mul a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma char_inv {G : Type} [Group G] {χ : G → Bool} (hχ : IsQuadChar χ) (x : G) :
    χ x⁻¹ = χ x := by
  have h : χ (x * x⁻¹) = true := by rw [mul_inv_cancel]; exact hχ.1
  rw [hχ.2, c2_eq_true] at h
  exact h.symm

private lemma character (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
    (D : QuadExtCharData Kstar Estar) (χ : Estar → Bool) (hχ : IsQuadChar χ) :
    ((∀ x, χ (D.iota x) = D.chiEK x) →
      (∃ y, χ y = false) ∧ (∀ y, χ (D.tau y) = χ y)) ∧
    ((∀ y, χ (D.tau y) = χ y) ↔
      (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x)) := by
  have norm_test (y : Estar) : χ (D.iota (D.norm y)) = true ↔ χ (D.tau y) = χ y := by
    rw [D.iota_norm, hχ.2, c2_eq_true, eq_comm]
  have of_eq (h : ∀ x, χ (D.iota x) = D.chiEK x) (y : Estar) : χ (D.tau y) = χ y :=
    (norm_test y).mp ((h _).trans ((D.chiEK_ker _).mpr ⟨y, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := D.chiEK_nontriv
  refine ⟨fun h => ⟨⟨D.iota x₀, (h x₀).trans hx₀⟩, of_eq h⟩, ?_⟩
  constructor
  · intro hinv
    have ker (x : Kstar) (hx : D.chiEK x = true) : χ (D.iota x) = true := by
      obtain ⟨y, rfl⟩ := (D.chiEK_ker x).mp hx
      exact (norm_test y).mpr (hinv y)
    have other (x : Kstar) (hx : D.chiEK x = false) : χ (D.iota x) = χ (D.iota x₀) := by
      have hp : D.chiEK (x * x₀) = true := by rw [D.chiEK_char.2, hx, hx₀]; rfl
      have hk := ker (x * x₀) hp
      rwa [D.iota_mul, hχ.2, c2_eq_true] at hk
    cases hb : χ (D.iota x₀) with
    | false =>
      right
      intro x
      cases hx : D.chiEK x
      · exact (other x hx).trans hb
      · exact ker x hx
    | true =>
      left
      intro x
      cases hx : D.chiEK x
      · exact (other x hx).trans hb
      · exact ker x hx
  · rintro (h | h)
    · exact fun y => (norm_test y).mp (h _)
    · exact of_eq h

private lemma hilbert (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
    (D : QuadExtCharData Kstar Estar) (d : Kstar) (H : HilbertSymbolData D d) (α : Estar) :
    ((∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Kstar, D.norm α = d * (c * c)) ∧
    ((∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Kstar, D.norm α = c * c) ∧
    ((∀ y, H.symE (D.tau y) α = H.symE y α) ↔
      (∃ c : Kstar, D.norm α = c * c) ∨ (∃ c : Kstar, D.norm α = d * (c * c))) := by
  have h₁ : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c, D.norm α = d * (c * c) := by
    have htest (x : Kstar) :
        H.symK x (D.norm α * d⁻¹) = true ↔ H.symE (D.iota x) α = D.chiEK x := by
      rw [H.proj_formula, H.chiEK_eq_symK]
      have hm := (H.symK_right x).2 (D.norm α) d⁻¹
      change H.symK x (D.norm α * d⁻¹) =
        c2Mul (H.symK x (D.norm α)) (H.symK x d⁻¹) at hm
      rw [hm, char_inv (H.symK_right x) d, c2_eq_true]
    have hall : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔
        ∀ x, H.symK x (D.norm α * d⁻¹) = true :=
      ⟨fun h x => (htest x).mpr (h x), fun h x => (htest x).mp (h x)⟩
    rw [hall, H.symK_nondeg]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, calc
        D.norm α = (D.norm α * d⁻¹) * d := by simp
        _ = d * (c * c) := by rw [hc, mul_comm]⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [hc, mul_comm d (c * c), mul_inv_cancel_right]⟩
  have h₂ : (∀ x, H.symE (D.iota x) α = true) ↔ ∃ c, D.norm α = c * c := by
    simpa only [H.proj_formula] using H.symK_nondeg (D.norm α)
  refine ⟨h₁, h₂, ?_⟩
  rw [(character Kstar Estar D _ (H.symE_left α)).2, h₁, h₂]

section Kummer

variable {K : Type} {d : K}

private lemma ext {x y : QuadExt K d} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x
  cases y
  congr

variable [Field K]

private lemma mul_conj (x : QuadExt K d) : x.mul x.conj = ⟨x.norm, 0⟩ := by
  apply ext <;> simp only [QuadExt.mul, QuadExt.conj, QuadExt.norm] <;> ring

private lemma norm_mul (x y : QuadExt K d) : (x.mul y).norm = x.norm * y.norm := by
  simp only [QuadExt.norm, QuadExt.mul]
  ring

private lemma sq_mul (x y : QuadExt K d) :
    (x.mul y).mul (x.mul y) = x.mul (x.mul (y.mul y)) := by
  apply ext <;> simp only [QuadExt.mul] <;> ring

private lemma norm_ne_zero (hd : ∀ c : K, c * c ≠ d)
    {x : QuadExt K d} (hx : x ≠ QuadExt.zero) : x.norm ≠ 0 := by
  intro hn
  have he : x.re * x.re = d * (x.im * x.im) := sub_eq_zero.mp hn
  by_cases hi : x.im = 0
  · have hr : x.re * x.re = 0 := by simpa [hi] using he
    exact hx (ext ((mul_eq_zero.mp hr).elim id id) hi)
  · apply hd (x.re / x.im)
    field_simp [hi]
    simpa only [pow_two, mul_comm (x.im * x.im) d] using he

private lemma recover_mul {x y z : QuadExt K d} (hn : x.norm ≠ 0) (h : x.mul y = x.mul z) :
    y = z := by
  have step (u : QuadExt K d) : x.conj.mul (x.mul u) = ⟨x.norm * u.re, x.norm * u.im⟩ := by
    apply ext <;> simp only [QuadExt.mul, QuadExt.conj, QuadExt.norm] <;> ring
  have hh := congrArg (fun u => x.conj.mul u) h
  change x.conj.mul (x.mul y) = x.conj.mul (x.mul z) at hh
  rw [step, step] at hh
  exact ext (mul_left_cancel₀ hn (congrArg QuadExt.re hh))
    (mul_left_cancel₀ hn (congrArg QuadExt.im hh))

private lemma criterion {α : QuadExt K d} (hn : α.norm ≠ 0) (s : K) :
    (∃ β : QuadExt K d, β ≠ QuadExt.zero ∧ α.conj = α.mul (β.mul β) ∧ β.norm = s) ↔
    (∃ γ : QuadExt K d, γ.mul γ = ⟨α.norm, 0⟩ ∧ γ.norm = α.norm * s) := by
  constructor
  · rintro ⟨β, _, hb, hnorm⟩
    exact ⟨α.mul β, by rw [sq_mul, ← hb, mul_conj], by rw [norm_mul, hnorm]⟩
  · rintro ⟨γ, hg, hgn⟩
    let u := α.conj.mul γ
    let β : QuadExt K d := ⟨u.re / α.norm, u.im / α.norm⟩
    have hmul : α.mul β = γ := by
      apply ext <;> simp only [β, u, QuadExt.mul, QuadExt.conj]
      all_goals (field_simp [hn]; simp only [QuadExt.norm]; ring)
    have hs : β.norm = s := by
      apply mul_left_cancel₀ hn
      rw [← norm_mul, hmul, hgn]
    have he : α.conj = α.mul (β.mul β) := by
      apply recover_mul hn
      rw [mul_conj, ← sq_mul, hmul, hg]
    refine ⟨β, ?_, he, hs⟩
    intro hz
    have hz' := congrArg QuadExt.re (show (α.mul β).mul (α.mul β) = ⟨α.norm, 0⟩ by
      rw [hmul, hg])
    rw [hz] at hz'
    exact hn (by simpa [QuadExt.zero, QuadExt.mul] using hz'.symm)

private lemma kummer (K : Type) [Field K] (d : K) (h₂ : (2 : K) ≠ 0)
    (hd : ∀ c : K, c * c ≠ d) (α : QuadExt K d) (ha : α ≠ QuadExt.zero) :
    ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        α.conj = α.mul (β.mul β) ∧ β.mul β.conj = QuadExt.negOne) ↔
      (∃ c : K, c ≠ 0 ∧ α.norm = d * (c * c))) ∧
    ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        α.conj = α.mul (β.mul β) ∧ β.mul β.conj = QuadExt.one) ↔
      (∃ c : K, c ≠ 0 ∧ α.norm = c * c)) := by
  have hn := norm_ne_zero hd ha
  have neg (β : QuadExt K d) : β.mul β.conj = QuadExt.negOne ↔ β.norm = -1 := by
    rw [mul_conj]
    exact ⟨congrArg QuadExt.re, fun h => ext h rfl⟩
  have pos (β : QuadExt K d) : β.mul β.conj = QuadExt.one ↔ β.norm = 1 := by
    rw [mul_conj]
    exact ⟨congrArg QuadExt.re, fun h => ext h rfl⟩
  simp only [neg, pos, criterion hn]
  constructor
  · constructor
    · rintro ⟨γ, hg, hs⟩
      have hr : γ.re * γ.re + d * (γ.im * γ.im) = α.norm := congrArg QuadExt.re hg
      change γ.re * γ.re - d * (γ.im * γ.im) = α.norm * (-1) at hs
      have hh : (2 : K) * (γ.re * γ.re) = 0 := by linear_combination hr + hs
      have hh' := (mul_eq_zero.mp hh).resolve_left h₂
      rw [hh', zero_add] at hr
      exact ⟨γ.im, fun hz => hn (by simp [← hr, hz]), hr.symm⟩
    · rintro ⟨c, _, hc⟩
      refine ⟨⟨0, c⟩, ext ?_ ?_, ?_⟩
      · change 0 * 0 + d * (c * c) = α.norm
        rw [hc]
        ring
      · simp [QuadExt.mul]
      · change 0 * 0 - d * (c * c) = α.norm * (-1)
        rw [hc]
        ring
  · constructor
    · rintro ⟨γ, hg, hs⟩
      have hr : γ.re * γ.re + d * (γ.im * γ.im) = α.norm := congrArg QuadExt.re hg
      change γ.re * γ.re - d * (γ.im * γ.im) = α.norm * 1 at hs
      have hh : (2 : K) * (d * (γ.im * γ.im)) = 0 := by linear_combination hr - hs
      have hh' := (mul_eq_zero.mp hh).resolve_left h₂
      rw [hh', add_zero] at hr
      exact ⟨γ.re, fun hz => hn (by simp [← hr, hz]), hr.symm⟩
    · rintro ⟨c, _, hc⟩
      refine ⟨⟨c, 0⟩, ext ?_ ?_, ?_⟩
      · change c * c + d * (0 * 0) = α.norm
        rw [hc]
        ring
      · simp [QuadExt.mul]
      · change c * c - d * (0 * 0) = α.norm * 1
        rw [hc]
        ring

end Kummer

private lemma explicit (K : Type) [Field K] :
    let α : QuadExt K 2 := ⟨2, 1⟩
    let β : QuadExt K 2 := ⟨-1, 1⟩
    let α' : QuadExt K 2 := ⟨3, 2⟩
    let β' : QuadExt K 2 := ⟨3, -2⟩
    α.norm = 2 * (1 * 1) ∧
    α.conj = α.mul (β.mul β) ∧
    β.mul β.conj = QuadExt.negOne ∧
    α'.norm = 1 * 1 ∧
    α'.conj = α'.mul (β'.mul β') ∧
    β'.mul β'.conj = QuadExt.one := by
  dsimp only
  refine ⟨?_, ext ?_ ?_, ext ?_ ?_, ?_, ext ?_ ?_, ext ?_ ?_⟩ <;>
    norm_num [QuadExt.norm, QuadExt.mul, QuadExt.conj, QuadExt.one, QuadExt.negOne]

end OMA.S_mo_458318.Helper

open OMA.S_mo_458318.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_458318.main :=
  ⟨character, hilbert, kummer, fun K _ _ _ => explicit K⟩
