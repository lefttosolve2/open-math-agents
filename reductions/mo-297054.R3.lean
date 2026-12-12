import OMAStatements.S_mo_297054
import Mathlib

-- The Krzyż conjecture. Reduction to normalized finite atomic maximizers.
-- Credit: @ianchan16384-ship-it

namespace OMA.R_mo_297054_R3

open Set Filter MeasureTheory
open scoped Real ComplexConjugate Topology BigOperators

-- Existence of a normalized positive atomic maximizer.
def H1 : Prop :=
  let disk := Metric.ball (0 : ℂ) 1
  let admissible (f : ℂ → ℂ) := DifferentiableOn ℂ f disk ∧ ∀ z ∈ disk, f z ≠ 0 ∧ ‖f z‖ < 1
  let coeff (n : ℕ) (f : ℂ → ℂ) := iteratedDeriv n f 0 / (n.factorial : ℂ)
  let site (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
  let normalized (n : ℕ) (f : ℂ → ℂ) :=
    (admissible f ∧ ∀ g, admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖) ∧
      f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = (‖coeff n f‖ : ℂ)
  ∀ n : ℕ, 0 < n →
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (p : (ι → ℝ) × (ι → ℝ)),
  let exponent (z : ℂ) := ∑ i, (p.2 i : ℂ) * ((site (p.1 i) + z) / (site (p.1 i) - z))
  let f := fun z => Complex.exp (-exponent z)
  normalized n f ∧ (∀ i, 0 < p.2 i) ∧ Function.Injective (fun i => site (p.1 i))

-- Sharp coefficient bound for every normalized atomic maximizer.
def H2 : Prop :=
  let disk := Metric.ball (0 : ℂ) 1
  let admissible (f : ℂ → ℂ) := DifferentiableOn ℂ f disk ∧ ∀ z ∈ disk, f z ≠ 0 ∧ ‖f z‖ < 1
  let coeff (n : ℕ) (f : ℂ → ℂ) := iteratedDeriv n f 0 / (n.factorial : ℂ)
  let site (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
  let normalized (n : ℕ) (f : ℂ → ℂ) :=
    (admissible f ∧ ∀ g, admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖) ∧
      f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = (‖coeff n f‖ : ℂ)
  ∀ (n : ℕ), 0 < n → ∀ (ι : Type) [Fintype ι] [Nonempty ι]
    (p : (ι → ℝ) × (ι → ℝ)),
  let exponent (z : ℂ) := ∑ i, (p.2 i : ℂ) * ((site (p.1 i) + z) / (site (p.1 i) - z))
  let f := fun z => Complex.exp (-exponent z)
  normalized n f → (∀ i, 0 < p.2 i) → Function.Injective (fun i => site (p.1 i)) →
  ‖coeff n f‖ ≤ 2 / Real.exp 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_297054.main := by
  intro hExists hAtomic f hd h n hn
  by_cases he : ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = 1
  · obtain ⟨z,hz,heq⟩ := he
    have hmax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) z := isMaxOn_iff.mpr fun w hw => by
      simpa only [Function.comp_def, heq] using (h w hw).2
    have hc : Set.EqOn f (fun _ => f z) (Metric.ball 0 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        Metric.isPreconnected_ball Metric.isOpen_ball hd hz hmax
    have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    rw [(hc.iteratedDeriv_of_isOpen Metric.isOpen_ball n) hzero,
      iteratedDeriv_const, if_neg (Nat.ne_of_gt hn), zero_div, norm_zero]
    exact div_nonneg (by norm_num) (Real.exp_pos _).le
  · obtain ⟨ι, fin, ne, p, hMax, hp, hSite⟩ := hExists n hn
    apply le_trans _ (hAtomic n hn ι p hMax hp hSite)
    exact hMax.1.2 f ⟨hd, fun z hz => ⟨(h z hz).1,
      lt_of_le_of_ne (h z hz).2 (fun hz' => he ⟨z,hz,hz'⟩)⟩⟩

end OMA.R_mo_297054_R3
