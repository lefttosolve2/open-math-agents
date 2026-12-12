import OMAStatements.S_mo_331926
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open OMA.S_mo_331926 MeasureTheory Set
open scoped ENNReal
namespace OscillationRadius
variable {n : ℕ}

lemma mass (hn : 0 < n) : volume (univ : Set (Point n)) = ∞ := by
  have h := volume_pi_pi (fun _ : Fin n => (univ : Set ℝ))
  simpa only [Set.pi_univ, Real.volume_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.top_pow hn.ne'] using h

lemma addConstant (f : Point n → ℝ) (c : ℝ) :
    radius (fun x => f x + c) = radius f := by
  funext x ε
  simp only [radius, add_sub_add_right_eq_sub]

lemma outside (hn : 0 < n) (f : Point n → ℝ) (hf : Integrable f)
    (c : ℝ) (hc : c ≠ 0) : ¬ Integrable (fun x => f x + c) := by
  intro h
  have hh : Integrable (fun _ : Point n => c) := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using h.sub hf
  have hfin := (integrable_const_iff_isFiniteMeasure hc).mp hh
  exact (measure_lt_top (volume : Measure (Point n)) univ).ne (mass hn)

lemma witness (hn : 0 < n) (f : Point n → ℝ) (hm : Measurable f) (hf : BV f) :
    ∃ g : Point n → ℝ, Measurable g ∧ ¬ BV g ∧ radius g = radius f :=
  ⟨fun x => f x + 1, hm.add measurable_const,
    fun h => outside hn f hf.1 1 one_ne_zero h.1, addConstant f 1⟩

/-
Further application, independent of the global argument. The next lemmas
formalize the collision whenever f is BV and essentially unbounded above
on every ball and g is a nonnegative integrable function outside BV.

Here is a supplementary pen-and-paper construction of such inputs for
n ≥ 2. Enumerate a countable base of balls, repeating each ball infinitely
often. In the j-th ball put a closed axis-parallel cube Qⱼ of positive side
sⱼ ≤ 2^(-j), with j starting at 1. Set f = ∑ j 1_{Qⱼ}, with coefficient j
on the j-th cube, redefining any infinite values as zero. Tonelli gives
∫ f ≤ ∑ j 2^(-jn) < ∞ and shows that the redefinition is on a null set.
Every ball contains cubes of arbitrarily high index, so f has DensePeaks.
For any coordinate derivative of a test function φ with |φ| ≤ 1, Fubini
and the fundamental theorem of calculus bound |∫_{Qⱼ} ∂ᵢφ| by 2 sⱼ^(n-1).
Termwise integration is justified by f times the finite sup norm of ∂ᵢφ.
The resulting bound 2 ∑ j 2^(-j(n-1)) is finite, proving f belongs to BV.

Take g(x) = x₁^(-1/2) on the open unit cube and zero elsewhere. It is
integrable. For smooth nonzero functions ψ and χ with values in [0,1]
compactly supported in (1,2) and (0,1)^(n-1), respectively, test g against
the first derivative of φᵣ(x) = ψ(x₁/r) χ(x₂,…,xₙ) for 0 < r < 1/2.
Its pairing is r^(-1/2) (∫ χ) (∫ u^(-1/2) ψ'(u) du). Integration by parts
gives (1/2) ∫ u^(-3/2) ψ(u) du > 0 for the last factor. Thus the pairings
are unbounded even with supports in a fixed compact set. This supplies
an obstruction also for the local or homogeneous variation convention:
f and f+g have identical zero moduli, and only f has finite variation.
-/
def DensePeaks (f : Point n → ℝ) : Prop :=
  ∀ x : Point n, ∀ d : ℝ, 0 < d → ∀ L : ℝ,
    ¬ ∀ᵐ y ∂(volume : Measure (Point n)), (∑ i, (y i - x i)^2) < d^2 → f y ≤ L

lemma zeroRadius {f g : Point n → ℝ} (hf : DensePeaks f)
    (hg : ∀ x, f x ≤ g x) : radius g = 0 := by
  funext x ε
  change sSup _ = (0 : ℝ≥0∞)
  apply le_antisymm _ zero_le
  apply sSup_le
  rintro r ⟨d, hd, rfl, h⟩
  rcases hd.eq_or_lt with he | he
  · simp [← he]
  exfalso
  apply hf x d he (ε.val + g x)
  filter_upwards [h] with y hy
  intro hball
  exact (hg y).trans (sub_le_iff_le_add.mp ((le_abs_self _).trans (hy hball)))

lemma bvSub {f g : Point n → ℝ} (hf : BV f) (hg : BV g) :
    BV (fun x => f x - g x) := by
  obtain ⟨hi, A, hA, hf⟩ := hf
  obtain ⟨hj, B, hB, hg⟩ := hg
  refine ⟨hi.sub hj, A+B, add_nonneg hA hB, ?_⟩
  intro i φ hφ hc hb
  let D := fun x => fderiv ℝ φ x (Pi.single i 1)
  have ht : Continuous D :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hs : HasCompactSupport D := hc.fderiv_apply ℝ _
  have h₁ : Integrable (fun x => f x * D x) :=
    hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport ht hs
  have h₂ : Integrable (fun x => g x * D x) :=
    hj.locallyIntegrable.integrable_smul_right_of_hasCompactSupport ht hs
  simp only [sub_mul]
  rw [integral_sub h₁ h₂, sub_eq_add_neg]
  exact (abs_add_le _ _).trans
    (add_le_add (hf i φ hφ hc hb) (by rw [abs_neg]; exact hg i φ hφ hc hb))

lemma integrableCollision (f g : Point n → ℝ)
    (hf : Measurable f) (hf' : BV f) (h : DensePeaks f)
    (hg : Measurable g) (hg' : Integrable g) (hp : ∀ x, 0 ≤ g x) (hn : ¬ BV g) :
    Measurable (fun x => f x + g x) ∧ Integrable (fun x => f x + g x) ∧
    ¬ BV (fun x => f x + g x) ∧ radius (fun x => f x + g x) = radius f := by
  refine ⟨hf.add hg, hf'.1.add hg', ?_, ?_⟩
  · intro hm
    apply hn
    simpa only [add_sub_cancel_left] using bvSub hm hf'
  · exact (zeroRadius h (fun x => le_add_of_nonneg_right (hp x))).trans
      (zeroRadius h (fun _ => le_rfl)).symm

end OscillationRadius

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn
  refine ⟨OscillationRadius.witness hn, ?_⟩
  rintro ⟨V, hV⟩
  have h0 : BV (fun _ : Point n => 0) := by
    refine ⟨integrable_zero _ _ _, 0, le_rfl, ?_⟩
    intros
    simp
  obtain ⟨g, hg, hbad, heq⟩ := OscillationRadius.witness hn _ measurable_const h0
  apply hbad
  apply (hV g hg).mpr
  rw [heq]
  exact (hV _ measurable_const).mp h0




