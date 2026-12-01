import OMAStatements.S_mo_362972
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Uniform Sobolev extensions from finite sets need not exist

This disproves the assertion in the statement formalized in PR #120577.
On the line, label a uniform grid of m⁴ points with values ±1/m. Every
labeling has uniformly bounded Hölder norm of exponent 1/4. Choose signs
inductively so the reciprocal-weight Fourier energy of the sum of their
evaluation kernels grows at most linearly in the number of points. Testing
an extension against this sum gives m³, whose square grows faster than
the allowed energy times a fixed squared Sobolev norm.

Source: https://mathoverflow.net/questions/362972
-/
noncomputable section
namespace GridExample

abbrev E := EuclideanSpace ℝ (Fin 1)
def pt (t : ℝ) : E := EuclideanSpace.single 0 t
def node (m : ℕ) (i : Fin (m^4)) := pt ((i.val : ℝ) / (m:ℝ)^4)
def grid (m : ℕ) : Finset E := Finset.univ.image (node m)
def domain : Set E := Metric.ball 0 2

lemma domain_open : IsOpen domain := Metric.isOpen_ball
lemma domain_connected : IsConnected domain := Metric.isConnected_ball (by norm_num)
lemma domain_bounded : Bornology.IsBounded domain := Metric.isBounded_ball
lemma node_mem_grid (m : ℕ) (i : Fin (m^4)) : node m i ∈ grid m :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma grid_subset (m : ℕ) (hm : 1 ≤ m) : (grid m : Set E) ⊆ domain := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hi : (i.val : ℝ) < (m:ℝ)^4 := by exact_mod_cast i.isLt
  have hi' : (i.val : ℝ) / (m:ℝ)^4 < 1 := (div_lt_one (by positivity)).mpr hi
  simpa [domain, Metric.mem_ball, node, pt, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (i.val : ℝ) / (m:ℝ)^4 by positivity)] using hi'.trans (by norm_num : (1:ℝ) < 2)

lemma node_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (node m) := by
  intro i j h
  have hm' : (m:ℝ)^4 ≠ 0 := by exact_mod_cast (pow_ne_zero 4 (by omega : m ≠ 0))
  have he := congrArg (fun x : E => x 0) h
  simp [node, pt, div_left_inj' hm'] at he
  exact Fin.ext he

lemma node_gap (m : ℕ) (hm : 1 ≤ m) (i j : Fin (m^4)) (hij : i ≠ j) :
    (1:ℝ)/m ≤ ‖node m i - node m j‖ ^ (1/4 : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hg : 1 ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij | hij
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij.le))]
      have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le))]
      have h' : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hij
      linarith
  have gd : ((1:ℝ)/m)^4 ≤ ‖node m i - node m j‖ := by
    rw [node, node, pt, pt, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs,
      ← sub_div, abs_div, abs_of_pos (pow_pos hm' _), div_pow, one_pow]
    exact div_le_div_of_nonneg_right hg (by positivity)
  have hp := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((1:ℝ)/m)^4) gd (by norm_num : (0:ℝ) ≤ 1/4)
  convert hp using 1
  simpa [one_div] using (Real.pow_rpow_inv_natCast (x := (1:ℝ)/m) (n := 4) (by positivity) (by decide)).symm

lemma data_exists (m : ℕ) (hm : 1 ≤ m) (σ : Fin (m^4) → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ f : E → ℝ, (∀ i, f (node m i) = σ i / (m:ℝ)) ∧
      OMA.S_mo_362972.HolderNormLe (1/4) (grid m) f 3 := by
  let f := Function.extend (node m) (fun i => σ i / (m:ℝ)) (fun _ => 0)
  have hf (i : Fin (m^4)) : f (node m i) = σ i / (m:ℝ) :=
    (node_injective m hm).extend_apply _ _ _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have habs (i : Fin (m^4)) : |σ i| = 1 := by rcases hσ i with h | h <;> norm_num [h]
  refine ⟨f, hf, 1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hf, abs_div, habs, abs_of_pos hmpos]
    exact (div_le_one hmpos).mpr hm'
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hgap := node_gap m hm i j (by rintro rfl; exact hxy rfl)
    have hpos := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) (1/4:ℝ)
    apply (div_le_iff₀ hpos).mpr
    rw [hf, hf, ← sub_div, abs_div, abs_of_pos hmpos]
    have hdiff : |σ i - σ j| ≤ 2 := by
      calc |σ i - σ j| ≤ |σ i| + |σ j| := abs_sub _ _
           _ = 2 := by rw [habs, habs]; norm_num
    calc |σ i - σ j| / m ≤ 2 / m := div_le_div_of_nonneg_right hdiff hmpos.le
         _ ≤ _ := by linarith [show (2:ℝ)/m = 2*(1/m) by ring]
end GridExample
end


namespace SobolevWitness
open MeasureTheory

lemma weighted_dual {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g k : X → ℂ} {K w : X → ℝ} {C B : ℝ}
    (hw : ∀ t, 0 < w t) (hg : AEStronglyMeasurable g μ)
    (hk : AEStronglyMeasurable k μ) (hK : ∀ t, ‖k t‖ ≤ K t)
    (hgI : Integrable (fun t => w t * ‖g t‖ ^ 2) μ)
    (hgB : (∫ t, w t * ‖g t‖ ^ 2 ∂μ) ≤ C^2)
    (hkI : Integrable (fun t => K t ^ 2 / w t) μ)
    (hkB : (∫ t, K t ^ 2 / w t ∂μ) ≤ B) :
    Integrable (fun t => k t * g t) μ ∧ ‖∫ t, k t * g t ∂μ‖ ^ 2 ≤ C^2 * B := by
  have hpt (r : ℝ) (hr : 0 ≤ r) (t : X) :
      2*r*‖k t*g t‖ ≤ r^2*(K t^2 / w t) + w t * ‖g t‖^2 := by
    rw [norm_mul]
    calc
      _ ≤ 2*r*(K t*‖g t‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _)) (by positivity)
      _ ≤ _ := by
        have hp := hw t
        field_simp
        nlinarith only [sq_nonneg (r*K t-w t*‖g t‖)]
  have hI : Integrable (fun t => k t * g t) μ := by
    apply (hkI.add hgI).mono' (hk.mul hg)
    apply Filter.Eventually.of_forall
    intro t
    have H := hpt 1 zero_le_one t
    change ‖k t*g t‖ ≤ K t ^ 2 / w t + w t * ‖g t‖^2
    nlinarith only [H, norm_nonneg (k t*g t)]
  refine ⟨hI, ?_⟩
  let A := ∫ t, ‖k t*g t‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := le_trans (integral_nonneg fun t => div_nonneg (sq_nonneg _) (hw t).le) hkB
  have hineq (r : ℝ) (hr : 0 ≤ r) : 2*r*A ≤ r^2*B + C^2 := by
    have HH := integral_mono (hI.norm.const_mul (2*r)) ((hkI.const_mul (r^2)).add hgI) (hpt r hr)
    simp only [Pi.add_apply, integral_const_mul, integral_add (hkI.const_mul (r^2)) hgI] at HH
    exact HH.trans (add_le_add (mul_le_mul_of_nonneg_left hkB (sq_nonneg r)) hgB)
  have hs : A^2 ≤ C^2*B := by
    by_cases h0 : A = 0
    · rw [h0, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hapos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    have hbpos : 0 < B := by
      by_contra! hn
      have heq := le_antisymm hn hB
      have H := hineq ((C^2+1)/A) (by positivity)
      rw [heq, mul_zero, zero_add] at H
      have he := div_mul_cancel₀ (C^2+1) h0
      nlinarith only [H, he, sq_nonneg C]
    have H := hineq (A/B) (div_nonneg hA hbpos.le)
    have he := div_mul_cancel₀ A (ne_of_gt hbpos)
    have hs : (A/B)^2 * B = (A/B)*A := by
      calc
        _ = A/B*((A/B)*B) := by ring
        _ = _ := by rw [he]
    rw [hs] at H
    have hu : (A/B)*A ≤ C^2 := by linarith
    calc
      _ = ((A/B)*A)*B := by calc
        _ = A*((A/B)*B) := by rw [he, sq]
        _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hbpos.le
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hs

end SobolevWitness

namespace SobolevExample
open MeasureTheory Finset

variable {E : Type*} [MeasurableSpace E]

def signSum (φ : ℕ → E → ℂ) (σ : ℕ → ℝ) (n : ℕ) (x : E) : ℂ :=
  ∑ i ∈ range n, (σ i : ℂ) * φ i x

lemma signSum_ae {μ : Measure E} {φ : ℕ → E → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (φ i) μ) (σ : ℕ → ℝ) (n : ℕ) :
    AEStronglyMeasurable (signSum φ σ n) μ :=
  Finset.aestronglyMeasurable_fun_sum _ (fun i _ => aestronglyMeasurable_const.mul (hm i))

lemma signSum_integrable {μ : Measure E} {w : E → ℝ} (hw : Integrable w μ)
    {φ : ℕ → E → ℂ} (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hunit : ∀ i x, ‖φ i x‖ = 1) {σ : ℕ → ℝ} (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (n : ℕ) : Integrable (fun x => ‖signSum φ σ n x‖ ^ 2 * w x) μ := by
  apply hw.bdd_mul (c := (n : ℝ)^2) ((signSum_ae hm σ n).norm.pow 2)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    ‖signSum φ σ n x‖ ≤ ∑ i ∈ range n, ‖(σ i : ℂ) * φ i x‖ := norm_sum_le ..
    _ = ∑ _i ∈ range n, (1 : ℝ) := by
      apply sum_congr rfl
      intro i _
      rcases hs i with h | h <;> simp [h, hunit]
    _ = n := by simp

private def atSign (σ : ℕ → ℝ) (n : ℕ) (v : ℝ) (i : ℕ) := if i = n then v else σ i

private lemma atSign_sign {σ : ℕ → ℝ} (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (n : ℕ) {v : ℝ} (hv : v = 1 ∨ v = -1) (i : ℕ) :
    atSign σ n v i = 1 ∨ atSign σ n v i = -1 := by
  by_cases hi : i = n <;> simp [atSign, hi, hv, hs]

omit [MeasurableSpace E] in
private lemma signSum_succ (φ : ℕ → E → ℂ) (σ : ℕ → ℝ) (n : ℕ) (v : ℝ) (x : E) :
    signSum φ (atSign σ n v) (n+1) x = signSum φ σ n x + (v : ℂ) * φ n x := by
  simp only [signSum, sum_range_succ, atSign]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [if_neg (mem_range.mp hi).ne]

/-- A choice of signs has weighted squared norm at most the sum of the individual energies. -/
lemma chooseSigns (μ : Measure E) (w : E → ℝ) (hw : Integrable w μ)
    (_hpos : ∀ x, 0 ≤ w x) (φ : ℕ → E → ℂ)
    (hm : ∀ i, AEStronglyMeasurable (φ i) μ) (hunit : ∀ i x, ‖φ i x‖ = 1) (n : ℕ) :
    ∃ σ : ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∫ x, ‖signSum φ σ n x‖ ^ 2 * w x ∂μ) ≤ (n : ℝ) * ∫ x, w x ∂μ := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [signSum]⟩
  | succ n ih =>
    obtain ⟨σ,hs,hE⟩ := ih
    let P := atSign σ n 1
    let M := atSign σ n (-1)
    have hP : ∀ i, P i = 1 ∨ P i = -1 := atSign_sign hs n (Or.inl rfl)
    have hM : ∀ i, M i = 1 ∨ M i = -1 := atSign_sign hs n (Or.inr rfl)
    let e (τ : ℕ → ℝ) (j : ℕ) (x : E) := ‖signSum φ τ j x‖ ^ 2 * w x
    have he (x : E) : e P (n+1) x + e M (n+1) x = 2 * (e σ n x + w x) := by
      simp only [e,P,M,signSum_succ, Complex.ofReal_one,Complex.ofReal_neg, one_mul, neg_mul,
        ← sub_eq_add_neg, ← add_mul, parallelogram_law_with_norm ℂ, hunit]
      ring
    have hEE : (∫ x, e P (n+1) x ∂μ) + (∫ x, e M (n+1) x ∂μ) =
        2 * ((∫ x, e σ n x ∂μ) + ∫ x, w x ∂μ) := by
      rw [← integral_add (signSum_integrable hw hm hunit hP _) (signSum_integrable hw hm hunit hM _)]
      change (∫ x, e P (n+1) x + e M (n+1) x ∂μ) = _
      simp_rw [he]
      rw [integral_const_mul, integral_add (show Integrable (e σ n) μ from
        signSum_integrable hw hm hunit hs n) hw]
    change (∫ x, e σ n x ∂μ) ≤ _ at hE
    change ∃ τ : ℕ → ℝ, (∀ i, τ i = 1 ∨ τ i = -1) ∧ _ ≤ _
    by_cases hp : (∫ x, e P (n+1) x ∂μ) ≤ ((n.succ : ℕ) : ℝ) * ∫ x, w x ∂μ
    · exact ⟨P, hP, hp⟩
    · refine ⟨M, hM, ?_⟩
      change (∫ x, e M (n+1) x ∂μ) ≤ _
      push_cast at hp ⊢
      linarith

end SobolevExample

open MeasureTheory
namespace SobolevCase

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def weight (ξ : E1) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (3 / 4 : ℝ)

lemma weight_pos (ξ : E1) : 0 < weight ξ := by
  unfold weight
  positivity

lemma recip_integrable : Integrable (fun ξ : E1 => (weight ξ)⁻¹) := by
  have hd : (Module.finrank ℝ E1 : ℝ) < 3 / 2 := by simp [E1]; norm_num
  have hh := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E1)) hd
  convert hh using 1
  funext ξ
  unfold weight
  rw [← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  congr 1 <;> norm_num

noncomputable def phase (x ξ : E1) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ))

lemma phase_continuous (x : E1) : Continuous (phase x) := by
  unfold phase
  fun_prop

lemma phase_unit (x ξ : E1) : ‖phase x ξ‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

noncomputable def signedKernel (σ : ℕ → ℝ) (xs : ℕ → E1) (n : ℕ) (ξ : E1) : ℂ :=
  ∑ i ∈ Finset.range n, (σ i : ℂ) * phase (xs i) ξ

lemma kernel_continuous (σ : ℕ → ℝ) (xs : ℕ → E1) (n : ℕ) :
    Continuous (signedKernel σ xs n) := by
  unfold signedKernel
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (phase_continuous (xs i))

lemma evaluation_sum {g : E1 → ℂ} {u : E1 → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hgI : Integrable (fun ξ => weight ξ * ‖g ξ‖ ^ 2))
    (hgB : (∫ ξ, weight ξ * ‖g ξ‖ ^ 2) ≤ C ^ 2)
    (hu : ∀ x, (u x : ℂ) = ∫ ξ, phase x ξ * g ξ)
    (σ : ℕ → ℝ) (xs : ℕ → E1) (n : ℕ) :
    (∫ ξ, signedKernel σ xs n ξ * g ξ) =
      ∑ i ∈ Finset.range n, (σ i : ℂ) * (u (xs i) : ℂ) := by
  have hI (x : E1) : Integrable (fun ξ => phase x ξ * g ξ) := by
    have h := SobolevWitness.weighted_dual (K := fun _ => 1) weight_pos hg
      (phase_continuous x).aestronglyMeasurable (fun ξ => (phase_unit x ξ).le)
      hgI hgB (by simpa using recip_integrable) (le_refl _)
    exact h.1
  have hI' (i : ℕ) : Integrable (fun ξ => (σ i : ℂ) * (phase (xs i) ξ * g ξ)) :=
    (hI (xs i)).const_mul _
  calc
    _ = ∫ ξ, ∑ i ∈ Finset.range n, (σ i : ℂ) * (phase (xs i) ξ * g ξ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ξ => by simp [signedKernel, Finset.sum_mul, mul_assoc])
    _ = ∑ i ∈ Finset.range n, ∫ ξ, (σ i : ℂ) * (phase (xs i) ξ * g ξ) :=
      integral_finsetSum _ fun i _ => hI' i
    _ = _ := by simp_rw [integral_const_mul, ← hu]

open GridExample OMA.S_mo_362972 in
lemma no_extension :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (α : ℝ), 0 < α → α < 1 →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω → IsConnected Ω →
    Bornology.IsBounded Ω → ∀ C : ℝ, 0 < C → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), (↑Y : Set _) ⊆ Ω →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, HolderNormLe α Y f C →
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y ∈ Y, u y = f y) ∧
          HasSobolevNormLe ((n : ℝ)/2+α) C₁ u) := by
  classical
  intro claim
  obtain ⟨C, _, hC⟩ :=
    claim 1 (by decide) (1/4) (by norm_num) (by norm_num) domain domain_open
      domain_connected domain_bounded 3 (by norm_num)
  let L : ℝ := ∫ ξ : E1, (weight ξ)⁻¹
  obtain ⟨m, hlarge⟩ := exists_nat_gt (max 1 (C^2 * L))
  have hm1 : 1 < (m : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hCm : C^2 * L < m := (le_max_right _ _).trans_lt hlarge
  have hm : 1 ≤ m := by exact_mod_cast hm1.le
  let xs (i : ℕ) : E1 := if h : i < m^4 then node m ⟨i,h⟩ else 0
  let φ (i : ℕ) := phase (xs i)
  have hmφ (i : ℕ) : AEStronglyMeasurable (φ i) volume :=
    (phase_continuous _).aestronglyMeasurable
  obtain ⟨σ, hσ, hcost⟩ := SobolevExample.chooseSigns volume (fun x : E1 => (weight x)⁻¹)
    recip_integrable (fun x => inv_nonneg.mpr (weight_pos x).le) φ hmφ
    (fun i x => phase_unit _ _) (m^4)
  obtain ⟨f, hf, hh⟩ := data_exists m hm (fun i => σ i.val) (fun i => hσ i.val)
  obtain ⟨u, hu, g, hg, hgI, hgB, hback⟩ := hC (grid m) (grid_subset m hm) f hh
  have hs : ((1 : ℕ) : ℝ)/2+1/4 = 3/4 := by norm_num
  rw [hs] at hgI hgB
  change Integrable (fun ξ => weight ξ * ‖g ξ‖ ^ 2) at hgI
  change (∫ ξ, weight ξ * ‖g ξ‖ ^ 2) ≤ C ^ 2 at hgB
  change ∀ x, (u x : ℂ) = ∫ ξ, phase x ξ * g ξ at hback
  let k := signedKernel σ xs (m^4)
  have hkI : Integrable (fun ξ => ‖k ξ‖ ^ 2 / weight ξ) := by
    simpa only [div_eq_mul_inv, k, signedKernel, SobolevExample.signSum, φ] using
      SobolevExample.signSum_integrable recip_integrable hmφ (fun i x => phase_unit _ _) hσ (m^4)
  have hkB : (∫ ξ, ‖k ξ‖ ^ 2 / weight ξ) ≤ (m : ℝ)^4 * L := by
    simpa only [div_eq_mul_inv, Nat.cast_pow, k, L, signedKernel, SobolevExample.signSum, φ] using hcost
  have hdu := (SobolevWitness.weighted_dual (k := k) weight_pos hg
    (kernel_continuous σ xs (m^4)).aestronglyMeasurable (fun _ => le_rfl) hgI hgB hkI hkB).2
  have heval : (∫ ξ, k ξ * g ξ) = (m : ℂ)^3 := by
    calc
      _ = ∑ i ∈ Finset.range (m^4), (σ i : ℂ) * (u (xs i) : ℂ) :=
        evaluation_sum hg hgI hgB hback _ _ _
      _ = ∑ _i ∈ Finset.range (m^4), ((m : ℂ)⁻¹) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        let j : Fin (m^4) := ⟨i,hi'⟩
        have hxs : xs i = node m j := dif_pos hi'
        rw [hxs, hu _ (node_mem_grid m j), hf j]
        change (σ i : ℂ) * (((σ i / (m : ℝ)) : ℝ) : ℂ) = _
        rcases hσ i with h | h <;> simp [h, div_eq_mul_inv]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
        field_simp <;> ring
  rw [heval, norm_pow, Complex.norm_natCast] at hdu
  have hmR : 0 < (m : ℝ) := by positivity
  have hpos := mul_pos (show 0 < (m:ℝ)^2-C^2*L by nlinarith) (pow_pos hmR 4)
  nlinarith

end SobolevCase

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362972.main) := SobolevCase.no_extension
