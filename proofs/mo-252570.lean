import OMAStatements.S_mo_252570
import Mathlib

/-
Adapted from Jouni Helminen, Differential transcendence of the cubic theta series:
a Lean 4 proof, v1.0.1, https://doi.org/10.5281/zenodo.24492865.
Upstream source revision 6a1cfe5. The modules were assembled into one file,
adapted to the repository's Mathlib revision and connected to its problem statement.
Distributed under the Apache License, Version 2.0.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
section FourierCompatibility

open MeasureTheory
open scoped FourierTransform

namespace Real

/-- Two integrable derivatives give a uniform bound after multiplication by (1+x²). -/
theorem one_add_sq_mul_norm_fourier_le {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hjets : ∀ k : ℕ, k ≤ 2 → Integrable (iteratedDeriv k f)) (x : ℝ) :
    (1 + x ^ 2) * ‖𝓕 f x‖ ≤
      (∫ y : ℝ, ‖f y‖) + (∫ y : ℝ, ‖iteratedDeriv 2 f y‖) / (2 * π) ^ 2 := by
  have l1 (g : ℝ → ℂ) : ‖𝓕 g x‖ ≤ ∫ y : ℝ, ‖g y‖ := by
    simpa only [Real.fourier_real_eq, Fourier.fourierIntegral_def] using
      (Fourier.norm_fourierIntegral_le_integral_norm 𝐞 volume g x)
  have hderiv := congrFun
    (Real.fourier_iteratedDeriv (N := 2) (n := 2) hf
      (fun k hk => hjets k (by exact_mod_cast hk)) (by norm_num)) x
  have hscalar : ‖(2 * (π : ℂ) * Complex.I * (x : ℂ))‖ ^ 2 = (2 * π) ^ 2 * x ^ 2 := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_pow, sq_abs]
  have hnorm : ‖𝓕 (iteratedDeriv 2 f) x‖ = (x ^ 2 * ‖𝓕 f x‖) * (2 * π) ^ 2 := by
    rw [hderiv, norm_smul, norm_pow, hscalar]
    ring
  have hweighted : x ^ 2 * ‖𝓕 f x‖ ≤ (∫ y : ℝ, ‖iteratedDeriv 2 f y‖) / (2 * π) ^ 2 :=
    (le_div_iff₀ (by positivity)).2 (hnorm ▸ l1 (iteratedDeriv 2 f))
  simpa only [add_mul, one_mul] using add_le_add (l1 f) hweighted

end Real

end FourierCompatibility

section Helminen_ActionSeparation
/-! Uniqueness of a normally convergent exponential expansion with variable amplitudes.
The real parameter x tends to infinity (reciprocal small parameter in the manuscript).
All zero statements are equalities of germs, allowing a different threshold per action. -/

namespace CubicTheta
open Filter Real Finset
open scoped Topology

/-- A power renormalization detects a nonzero amplitude. Fractional and negative
exponents are allowed, including every first nonzero Laurent–Puiseux term. -/
def Detectable (a : ℝ → ℂ) : Prop :=
  ∃ v c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c ≤ x ^ v * ‖a x‖

theorem detectable_of_leading {a : ℝ → ℂ} {v : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : Tendsto (fun x : ℝ ↦ x ^ v • a x) atTop (𝓝 z)) : Detectable a := by
  refine ⟨v, ‖z‖ / 2, half_pos (norm_pos_iff.mpr hz), ?_⟩
  filter_upwards [h.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hz))),
    eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hxpos v)] using hx.le

/-- Once earlier coefficients vanish, the exponential gap makes the next
coefficient smaller than every real power, even if it contains oscillations. -/
theorem flat_of_earlier_zero (w : ℕ → ℝ) (hw : StrictMono w) (a : ℕ → ℝ → ℂ)
    (b : ℕ → ℝ) (hb : Summable b) (K reserve : ℝ)
    (major : ∀ᶠ x : ℝ in atTop, ∀ n, ‖a n x‖ ≤ b n * exp (w n*reserve) * x ^ K)
    (zeroSum : ∀ᶠ x : ℝ in atTop, HasSum (fun n ↦ exp (-w n * x) • a n x) 0)
    (n : ℕ) (previous : ∀ i < n, ∀ᶠ x : ℝ in atTop, a i x = 0) (v : ℝ) :
    Tendsto (fun x : ℝ ↦ x^v • a n x) atTop (𝓝 0) := by
  have earlier := (eventually_all_finset (range n)).2
    (fun i hi ↦ previous i (mem_range.mp hi))
  let gap := w (n+1) - w n
  have hgap : 0 < gap := sub_pos.mpr (hw (Nat.lt_succ_self n))
  let B := ∑' j : ℕ, b (j + (n+1))
  have hb' : Summable (fun j : ℕ ↦ b (j + (n+1))) := (summable_nat_add_iff _).2 hb
  have small : Tendsto (fun x : ℝ ↦ (B * exp (w (n+1)*reserve)) * (x ^ (v+K) * exp (-gap*x))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (v+K) gap hgap).const_mul (B * exp (w (n+1)*reserve))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ small
  filter_upwards [major,zeroSum,earlier,eventually_gt_atTop (0:ℝ),eventually_ge_atTop reserve] with x hmaj hsum hprev hx hreserve
  let term (i : ℕ) : ℂ := exp ((w n - w i)*x) • a i x
  have scaled : HasSum term 0 := by
    have h := hsum.const_smul (exp (w n*x))
    simpa only [term, smul_smul, ← exp_add, sub_mul, neg_mul, sub_eq_add_neg, add_mul, smul_zero] using h
  have first : ∑ i ∈ range (n+1), term i = a n x := by
    rw [sum_range_succ, sum_eq_zero (fun i hi ↦ by simp [term, hprev i hi])]
    simp [term]
  have tail : (∑' j : ℕ, term (j+(n+1))) = -a n x := by
    have h := scaled.summable.sum_add_tsum_nat_add (n+1)
    rw [scaled.tsum_eq, first] at h
    exact eq_neg_of_add_eq_zero_right h
  let M := x ^ K * (exp (w (n+1)*reserve) * exp (-gap*x))
  have bound (j : ℕ) : ‖term (j+(n+1))‖ ≤ b (j+(n+1)) * M := by
    let i := j+(n+1)
    have hi : w (n+1) ≤ w i := hw.monotone (by dsimp [i]; omega)
    have he : exp ((w n-w i)*x) * exp (w i*reserve) ≤ exp (w (n+1)*reserve) * exp (-gap*x) := by
      rw [← exp_add, ← exp_add, exp_le_exp]; dsimp [gap]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hreserve)]
    have hbi : 0 ≤ b i := by
      have h := (norm_nonneg _).trans (hmaj i)
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (rpow_pos_of_pos hx K)) (exp_pos _)
    calc
      _ = exp ((w n-w i)*x) * ‖a i x‖ := by
        change ‖exp ((w n-w i)*x) • a i x‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmaj i) (exp_pos _).le
      _ = (b i * x^K) * (exp ((w n-w i)*x) * exp (w i*reserve)) := by ring
      _ ≤ (b i * x^K) * (exp (w (n+1)*reserve) * exp (-gap*x)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hbi (rpow_pos_of_pos hx K).le)
      _ = _ := by dsimp [M, i]; ring
  have hs := hb'.mul_right M
  have hn := Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) bound hs
  have hu := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum bound hs)
  rw [tail, norm_neg, hb'.tsum_mul_right] at hu
  have hfinal := mul_le_mul_of_nonneg_left hu (rpow_pos_of_pos hx v).le
  have ident : x ^ v * (B * M) = (B * exp (w (n+1)*reserve)) * (x ^ (v+K) * exp (-gap*x)) := by
    rw [rpow_add hx]; dsimp [M]; ring
  simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hx v)] using hfinal.trans_eq ident

/-- With an absolutely summable coefficient majorant and a common polynomial loss,
a zero sum forces each detectable-or-zero coefficient to be the zero germ. -/
theorem separate_actions (w : ℕ → ℝ) (hw : StrictMono w) (a : ℕ → ℝ → ℂ)
    (b : ℕ → ℝ) (hb : Summable b) (K reserve : ℝ)
    (major : ∀ᶠ x : ℝ in atTop, ∀ n, ‖a n x‖ ≤ b n * exp (w n*reserve) * x ^ K)
    (zeroSum : ∀ᶠ x : ℝ in atTop, HasSum (fun n ↦ exp (-w n * x) • a n x) 0)
    (detect : ∀ n, (∀ᶠ x : ℝ in atTop, a n x = 0) ∨ Detectable (a n)) :
    ∀ n, ∀ᶠ x : ℝ in atTop, a n x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases detect n with done | ⟨v,c,hc,lower⟩
    · exact done
    have flat := (flat_of_earlier_zero w hw a b hb K reserve major zeroSum n ih v).norm
    have small := flat.eventually (gt_mem_nhds (by simpa using hc : ‖(0:ℂ)‖ < c))
    filter_upwards [small,lower,eventually_gt_atTop (0:ℝ)] with x hs hl hx
    simp [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hx v)] at hs
    exact False.elim (hs.not_ge hl)

end CubicTheta
end Helminen_ActionSeparation

section Helminen_PakStokes_WaveProducts
/-! Absolute expansions along a fixed frequency ray. A single reserved unit of
inverse temperature buys summability before, during and after multiplication. -/
namespace CubicTheta
open Complex Filter Set
open scoped Topology
noncomputable section

structure WaveExpansion (ι : Type*) where
  rate : ι → ℂ
  amplitude : ι → ℝ → ℂ
  budget : ι → ℝ
  loss : ℕ
  re_nonneg : ∀ i, 0 ≤ (rate i).re
  budget_nonneg : ∀ i, 0 ≤ budget i
  summable_budget : Summable budget
  bound : ∀ᶠ x : ℝ in atTop, ∀ i,
    ‖amplitude i x‖ ≤ budget i * Real.exp (rate i).re * x^loss

namespace WaveExpansion
variable {ι κ : Type*}

def term (a : WaveExpansion ι) (x : ℝ) (i : ι) := exp (-a.rate i*x)*a.amplitude i x
def value (a : WaveExpansion ι) (x : ℝ) := ∑' i, a.term x i

theorem norm_term_bound (a : WaveExpansion ι) :
    ∀ᶠ x : ℝ in atTop, ∀ i, ‖a.term x i‖ ≤ a.budget i*x^a.loss := by
  filter_upwards [a.bound,eventually_ge_atTop (1:ℝ)] with x hb hx i
  simp only [term,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero]
  calc _ ≤ Real.exp (-(a.rate i).re*x)*(a.budget i*Real.exp (a.rate i).re*x^a.loss) :=
      mul_le_mul_of_nonneg_left (hb i) (Real.exp_pos _).le
       _ = (Real.exp (-(a.rate i).re*x)*Real.exp (a.rate i).re)*(a.budget i*x^a.loss) := by ring
       _ ≤ 1*(a.budget i*x^a.loss) := by
         rw [← Real.exp_add]; apply mul_le_mul_of_nonneg_right _ (mul_nonneg (a.budget_nonneg i) (by positivity))
         apply Real.exp_le_one_iff.mpr; nlinarith [mul_nonneg (a.re_nonneg i) (sub_nonneg.mpr hx)]
       _ = _ := one_mul _

theorem norm_summable (a : WaveExpansion ι) :
    ∀ᶠ x : ℝ in atTop, Summable (fun i ↦ ‖a.term x i‖) := by
  filter_upwards [a.norm_term_bound] with x hb
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (a.summable_budget.mul_right _)

/-- A common tail for the individual derivative identities and the two
expansion budgets suffice to differentiate the entire series on a tail.
Polynomial growth in x is handled on a bounded interval about each point. -/
theorem hasDerivAt_value (a d : WaveExpansion ι)
    (jets : ∀ᶠ x : ℝ in atTop, ∀ i, HasDerivAt (fun y ↦ a.term y i) (d.term x i) x) :
    ∀ᶠ x : ℝ in atTop, HasDerivAt a.value (d.value x) x := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (jets.and d.norm_term_bound)
  filter_upwards [eventually_gt_atTop (max L 0),a.norm_summable] with x hx hs
  let R := x+1
  have inside : x ∈ Ioo (max L 0) R := ⟨hx,by dsimp [R]; linarith⟩
  apply hasDerivAt_tsum_of_isPreconnected (d.summable_budget.mul_right (R^d.loss))
    isOpen_Ioo isPreconnected_Ioo (t := Ioo (max L 0) R) _ _ inside hs.of_norm inside
  · exact fun i y hy ↦ (hL y ((le_max_left ..).trans hy.1.le)).1 i
  · intro i y hy
    exact ((hL y ((le_max_left ..).trans hy.1.le)).2 i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((le_max_right ..).trans hy.1.le) hy.2.le _)
        (d.budget_nonneg i))

/-- Iteration only intersects finitely many tail conditions for a given jet. -/
theorem iteratedDeriv_value (a : ℕ → WaveExpansion ι)
    (jets : ∀ j, ∀ᶠ x : ℝ in atTop, ∀ i, HasDerivAt
      (fun y ↦ (a j).term y i) ((a (j+1)).term x i) x) (j : ℕ) :
    iteratedDeriv j (a 0).value =ᶠ[atTop] (a j).value := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨L,hL⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_gt_atTop L,hasDerivAt_value _ _ (jets j)] with x hx hd
    have near : iteratedDeriv j (a 0).value =ᶠ[𝓝 x] (a j).value :=
      (lt_mem_nhds hx).mono fun y hy ↦ hL y hy.le
    exact near.deriv_eq.trans hd.deriv

def add (a : WaveExpansion ι) (b : WaveExpansion κ) : WaveExpansion (ι ⊕ κ) where
  rate := Sum.elim a.rate b.rate
  amplitude := Sum.elim a.amplitude b.amplitude
  budget := Sum.elim a.budget b.budget
  loss := max a.loss b.loss
  re_nonneg := by rintro (i|j); exacts [a.re_nonneg i,b.re_nonneg j]
  budget_nonneg := by rintro (i|j); exacts [a.budget_nonneg i,b.budget_nonneg j]
  summable_budget := (HasSum.sum (f := Sum.elim a.budget b.budget)
    a.summable_budget.hasSum b.summable_budget.hasSum).summable
  bound := by
    filter_upwards [a.bound,b.bound,eventually_ge_atTop (1:ℝ)] with x ha hb hx
    rintro (i|j)
    · exact (ha i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left ..))
        (mul_nonneg (a.budget_nonneg i) (Real.exp_pos _).le))
    · exact (hb j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right ..))
        (mul_nonneg (b.budget_nonneg j) (Real.exp_pos _).le))

def mul (a : WaveExpansion ι) (b : WaveExpansion κ) : WaveExpansion (ι × κ) where
  rate := fun (i,j) ↦ a.rate i + b.rate j
  amplitude := fun (i,j) x ↦ a.amplitude i x * b.amplitude j x
  budget := fun (i,j) ↦ a.budget i * b.budget j
  loss := a.loss+b.loss
  re_nonneg := fun (i,j) ↦ add_nonneg (a.re_nonneg i) (b.re_nonneg j)
  budget_nonneg := fun (i,j) ↦ mul_nonneg (a.budget_nonneg i) (b.budget_nonneg j)
  summable_budget := a.summable_budget.mul_of_nonneg b.summable_budget a.budget_nonneg b.budget_nonneg
  bound := by
    filter_upwards [a.bound,b.bound,eventually_ge_atTop (0:ℝ)] with x ha hb hx
    rintro ⟨i,j⟩
    rw [norm_mul,Complex.add_re,Real.exp_add,pow_add]
    calc _ ≤ _ := mul_le_mul (ha i) (hb j) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
         _ = _ := by ring

theorem value_add (a : WaveExpansion ι) (b : WaveExpansion κ) :
    ∀ᶠ x : ℝ in atTop, (a.add b).value x = a.value x + b.value x := by
  filter_upwards [a.norm_summable,b.norm_summable] with x ha hb
  exact (HasSum.sum (f := (a.add b).term x) ha.of_norm.hasSum hb.of_norm.hasSum).tsum_eq

theorem value_mul (a : WaveExpansion ι) (b : WaveExpansion κ) :
    ∀ᶠ x : ℝ in atTop, (a.mul b).value x = a.value x * b.value x := by
  filter_upwards [a.norm_summable,b.norm_summable] with x ha hb
  have h := ha.of_norm.hasSum.mul hb.of_norm.hasSum (summable_mul_of_summable_norm ha hb)
  apply HasSum.tsum_eq (h.congr_fun ?_)
  rintro ⟨i,j⟩
  simp only [term,mul,neg_add_rev,add_mul,Complex.exp_add]; ring

/-- Push the unweighted summable budget forward on the very same fibers as the
amplitudes. Equal complex rates are essential for factoring out one phase. -/
def groupAmplitude (a : WaveExpansion ι) (g : ι → κ) (k : κ) (x : ℝ) :=
  ∑' i : g ⁻¹' {k}, a.amplitude i x

def groupBudget (a : WaveExpansion ι) (g : ι → κ) (k : κ) :=
  ∑' i : g ⁻¹' {k}, a.budget i

theorem grouped_budget (a : WaveExpansion ι) (g : ι → κ) :
    Summable (a.groupBudget g) := (a.summable_budget.hasSum.tsum_fiberwise g).summable

theorem grouped_bound (a : WaveExpansion ι) (g : ι → κ) (r : κ → ℂ)
    (hr : ∀ i, a.rate i = r (g i)) :
    ∀ᶠ x : ℝ in atTop, ∀ k, ‖a.groupAmplitude g k x‖ ≤
      a.groupBudget g k * Real.exp (r k).re * x^a.loss := by
  filter_upwards [a.bound] with x hb k
  have hs := (a.summable_budget.subtype (fun i ↦ g i = k)).mul_right (Real.exp (r k).re * x^a.loss)
  have le (i : g ⁻¹' {k}) : ‖a.amplitude i x‖ ≤ a.budget i * (Real.exp (r k).re*x^a.loss) := by
    have he : g i = k := i.property
    simpa only [hr,he,mul_assoc] using hb i
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) le hs
  exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum le hs).trans_eq (by
    rw [tsum_mul_right]; simp [groupBudget,mul_assoc]))

theorem grouped_hasSum (a : WaveExpansion ι) (g : ι → κ) (r : κ → ℂ)
    (hr : ∀ i, a.rate i = r (g i)) :
    ∀ᶠ x : ℝ in atTop, HasSum (fun k ↦ exp (-r k*x)*a.groupAmplitude g k x) (a.value x) := by
  filter_upwards [a.norm_summable] with x ha
  apply (ha.of_norm.hasSum.tsum_fiberwise g).congr_fun
  intro k
  unfold groupAmplitude
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  have he : g i = k := i.property
  simp only [term,hr,he]

end WaveExpansion
end
end CubicTheta
end Helminen_PakStokes_WaveProducts

section Helminen_PakStokes_PhysicalPhases
/-! Distinct oscillations at one real decay rate on the physical ray. A
translation eliminates one frequency without losing the selected frequency. -/
namespace CubicTheta
open Complex Filter Finset
open scoped Topology
noncomputable section

def oscillation (b x : ℝ) := Complex.exp (↑(b*x)*I)

@[simp] theorem norm_oscillation (b x : ℝ) : ‖oscillation b x‖ = 1 := by
  simp [oscillation,Complex.norm_exp]

theorem oscillation_add (b x h : ℝ) :
    oscillation b (x+h) = oscillation b h * oscillation b x := by
  simp [oscillation,mul_add,Complex.exp_add,mul_comm]

private theorem distinct_shift {a b : ℝ} (hne : a ≠ b) :
    ∃ h : ℝ, oscillation a h ≠ oscillation b h := by
  let h := Real.pi/(a-b)
  have hh : (a-b)*h = Real.pi := by dsimp [h]; field_simp [sub_ne_zero.mpr hne]
  have eqn : oscillation a h = -oscillation b h := by
    unfold oscillation
    rw [show a*h = Real.pi+b*h by nlinarith [hh]]
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  refine ⟨h,fun he ↦ ?_⟩
  have hz : oscillation b h = 0 := by linear_combination (eqn-he)/2
  exact Complex.exp_ne_zero _ hz

/-- A finite trigonometric polynomial tending to zero has zero coefficients.
Only the selected frequency must be distinct from each of the others. -/
theorem oscillatory_coefficient_zero {ι : Type*} [DecidableEq ι] (target : ι)
    (b : ι → ℝ) (s : Finset ι) (apart : ∀ i ∈ s, b target ≠ b i)
    (c : ι → ℂ) (lim : Tendsto (fun x : ℝ ↦ c target*oscillation (b target) x +
      ∑ i ∈ s, c i*oscillation (b i) x) atTop (𝓝 0)) : c target = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simpa [norm_mul] using lim.norm
  | @insert i s hi ih =>
    obtain ⟨h,hn⟩ := distinct_shift (apart i (mem_insert_self ..))
    let d (j : ι) := c j * (oscillation (b j) h - oscillation (b i) h)
    have translate : Tendsto (fun x : ℝ ↦ x+h) atTop atTop := by
      apply tendsto_atTop.2; intro y; filter_upwards [eventually_ge_atTop (y-h)] with x hx; linarith
    have diff := (lim.comp translate).sub (lim.const_mul (oscillation (b i) h))
    have reduced : Tendsto (fun x : ℝ ↦ d target * oscillation (b target) x +
        ∑ j ∈ s, d j * oscillation (b j) x) atTop (𝓝 0) := by
      rw [mul_zero,sub_zero] at diff
      apply diff.congr
      intro x
      simp only [Function.comp_apply,sum_insert hi,oscillation_add,mul_add,mul_sum]
      have inner (j : ι) : c j*(oscillation (b j) h*oscillation (b j) x) -
          oscillation (b i) h*(c j*oscillation (b j) x) = d j*oscillation (b j) x := by
        dsimp [d]; ring
      rw [show ∑ j ∈ s, d j*oscillation (b j) x = _ from
        (sum_congr rfl fun j _ ↦ inner j).symm, sum_sub_distrib]
      dsimp [d]; ring
    exact (mul_eq_zero.mp (ih (fun j hj ↦ apart j (mem_insert_of_mem hj)) d reduced)).resolve_right
      (sub_ne_zero.mpr hn)

/-- An all-orders flat sum over a finite frequency cluster forces every
amplitude with an ordinary first power asymptotic (or a zero germ) to vanish. -/
theorem physical_cluster_flat {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (inject : Set.InjOn b (s : Set ι)) (a : ι → ℝ → ℂ)
    (asymp : ∀ i ∈ s, (∀ᶠ x : ℝ in atTop, a i x = 0) ∨ ∃ v : ℝ, ∃ z : ℂ, z ≠ 0 ∧
      Tendsto (fun x : ℝ ↦ x^v • a i x) atTop (𝓝 z))
    (flat : ∀ u : ℝ, Tendsto (fun x : ℝ ↦ x^u • ∑ i ∈ s, oscillation (b i) x*a i x)
      atTop (𝓝 0)) : ∀ i ∈ s, ∀ᶠ x : ℝ in atTop, a i x = 0 := by
  classical
  let active := s.filter fun i ↦ ¬∀ᶠ x : ℝ in atTop, a i x = 0
  by_contra! bad
  obtain ⟨i,hi,hn⟩ := bad
  have hne : active.Nonempty := ⟨i,mem_filter.mpr ⟨hi,fun h ↦ (hn.and_eventually h).exists.elim (fun _ h ↦ h.1 h.2)⟩⟩
  have hA j (hj : j ∈ active) := (asymp j (mem_filter.mp hj).1).resolve_left (mem_filter.mp hj).2
  choose v z nz lead using hA
  let power (j : ι) := if hj : j ∈ active then v j hj else 0
  obtain ⟨k,hk,hmin⟩ := active.exists_min_image power hne
  let coeff (j : ι) := if hj : j ∈ active then if power j = power k then z j hj else 0 else 0
  have hkz : coeff k ≠ 0 := by simpa [coeff,hk] using nz k hk
  have each (j : ι) (hj : j ∈ s) :
      Tendsto (fun x : ℝ ↦ x^(power k) • a j x) atTop (𝓝 (coeff j)) := by
    by_cases ha : j ∈ active
    · have l : Tendsto (fun x : ℝ ↦ x^(power j) • a j x) atTop (𝓝 (z j ha)) := by
        simpa only [power,dif_pos ha] using lead j ha
      by_cases same : power j = power k
      · simpa [coeff,ha,same] using l
      have lt := lt_of_le_of_ne (hmin j ha) (Ne.symm same)
      have dec : Tendsto (fun x : ℝ ↦ x^(power k-power j)) atTop (𝓝 0) := by
        simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr lt)
      have h := dec.smul l
      rw [zero_smul] at h
      apply (show coeff j = 0 by simp [coeff,ha,same]) ▸ h.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [smul_smul,← Real.rpow_add hx,sub_add_cancel]
    · have hz : ∀ᶠ x : ℝ in atTop, a j x = 0 := by simpa [active,hj] using ha
      simp only [coeff,dif_neg ha]
      apply tendsto_const_nhds.congr'; filter_upwards [hz] with x hx; simp [hx]
  have err (j : ι) (hj : j ∈ s) : Tendsto (fun x : ℝ ↦
      oscillation (b j) x*(x^(power k) • a j x - coeff j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [norm_mul] using (((each j hj).sub_const (coeff j)).norm)
  have lim := (flat (power k)).sub (tendsto_finsetSum s err)
  simp only [sum_const_zero,sub_zero] at lim
  have poly : Tendsto (fun x : ℝ ↦ ∑ j ∈ s, coeff j*oscillation (b j) x) atTop (𝓝 0) := by
    apply lim.congr
    intro x
    simp only [Finset.smul_sum,← sum_sub_distrib,← mul_smul_comm]
    apply sum_congr rfl; intro j _
    simp [Complex.real_smul]; ring
  have ks := (mem_filter.mp hk).1
  apply hkz
  apply oscillatory_coefficient_zero k b (s.erase k) (fun j hj h ↦
    (ne_of_mem_erase hj) ((inject ks (mem_of_mem_erase hj) h).symm)) coeff
  apply poly.congr; intro x
  exact (add_sum_erase _ (fun j ↦ coeff j*oscillation (b j) x) ks).symm

/-- Real decay gives an ordered outer series. Within each decay rate, translation
separates the finitely many distinct imaginary frequencies. -/
theorem separate_physical_products {ι : Type*} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (a : WaveExpansion ι) (g : ι → Σ n, κ n) (w : ℕ → ℝ) (b : ∀ n, κ n → ℝ)
    (hr : ∀ i, a.rate i = ⟨w (g i).1,-b (g i).1 (g i).2⟩)
    (order : StrictMono w) (apart : ∀ n, Function.Injective (b n))
    (zero : ∀ᶠ x : ℝ in atTop, a.value x = 0)
    (asymp : ∀ k, (∀ᶠ x : ℝ in atTop, a.groupAmplitude g k x = 0) ∨
      ∃ v : ℝ, ∃ z : ℂ, z ≠ 0 ∧ Tendsto
        (fun x : ℝ ↦ x^v • a.groupAmplitude g k x) atTop (𝓝 z)) :
    ∀ n (j : κ n), ∀ᶠ x : ℝ in atTop, a.groupAmplitude g ⟨n,j⟩ x = 0 := by
  classical
  let r (k : Σ n, κ n) : ℂ := ⟨w k.1,-b k.1 k.2⟩
  let cluster (n : ℕ) (x : ℝ) := ∑ j : κ n, oscillation (b n j) x * a.groupAmplitude g ⟨n,j⟩ x
  let B (n : ℕ) := ∑ j : κ n, a.groupBudget g ⟨n,j⟩
  have budget : Summable B := by simpa [B,tsum_fintype] using (a.grouped_budget g).sigma
  have major : ∀ᶠ x : ℝ in atTop, ∀ n, ‖cluster n x‖ ≤ B n * Real.exp (w n*1) * x^(a.loss:ℝ) := by
    filter_upwards [a.grouped_bound g r hr] with x hx n
    unfold cluster B
    simp only [Finset.sum_mul,mul_one,Real.rpow_natCast]
    apply (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j _
    simpa [norm_mul,r] using hx ⟨n,j⟩
  have zeroSum : ∀ᶠ x : ℝ in atTop, HasSum (fun n ↦ Real.exp (-w n*x) • cluster n x) 0 := by
    filter_upwards [a.grouped_hasSum g r hr,zero] with x hx hz
    rw [hz] at hx
    apply hx.sigma
    intro n
    convert! hasSum_fintype (fun j : κ n ↦ Complex.exp (-r ⟨n,j⟩ * x) * a.groupAmplitude g ⟨n,j⟩ x) using 1
    unfold cluster
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Complex.real_smul,oscillation,← mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [r,Complex.mul_re,Complex.mul_im]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have earlier (m : ℕ) (hm : m < n) : ∀ᶠ x : ℝ in atTop, cluster m x = 0 := by
      filter_upwards [eventually_all.2 (ih m hm)] with x hx
      simp [cluster,hx]
    exact fun j ↦ physical_cluster_flat univ (b n) (apart n).injOn
      (fun k ↦ a.groupAmplitude g ⟨n,k⟩) (fun k _ ↦ asymp ⟨n,k⟩)
      (flat_of_earlier_zero w order cluster B budget a.loss 1 major zeroSum n earlier) j (mem_univ j)

end
end CubicTheta
end Helminen_PakStokes_PhysicalPhases

section Helminen_PakStokes_PhysicalAiry
/-! Poisson summation at positive physical temperature and the cubic Airy
contour. The even extension exp(-t|x|³) is only twice continuously differentiable. -/
namespace CubicTheta.Physical
open Real Complex Set Filter MeasureTheory Asymptotics
open scoped Topology FourierTransform
noncomputable section

def envelope (t x : ℝ) := Real.exp (-t*|x|^3)
def profile (t x : ℝ) : ℂ := envelope t x

private theorem deriv_signed_sq (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y*|y|) (2*|x|) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · convert! (hasDerivAt_id x).mul (hasDerivAt_abs_neg h) using 1; simp [abs_of_neg h]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun u : ℝ ↦ |u|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    simp only [abs_zero,mul_zero,zero_add,sub_zero,smul_eq_mul]
    apply h.congr'; filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← mul_assoc,inv_mul_cancel₀ (by exact hu),one_mul]
  · convert! (hasDerivAt_id x).mul (hasDerivAt_abs_pos h) using 1; simp [abs_of_pos h]; ring

private theorem deriv_abs_cube (x : ℝ) : HasDerivAt (fun y : ℝ ↦ |y|^3) (3*x*|x|) x := by
  have eqn : (fun y : ℝ ↦ |y|^3) = fun y : ℝ ↦ y*(y*|y|) := by
    funext y; rw [pow_succ,sq_abs]; ring
  rw [eqn]
  convert! (hasDerivAt_id x).mul (deriv_signed_sq x) using 1; simp only [id_eq]; ring

private theorem deriv_envelope (t x : ℝ) : HasDerivAt (envelope t)
    ((-3*t)*(x*|x|)*envelope t x) x := by
  unfold envelope
  convert! ((deriv_abs_cube x).const_mul (-t)).exp using 1; ring

private def d1 (t x : ℝ) : ℂ := ((-3*t)*(x*|x|)*envelope t x : ℝ)
private def d2 (t x : ℝ) : ℂ := ((9*t^2*x^4 - 6*t*|x|)*envelope t x : ℝ)

private theorem deriv_profile (t x : ℝ) : HasDerivAt (profile t) (d1 t x) x :=
  (deriv_envelope t x).ofReal_comp

private theorem deriv_d1 (t x : ℝ) : HasDerivAt (d1 t) (d2 t x) x := by
  have h := (((deriv_signed_sq x).const_mul (-3*t)).mul (deriv_envelope t x)).ofReal_comp
  convert! h using 1
  unfold d2
  congr 1
  rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg,abs_of_nonpos,hx] <;> ring

private theorem profile_smooth (t : ℝ) : ContDiff ℝ 2 (profile t) := by
  have h1 : deriv (profile t) = d1 t := funext fun x ↦ (deriv_profile t x).deriv
  have h2 : deriv (d1 t) = d2 t := funext fun x ↦ (deriv_d1 t x).deriv
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiff_succ_iff_deriv,h1,contDiff_one_iff_deriv,h2]
  exact ⟨fun x ↦ (deriv_profile t x).differentiableAt,by simp,
    fun x ↦ (deriv_d1 t x).differentiableAt,by unfold d2 envelope; fun_prop⟩

private theorem moment_integrable {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x|^k * envelope t x) := by
  apply Integrable.of_integral_ne_zero
  change (∫ x : ℝ, (fun y : ℝ ↦ y^k*Real.exp (-t*y^3)) |x|) ≠ 0
  rw [integral_comp_abs (f := fun y : ℝ ↦ y^k*Real.exp (-t*y^3))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := k) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ)) ht
  simp only [Real.rpow_natCast,Real.rpow_ofNat] at h
  rw [h]
  have hg := Real.Gamma_pos_of_pos (show 0 < ((k:ℝ)+1)/3 by positivity)
  positivity

private theorem profile_integrable {t : ℝ} (ht : 0 < t) : Integrable (profile t) := by
  change Integrable (fun x : ℝ ↦ (envelope t x : ℂ))
  have h : Integrable (envelope t) := by simpa only [pow_zero,one_mul] using moment_integrable ht 0
  exact h.ofReal

private theorem jets_integrable {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : k ≤ 2) :
    Integrable (iteratedDeriv k (profile t)) := by
  have h1 : deriv (profile t) = d1 t := funext fun x ↦ (deriv_profile t x).deriv
  have h2 : deriv (d1 t) = d2 t := funext fun x ↦ (deriv_d1 t x).deriv
  interval_cases k
  · simpa using profile_integrable ht
  · simp only [iteratedDeriv_one,h1]
    apply (((moment_integrable ht 2).const_mul (3*t))).mono'
    · exact (by unfold d1 envelope; fun_prop : Continuous (d1 t)).aestronglyMeasurable
    apply ae_of_all; intro x
    change ‖(((-3*t)*(x*|x|)*envelope t x : ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp [abs_mul,abs_of_pos ht,sq]; ring_nf
    have hp : 0 < envelope t x := Real.exp_pos _
    rw [abs_of_pos hp]
  · rw [iteratedDeriv_succ,iteratedDeriv_one,h1,h2]
    have h := (((moment_integrable ht 4).const_mul (9*t^2)).sub
      ((moment_integrable ht 1).const_mul (6*t))).ofReal (𝕜 := ℂ)
    apply h.congr
    apply ae_of_all; intro x
    simp [d2,show |x|^4 = x^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs]; ring]; ring

private theorem decay_of_bound {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ x, (1+x^2)*‖f x‖ ≤ C) :
    f =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  have hn : 0 < |x| := hx
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_ofNat,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [h x,norm_nonneg (f x),sq_abs x]

private theorem profile_bound {t : ℝ} (ht : 0 < t) (x : ℝ) : (1+x^2)*‖profile t x‖ ≤ 2+1/t := by
  have small : envelope t x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (abs_nonneg x) 3])
  have pos : 0 < envelope t x := Real.exp_pos _
  have norm : ‖profile t x‖ = envelope t x := by simp [profile,abs_of_pos pos]
  rw [norm]
  by_cases hx : |x| ≤ 1
  · have hsq : x^2 ≤ 1 := by nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) pos.le,one_div_pos.mpr ht]
  · have hpow : x^2 ≤ |x|^3 := by rw [show |x|^3 = |x|^2*|x| from pow_succ _ _,sq_abs]; nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ |x|-1)]
    have h := Real.add_one_le_exp (t*|x|^3)
    have he : x^2 * envelope t x ≤ 1/t := by
      unfold envelope
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ht]
      nlinarith [mul_le_mul_of_nonneg_left hpow ht.le]
    nlinarith

private theorem fourier_decay {t : ℝ} (ht : 0 < t) :
    𝓕 (profile t) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) :=
  decay_of_bound (Real.one_add_sq_mul_norm_fourier_le (profile_smooth t) (jets_integrable ht))

theorem poisson_physical {t : ℝ} (ht : 0 < t) :
    ∑' n : ℤ, profile t n = ∑' n : ℤ, 𝓕 (profile t) n := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay ((profile_smooth t).continuous) (by norm_num : (1:ℝ)<2)
    (decay_of_bound (profile_bound ht)) (fourier_decay ht) 0
  simpa using h

/-- The one-sided cubic transform. -/
def J (t : ℝ) (z : ℂ) := ∫ r in Ioi (0:ℝ), Complex.exp (-(t:ℂ)*(r:ℂ)^3+z*r)

theorem J_integrable {t : ℝ} (ht : 0 < t) (z : ℂ) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-(t:ℂ)*(r:ℂ)^3+z*r)) (Ioi 0) := by
  let M := max 1 ((|z.re|+1)/t)
  let C := (|z.re|+1)*M
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans (le_max_left ..))
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul (Real.exp C)).mono'
  · exact (by fun_prop : Continuous (fun r : ℝ ↦ Complex.exp (-(t:ℂ)*(r:ℂ)^3+z*r))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  change 0 < r at hr
  have eqn : -(t:ℂ)*(r:ℂ)^3 = ((-t*r^3:ℝ):ℂ) := by push_cast; rfl
  rw [Complex.norm_exp,eqn,Complex.add_re,ofReal_re]
  change _ ≤ Real.exp C * Real.exp (-1*r)
  rw [← Real.exp_add,Real.exp_le_exp]; simp only [Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self z.re) hr.le
  by_cases h : r ≤ M
  · have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |z.re|+1)
    dsimp [C]; nlinarith [mul_nonneg ht.le (pow_nonneg hr.le 3)]
  · have large : (|z.re|+1)/t ≤ r := (le_max_right ..).trans (le_of_not_ge h)
    have hr1 : 1 ≤ r := (le_max_left ..).trans (le_of_not_ge h)
    have h2 := (div_le_iff₀ ht).mp large
    have h3 : r ≤ r^2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    have h4 := mul_le_mul_of_nonneg_right h3 ht.le
    nlinarith [mul_le_mul_of_nonneg_right (h2.trans h4) hr.le]

def h : ℂ := ⟨Real.sqrt 3 / 2,-1/2⟩
def k : ℂ := ⟨Real.sqrt 3 / 2,1/2⟩
def upper : ℂ := ⟨1/2,Real.sqrt 3 / 2⟩
def lower : ℂ := ⟨1/2,-Real.sqrt 3 / 2⟩

/-- DLMF 9.5.4 parametrized along its lower (inward) and upper (outward)
straight rays. Their directions cube to −1. -/
def airyContour (z : ℂ) :=
  (upper * J (1/3) (-z*upper) - lower * J (1/3) (-z*lower)) / (2*Real.pi*I)

private theorem roots : h*upper = k ∧ h*lower = -I ∧
    upper^3 = -1 ∧ lower^3 = -1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨?_,?_,?_,?_⟩ <;> apply Complex.ext <;>
    norm_num [pow_succ,h,k,upper,lower,Complex.mul_re,Complex.mul_im] <;> nlinarith [congrArg (fun y : ℝ ↦ y*Real.sqrt 3) hs]

theorem J_scale {α t : ℝ} (ha : 0 < α) (cube : α^3=3*t) (z : ℂ) :
    J (1/3) (z/α) = α * J t z := by
  let f (r : ℝ) := Complex.exp (-(1/3:ℂ)*(r:ℂ)^3+(z/α)*r)
  have sc := integral_comp_mul_left_Ioi' f 0 ha
  simp only [mul_zero] at sc
  change _ = (α:ℂ)*_
  calc _ = α • ∫ x in Ioi (0:ℝ), f (α*x) := by simpa [J,f] using sc.symm
       _ = _ := by
         rw [Complex.real_smul]; congr 1
         apply setIntegral_congr_fun measurableSet_Ioi; intro x _
         unfold f
         have hc : (α:ℂ)^3=3*(t:ℂ) := by exact_mod_cast cube
         have hn : (α:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
         push_cast; rw [mul_pow,hc]; field_simp

/-- Exact coefficient of the physical Airy mode, including its complex phase.
All integrals in the statement run along fixed rays. -/
theorem airy_mode {α t : ℝ} (ha : 0 < α) (cube : α^3=3*t) (b : ℝ) :
    J t (I*b) = I*k*J t (-k*b) + (2*Real.pi*h/α)*airyContour (h*b/α) := by
  have hu : -(h*b/α)*upper = (-k*b)/α := by
    rw [show -(h*b/α)*upper = -(h*upper)*b/α by ring,roots.1]
  have hl : -(h*b/α)*lower = (I*b)/α := by
    rw [show -(h*b/α)*lower = -(h*lower)*b/α by ring,roots.2.1,neg_neg]
  rw [airyContour,hu,hl,J_scale ha cube,J_scale ha cube]
  have hn : (α:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hn,hp,I_ne_zero]
  rw [I_sq]
  linear_combination J t (I*b) * roots.2.1 - J t (-(b*k)) * roots.1

/-- Split the Fourier integral at zero. Negative Fourier frequencies are
allowed as well, so the result can be substituted in the integer Poisson sum. -/
theorem fourier_profile {t : ℝ} (ht : 0 < t) (w : ℝ) :
    𝓕 (profile t) w = J t (I*(2*Real.pi*w)) + J t (-I*(2*Real.pi*w)) := by
  let f (x : ℝ) := Complex.exp (↑(-2*Real.pi*x*w)*I) * profile t x
  have hi : Integrable f := by
    apply (profile_integrable ht).norm.mono'
    · exact (by unfold f profile envelope; fun_prop : Continuous f).aestronglyMeasurable
    · apply ae_of_all; intro x; simp [f,Complex.norm_exp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change ∫ x, f x = _
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hi,compl_Iic,
    ← show (∫ x in Ioi (0:ℝ), f (-x)) = ∫ x in Iic 0, f x by simp]
  congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioi <;> intro x hx <;>
    simp only [f,profile,envelope,abs_neg,abs_of_pos (show 0 < x from hx),Complex.ofReal_exp,
      ← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

private theorem J_conj (t : ℝ) (z : ℂ) : J t (star z) = star (J t z) := by
  unfold J
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]; apply setIntegral_congr_fun measurableSet_Ioi; intro x _
  simp [← Complex.exp_conj]

def physicalMode (α t b : ℝ) : ℂ :=
  I*k*J t (-k*b) + (2*Real.pi*h/α)*airyContour (h*b/α)

theorem fourier_mode {α t : ℝ} (ht : 0 < t) (ha : 0 < α) (cube : α^3=3*t) (w : ℝ) :
    𝓕 (profile t) w = (2*(physicalMode α t (2*Real.pi*w)).re : ℝ) := by
  rw [fourier_profile ht]
  have neg (b : ℝ) : -I*b = star (I*b) := by simp
  let b := 2*Real.pi*w
  have castB : (2:ℂ)*Real.pi*w = (b:ℂ) := by simp [b]
  rw [castB,neg,J_conj,airy_mode ha cube]
  change physicalMode _ _ _ + star (physicalMode _ _ _) = _
  apply Complex.ext <;> simp; ring

theorem zero_mode {t : ℝ} (ht : 0 < t) :
    J t 0 = ((t^(-(1:ℝ)/3)*Real.Gamma (4/3) : ℝ) : ℂ) := by
  have h := _root_.integral_exp_neg_mul_rpow (p := 3) (by norm_num) ht
  rw [show (1:ℝ)/3+1 = 4/3 by norm_num] at h
  simp only [Real.rpow_ofNat] at h
  rw [← h, ← integral_complex_ofReal]; unfold J
  apply setIntegral_congr_fun measurableSet_Ioi; intro x _
  simp [Complex.ofReal_exp]

theorem cubeSeries_airy {α t : ℝ} (ht : 0 < t) (ha : 0 < α) (cube : α^3=3*t) :
    (∑' n : ℕ, (Real.exp (-t*(n:ℝ)^3) : ℂ)) =
      1/2 + J t 0 + ∑' m : ℕ+, ((2*(physicalMode α t (2*Real.pi*m)).re : ℝ) : ℂ) := by
  have hp : Summable (fun n : ℤ ↦ profile t n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((decay_of_bound (profile_bound ht)).comp_tendsto Int.tendsto_coe_cofinite)
  have hf : Summable (fun n : ℤ ↦ 𝓕 (profile t) n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((fourier_decay ht).comp_tendsto Int.tendsto_coe_cofinite)
  have ep : (fun n : ℤ ↦ profile t n).Even := by intro n; simp [profile,envelope]
  have ef : (fun n : ℤ ↦ 𝓕 (profile t) n).Even := by
    intro n; simp [fourier_profile ht,add_comm]
  have z := poisson_physical ht
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat ep hp,tsum_int_eq_zero_add_two_mul_tsum_pnat ef hf] at z
  have hpNat := (summable_int_iff_summable_nat_and_neg.mp hp).1
  have pos := tsum_zero_pnat_eq_tsum_nat hpNat
  simp only [Int.cast_natCast,Int.cast_zero,Nat.cast_zero] at pos z
  have normNat (n : ℕ) : profile t n = (Real.exp (-t*(n:ℝ)^3) : ℂ) := by
    simp [profile,envelope,abs_of_nonneg]
  simp only [← normNat]
  rw [← pos]
  rw [fourier_profile ht 0] at z
  simp only [mul_zero,ofReal_zero] at z
  simp only [fourier_mode ht ha cube] at z
  have hz : profile t 0 = 1 := by simp [profile,envelope]
  rw [hz] at z ⊢
  simp only [two_nsmul] at z
  linear_combination z/2


end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalAiry

section Helminen_PakStokes_PhysicalBackground
/-! Absolute splitting of the physical Airy series. The imaginary term i/b
must be removed before estimating the real part of the background. -/
namespace CubicTheta.Physical
open Complex Real Set MeasureTheory Filter
open scoped FourierTransform
noncomputable section

private theorem re_k_pos : 0 < k.re := by unfold k; simp

/-- Subtracting the exactly imaginary leading mode buys three powers of b. -/
theorem background_bound {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    |(I*k*J t (-k*b)).re| ≤ ‖I*k‖ * (t * (1/(k.re*b))^4 * 6) := by
  let a := k.re*b
  have ha : 0 < a := mul_pos re_k_pos hb
  let f (x : ℝ) := Complex.exp ((-k*b)*x)
  let e (x : ℝ) := Real.exp (-t*x^3)
  have neg : (-k*b).re = -a := by simp [a]
  have fInt : IntegrableOn f (Ioi (0:ℝ)) := integrableOn_exp_mul_complex_Ioi (neg ▸ neg_lt_zero.mpr ha) 0
  have normf (x : ℝ) : ‖f x‖ = Real.exp (-(a*x)) := by simp [f,Complex.norm_exp,a]
  have esmall (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : e x ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ht (pow_pos hx 3)])
  have prodInt : IntegrableOn (fun x : ℝ ↦ f x*(e x:ℂ)) (Ioi 0) := by
    apply fInt.norm.mono'
    · exact (by unfold f e; fun_prop : Continuous (fun x : ℝ ↦ f x*(e x:ℂ))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simpa [norm_mul,abs_of_pos (show 0 < e x from Real.exp_pos _)] using
      mul_le_of_le_one_right (norm_nonneg (f x)) (esmall x hx)
  have js : J t (-k*b) = ∫ x in Ioi (0:ℝ), f x*(e x:ℂ) := by
    unfold J; apply setIntegral_congr_fun measurableSet_Ioi; intro x _
    simp only [f,e,Complex.ofReal_exp,← Complex.exp_add]; congr 1; push_cast; ring
  have fi : (∫ x in Ioi (0:ℝ), f x) = 1/(k*b) := by
    rw [show (∫ x in Ioi (0:ℝ), f x) = _ from integral_exp_mul_complex_Ioi
      (a := -k*b) (neg ▸ neg_lt_zero.mpr ha) 0]
    simp
  have kn : k ≠ 0 := fun he ↦ by simpa [he] using re_k_pos
  have bn : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have cancel : (I*k*(1/(k*b))).re = 0 := by
    rw [show I*k*(1/(k*b))=I/b by field_simp]; simp
  have moment : (∫ x in Ioi (0:ℝ), x^3*Real.exp (-(a*x))) = (1/a)^4 * 6 := by
    simpa [show (4:ℝ)-1=3 by norm_num,Real.Gamma_nat_eq_factorial,show Nat.factorial 3=6 by decide] using
      integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (by norm_num) ha
  have mint : IntegrableOn (fun x : ℝ ↦ x^3*Real.exp (-(a*x))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [moment]; positivity)
  have estimate : ‖J t (-k*b)-1/(k*b)‖ ≤ t*(1/a)^4*6 := by
    rw [js,← fi,← integral_sub prodInt fInt]
    have h := norm_integral_le_of_norm_le (mint.const_mul t) (f := fun x ↦ f x*(e x:ℂ)-f x) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      rw [← mul_sub_one,norm_mul,normf,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (esmall x hx))]
      have hlin := Real.add_one_le_exp (-t*x^3)
      change _ ≤ t*(x^3*Real.exp (-(a*x)))
      dsimp only [e]
      nlinarith [mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-(a*x))).le])
    simpa [integral_const_mul,moment,mul_assoc] using h
  rw [← sub_zero (I*k*J t (-k*b)).re,← cancel,← sub_re,← mul_sub]
  exact (abs_re_le_norm _).trans ((norm_mul ..).le.trans (mul_le_mul_of_nonneg_left estimate (norm_nonneg _)))

def backgroundMode (t b : ℝ) : ℂ := ((2*(I*k*J t (-k*b)).re : ℝ) : ℂ)
def airyMode (α b : ℝ) : ℂ := ((2*((2*Real.pi*h/α)*airyContour (h*b/α)).re : ℝ) : ℂ)

theorem background_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ+ ↦ backgroundMode t (2*Real.pi*m)) := by
  let C := 2*‖I*k‖*t*6/(k.re*(2*Real.pi))^4
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1<4)).subtype (fun n ↦ 0<n)
  apply Summable.of_norm_bounded (h.mul_left C)
  intro m
  have pos : 0 < (m:ℝ) := by exact_mod_cast m.property
  have bound := background_bound ht (mul_pos (mul_pos two_pos Real.pi_pos) pos)
  unfold backgroundMode
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  change _ = C*((m:ℝ)^4)⁻¹
  dsimp [C]; ring

theorem split_mode {α t : ℝ} (ht : 0 < t) (ha : 0 < α) (cube : α^3=3*t) (w : ℝ) :
    𝓕 (profile t) w = backgroundMode t (2*Real.pi*w)+airyMode α (2*Real.pi*w) := by
  rw [fourier_mode ht ha cube]
  simp [physicalMode,backgroundMode,airyMode,mul_add]

theorem airy_summable {α t : ℝ} (ht : 0 < t) (ha : 0 < α) (cube : α^3=3*t) :
    Summable (fun m : ℕ+ ↦ airyMode α (2*Real.pi*m)) := by
  have hf : Summable (fun n : ℤ ↦ 𝓕 (profile t) n) := summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((fourier_decay ht).comp_tendsto Int.tendsto_coe_cofinite)
  have nat := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have pos : Summable (fun m : ℕ+ ↦ 𝓕 (profile t) m) := by
    simpa [Function.comp_def] using! nat.subtype (fun n ↦ 0<n)
  apply (pos.sub (background_summable ht)).congr
  intro m
  simp [split_mode ht ha cube]

/-- The original cube series, the gamma pole and the two separately summable
real corrections. The background is given by its absolutely convergent rotated
cubic integrals. -/
theorem cubeSeries_airy_split {α t : ℝ} (ht : 0 < t) (ha : 0 < α) (cube : α^3=3*t) :
    (∑' n : ℕ, (Real.exp (-t*(n:ℝ)^3) : ℂ)) =
    1/2 + ((t^(-(1:ℝ)/3)*Real.Gamma (4/3) : ℝ):ℂ) +
    (∑' m : ℕ+, backgroundMode t (2*Real.pi*m)) +
    ∑' m : ℕ+, airyMode α (2*Real.pi*m) := by
  rw [cubeSeries_airy ht ha cube,zero_mode ht,add_assoc (_ + _),
    ← (background_summable ht).tsum_add (airy_summable ht ha cube)]
  congr 1
  apply tsum_congr
  intro m
  exact (fourier_mode ht ha cube m).symm.trans (split_mode ht ha cube m)


end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalBackground

section Helminen_PakStokes_BackgroundInverse
/-! The inverse cubic phase on the physical background contour. An explicit
real parameter gives existence on the whole positive ray. Factorization of
differences singles out the root and excludes critical points in its sector. -/
namespace CubicTheta.Physical.BackgroundInverse
open Complex Set Filter
open scoped Topology
noncomputable section

def phase (b : ℝ) (y : ℂ) := y^3 + k*b*y

/-- Closed sector from angle -π/6 to zero. -/
def Wedge (y : ℂ) := 0 ≤ y.re ∧ y.im ≤ 0 ∧ -y.im ≤ y.re / Real.sqrt 3

private theorem sqrt3 : 0 < Real.sqrt 3 := by positivity

private theorem wedge_prod {x y : ℂ} (hx : Wedge x) (hy : Wedge y) : 0 ≤ (x*y).re := by
  have h1 : 1 ≤ Real.sqrt 3 := by norm_num
  have lower (z : ℂ) (hz : Wedge z) : -z.im ≤ z.re :=
    hz.2.2.trans (div_le_self hz.1 h1)
  have hh := mul_le_mul (lower x hx) (lower y hy) (neg_nonneg.mpr hy.2.1) hx.1
  simpa [Complex.mul_re] using sub_nonneg.mpr (show x.im*y.im ≤ x.re*y.re by simpa using hh)

private theorem linear_pos {b : ℝ} (hb : 0<b) : 0 < (k*b).re := by simp [k]; positivity

theorem phase_injective {b : ℝ} (hb : 0<b) {x y : ℂ} (hx : Wedge x) (hy : Wedge y)
    (eqn : phase b x = phase b y) : x = y := by
  have pos : 0 < (x*x + x*y + y*y + k*b).re := by
    simp only [add_re]; linarith [wedge_prod hx hx,wedge_prod hx hy,wedge_prod hy hy,linear_pos hb]
  have factor : (x-y)*(x*x+x*y+y*y+k*b) = 0 := by
    unfold phase at eqn; linear_combination eqn
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (fun h ↦ by simp [h] at pos))

theorem phase_regular {b : ℝ} (hb : 0<b) {y : ℂ} (hy : Wedge y) :
    0 < (3*y^2 + k*b).re := by
  rw [pow_two]; simp only [add_re,mul_re (3:ℂ),re_ofNat,im_ofNat,zero_mul,sub_zero]
  linarith [wedge_prod hy hy,linear_pos hb]

private def slope (u : ℝ) := 1 / (Real.sqrt 3*(1+u^2))
private def abscissa (b u : ℝ) := u * Real.sqrt ((k.re*b)/(3-(slope u)^2))
def curve (b u : ℝ) : ℂ := ⟨abscissa b u, -abscissa b u*slope u⟩

private theorem slope_bounds (u : ℝ) : 0 ≤ slope u ∧ slope u ≤ 1/Real.sqrt 3 := by
  have H : Real.sqrt 3 ≤ Real.sqrt 3*(1+u^2) := by nlinarith [mul_nonneg sqrt3.le (sq_nonneg u)]
  exact ⟨by unfold slope; positivity,one_div_le_one_div_of_le sqrt3 H⟩

private theorem denom_pos (u : ℝ) : 0 < 3-(slope u)^2 := by
  have h := slope_bounds u
  have h' := h.2.trans (show 1/Real.sqrt 3 ≤ 1 by apply (div_le_iff₀ sqrt3).mpr; norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg h.1 zero_le_one)]

theorem curve_wedge {b u : ℝ} (hu : 0≤u) : Wedge (curve b u) := by
  have hs : 0 ≤ abscissa b u := mul_nonneg hu (Real.sqrt_nonneg _)
  refine ⟨hs,?_,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (slope_bounds u).1
  · change -(-abscissa b u*slope u) ≤ abscissa b u/Real.sqrt 3
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (slope_bounds u).2 hs

private theorem curve_sq {b : ℝ} (hb : 0<b) (u : ℝ) :
    (abscissa b u)^2*(3-(slope u)^2) = u^2*(k.re*b) := by
  have ha : 0 ≤ k.re*b := by unfold k; positivity
  rw [abscissa,mul_pow,Real.sq_sqrt (div_nonneg ha (denom_pos u).le)]
  field_simp [(denom_pos u).ne']

theorem phase_curve_real {b : ℝ} (hb : 0<b) (u : ℝ) : (phase b (curve b u)).im = 0 := by
  have ht : k.re*(1+u^2)*slope u = k.im := by
    unfold k slope; dsimp; field_simp [sqrt3.ne']
  have eqn := curve_sq hb u
  simp only [phase,pow_succ,pow_zero,one_mul,Complex.add_im,Complex.mul_im,Complex.mul_re,curve,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add]
  linear_combination -(abscissa b u*slope u)*eqn - b*abscissa b u*ht

private theorem curve_lower {b u : ℝ} (hb : 0<b) (hu : 0≤u) :
    u*(Real.sqrt (k.re*b/3)*(k.re*b)) ≤ (phase b (curve b u)).re := by
  let s := abscissa b u
  let t := slope u
  have hs : 0 ≤ s := mul_nonneg hu (Real.sqrt_nonneg _)
  have ht := slope_bounds u
  have unit : t^2 ≤ (1/Real.sqrt 3)^2 := pow_le_pow_left₀ ht.1 ht.2 2
  have sr := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have tsmall : 0 ≤ 1-3*t^2 := by rw [div_pow,one_pow,sr] at unit; linarith
  have ha : 0 ≤ k.re*b := by unfold k; positivity
  have bound : u*Real.sqrt (k.re*b/3) ≤ s := by
    apply mul_le_mul_of_nonneg_left _ hu
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left ha (denom_pos u) (sub_le_self _ (sq_nonneg _))
  have posIm : 0 ≤ k.im*b := by unfold k; positivity
  have h := mul_le_mul_of_nonneg_right bound ha
  change _ ≤ ((⟨s,-s*t⟩:ℂ)^3 + k*b*(⟨s,-s*t⟩ : ℂ)).re
  simp only [pow_succ,pow_zero,one_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,
    mul_zero,sub_zero,zero_add]
  nlinarith [mul_nonneg (pow_nonneg hs 3) tsmall,mul_nonneg (mul_nonneg posIm hs) ht.1]

/-- Every nonnegative real v has exactly one inverse in the closed sector. -/
theorem existsUnique_root {b v : ℝ} (hb : 0<b) (hv : 0≤v) :
    ∃! y : ℂ, Wedge y ∧ phase b y = v := by
  let c := Real.sqrt (k.re*b/3)*(k.re*b)
  have hc : 0<c := by dsimp [c,k]; positivity
  let f (u : ℝ) := (phase b (curve b u)).re
  have cts : Continuous f := by
    unfold f phase curve
    simp only [pow_succ,pow_zero,one_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_add]
    unfold abscissa
    have ct : Continuous slope := by unfold slope; fun_prop (disch := intro x; positivity)
    fun_prop (disch := exact fun x ↦ (denom_pos x).ne')
  have h₀ : f 0 = 0 := by
    have z : curve b 0 = 0 := by apply Complex.ext <;> simp [curve,abscissa]
    simp [f,z,phase]
  have hU := curve_lower hb (div_nonneg hv hc.le)
  change v/c*c ≤ f (v/c) at hU
  rw [div_mul_cancel₀ _ hc.ne'] at hU
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (div_nonneg hv hc.le) cts.continuousOn
    (show v ∈ Icc (f 0) (f (v/c)) from ⟨h₀.trans_le hv,hU⟩)
  have root : phase b (curve b u) = v := Complex.ext he (phase_curve_real hb u)
  exact ⟨curve b u,⟨curve_wedge hu.1,root⟩,fun y hy ↦ phase_injective hb hy.1 (curve_wedge hu.1) (hy.2.trans root.symm)⟩

/-- Quantitative inverse estimate, uniform all the way to the origin. -/
theorem phase_distance {b : ℝ} {x y : ℂ} (hx : Wedge x) (hy : Wedge y) :
    ‖x-y‖*(k.re*b) ≤ ‖phase b x - phase b y‖ := by
  have fac : phase b x - phase b y = (x-y)*(x*x+x*y+y*y+k*b) := by unfold phase; ring
  rw [fac,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.add_re,Complex.mul_re k,ofReal_re,ofReal_im,mul_zero,sub_zero]
  linarith [wedge_prod hx hx,wedge_prod hx hy,wedge_prod hy hy]

/-- Along the inverse branch the subtracted kernel is quadratically small
in v, uniformly summable over the Fourier frequencies b = 2πn. -/
theorem subtracted_kernel_bound {b v : ℝ} (hb : 0<b) (hv : 0≤v) {y : ℂ}
    (hy : Wedge y) (eqn : phase b y = v) :
    ‖I*k/(3*y^2+k*b)-I/b‖ ≤ 3*v^2/(k.re^3*b^4) := by
  let D : ℂ := 3*y^2+k*b
  have hp : 0 < k.re*b := by unfold k; positivity
  have hD : k.re*b ≤ ‖D‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [D,pow_two,add_re,mul_re (3:ℂ),re_ofNat,im_ofNat,zero_mul,sub_zero,
      mul_re k,ofReal_re,ofReal_im,mul_zero]
    linarith [wedge_prod hy hy]
  have nz : D ≠ 0 := norm_pos_iff.mp (hp.trans_le hD)
  have bn : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have h := phase_distance (b := b) hy (show Wedge 0 by simp [Wedge])
  rw [eqn,show phase b 0=0 by simp [phase],sub_zero,sub_zero,norm_real,Real.norm_eq_abs,abs_of_nonneg hv] at h
  have yBound := (le_div_iff₀ hp).mpr h
  change ‖I*k/D-I/b‖ ≤ _
  have diff : I*k/D-I/b = -(3*I*y^2)/((b:ℂ)*D) := by field_simp [nz,bn]; unfold D; ring
  rw [diff]; simp only [norm_div,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hb,
    norm_pow,norm_I,norm_ofNat,mul_one]
  calc 3*‖y‖^2/(b*‖D‖) ≤ 3*(v/(k.re*b))^2/(b*(k.re*b)) :=
         div_le_div₀ (by positivity) (by gcongr) (mul_pos hb hp) (mul_le_mul_of_nonneg_left hD hb.le)
       _ = _ := by ring


private def posRoot {b : ℝ} (hb : 0<b) (x : ℝ) :=
  (existsUnique_root hb (le_max_right x 0)).exists.choose

private theorem posRoot_spec {b : ℝ} (hb : 0<b) (x : ℝ) :
    Wedge (posRoot hb x) ∧ phase b (posRoot hb x) = (max x 0:ℝ) :=
  (existsUnique_root hb (le_max_right x 0)).exists.choose_spec

private theorem posRoot_inactive {b x : ℝ} (hb : 0<b) (hx : x≤0) : posRoot hb x = 0 := by
  apply phase_injective hb (posRoot_spec hb x).1 (by simp [Wedge])
  rw [(posRoot_spec hb x).2,max_eq_right hx]; simp [phase]

private theorem posRoot_continuous {b : ℝ} (hb : 0<b) : Continuous (posRoot hb) := by
  have hp : 0<k.re*b := by unfold k; positivity
  apply LipschitzWith.continuous (K := ⟨(k.re*b)⁻¹,inv_nonneg.mpr hp.le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := phase_distance (b := b) (posRoot_spec hb x).1 (posRoot_spec hb y).1
  rw [(posRoot_spec hb x).2,(posRoot_spec hb y).2,← ofReal_sub,norm_real,Real.norm_eq_abs] at h
  rw [dist_eq_norm,Real.dist_eq]
  change _ ≤ (k.re*b)⁻¹*_
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).mpr (h.trans (abs_max_sub_max_le_abs _ _ _))

/-- Odd extension makes analyticity at the endpoint a two-sided statement. -/
def inverse {b : ℝ} (hb : 0<b) (v : ℝ) := posRoot hb v - posRoot hb (-v)

theorem inverse_spec {b : ℝ} (hb : 0<b) (v : ℝ) : phase b (inverse hb v) = v := by
  by_cases h : 0≤v
  · simpa [inverse,posRoot_inactive hb (neg_nonpos.mpr h),max_eq_left h] using (posRoot_spec hb v).2
  · have h' := (posRoot_spec hb (-v)).2
    rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))] at h'
    rw [inverse,posRoot_inactive hb (le_of_not_ge h),zero_sub,phase]
    unfold phase at h'; push_cast at h'; linear_combination -h'

theorem inverse_wedge {b v : ℝ} (hb : 0<b) (hv : 0≤v) : Wedge (inverse hb v) := by
  simpa [inverse,posRoot_inactive hb (neg_nonpos.mpr hv)] using (posRoot_spec hb v).1

theorem inverse_analytic {b : ℝ} (hb : 0<b) : AnalyticOnNhd ℝ (inverse hb) (Ici 0) := by
  intro v hv
  let y := inverse hb v
  have poly : AnalyticAt ℂ (phase b) y := by unfold phase; fun_prop
  have d : HasDerivAt (phase b) (3*y^2+k*b) y := by
    simpa [phase,Pi.add_def] using! ((hasDerivAt_pow 3 y).add ((hasDerivAt_id y).const_mul (k*(b:ℂ))))
  have dn : deriv (phase b) y ≠ 0 := by
    rw [d.deriv]; exact fun h ↦ by have hp := phase_regular hb (inverse_wedge hb hv); simp_all [y]
  have h := poly.analyticAt_localInverse dn
  rw [show phase b y = v from inverse_spec hb v] at h
  have localEq := poly.hasStrictDerivAt.eventually_left_inverse dn
  have cont : Continuous (inverse hb) :=
    (posRoot_continuous hb).sub ((posRoot_continuous hb).comp continuous_neg)
  have realAnalytic := h.restrictScalars.comp (Complex.ofRealCLM.analyticAt v)
  apply realAnalytic.congr
  filter_upwards [cont.continuousAt.preimage_mem_nhds localEq] with u hu
  change poly.hasStrictDerivAt.localInverse (phase b) (deriv (phase b) y) y dn (phase b (inverse hb u)) = inverse hb u at hu
  rw [inverse_spec] at hu
  exact hu


def jacobian {b : ℝ} (hb : 0<b) (v : ℝ) : ℂ := (3*(inverse hb v)^2+k*b)⁻¹

theorem inverse_derivative {b v : ℝ} (hb : 0<b) (hv : 0≤v) :
    HasDerivAt (inverse hb) (jacobian hb v) v := by
  let y := inverse hb v
  have hd := ((inverse_analytic hb v hv).differentiableAt).hasDerivAt
  have dp : HasDerivAt (phase b) (3*y^2+k*b) y := by
    simpa [phase,Pi.add_def] using! ((hasDerivAt_pow 3 y).add ((hasDerivAt_id y).const_mul (k*(b:ℂ))))
  have comp := dp.scomp v hd
  have eqn : (phase b ∘ inverse hb) = Complex.ofReal := funext (inverse_spec hb)
  rw [eqn] at comp
  have mul := comp.unique (Complex.ofRealCLM.hasDerivAt (x := v))
  change deriv (inverse hb) v * (3*y^2+k*b) = 1 at mul
  have hn : 3*y^2+k*b ≠ 0 := fun h ↦ by have x := phase_regular hb (inverse_wedge hb hv); simp_all [y]
  unfold jacobian; change HasDerivAt _ (3*y^2+k*b)⁻¹ v
  rw [← (mul_eq_one_iff_eq_inv₀ hn).mp mul]
  exact hd


def kernel {b : ℝ} (hb : 0<b) (v : ℝ) : ℂ :=
  ((2*(I*k/(3*(inverse hb v)^2+k*b)-I/b).re:ℝ):ℂ)

theorem kernel_bound {b v : ℝ} (hb : 0<b) (hv : 0≤v) :
    ‖kernel hb v‖ ≤ 6*v^2/(k.re^3*b^4) := by
  have h := subtracted_kernel_bound hb hv (inverse_wedge hb hv) (inverse_spec hb v)
  unfold kernel; rw [norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h) zero_le_two).trans_eq (by ring)

theorem kernel_analytic {b : ℝ} (hb : 0<b) : AnalyticOnNhd ℝ (kernel hb) (Ici 0) := by
  intro v hv
  have hy := inverse_analytic hb v hv
  have den : 3*(inverse hb v)^2+k*b ≠ 0 := by
    intro h
    have hp := phase_regular hb (inverse_wedge hb hv)
    simp [h] at hp
  have rat := (analyticAt_const (v := I*k) (𝕜 := ℝ) (x := v)).div
    (((analyticAt_const.mul (hy.pow 2))).add analyticAt_const) den
  have h := Complex.reCLM.analyticAt _ |>.comp (rat.sub (analyticAt_const (v := I/(b:ℂ))))
  exact (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_const (v := (2:ℝ))).mul h)


end
end CubicTheta.Physical.BackgroundInverse
end Helminen_PakStokes_BackgroundInverse

section Helminen_Laplace
/-! A leading-term Watson lemma for a normalized Laplace transform on a ray.
The kernel is complex valued, and may have exponential growth at infinity. -/
namespace CubicTheta
open Set Real Filter MeasureTheory
open scoped Topology
noncomputable section

def raySum (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), exp (-u) • F (u / x)

private theorem moment (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), u^n * exp (-(r*u)) =
      (1/r)^((n:ℝ)+1) * n.factorial := by
  simpa [Gamma_nat_eq_factorial] using
    (integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hr)

/-- A local factorization and global exponential bound give a global bound
retaining the zero of order n. -/
private theorem factored_bound {F g : ℝ → ℂ} {n : ℕ} {C D : ℝ} (hD : 0 ≤ D)
    (growth : ∀ u > 0, ‖F u‖ ≤ C * exp (D*u)) (hg : ContinuousAt g 0)
    (fac : ∀ᶠ u in 𝓝 0, F u = u^n • g u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u > 0, ‖F u‖ ≤ u^n * (M * exp (D*u)) := by
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp
    (fac.and (hg.norm.eventually (gt_mem_nhds (show ‖g 0‖ < ‖g 0‖+1 by linarith))))
  let M := max (‖g 0‖+1) (C/δ^n)
  have hM : 0 ≤ M := le_trans (by positivity : 0 ≤ ‖g 0‖+1) (le_max_left ..)
  refine ⟨M,hM, fun u hu ↦ ?_⟩
  have he : 1 ≤ exp (D*u) := Real.one_le_exp (mul_nonneg hD hu.le)
  by_cases h : u < δ
  · obtain ⟨hfu,hgu⟩ := hlocal (y := u) (by simpa [Real.dist_eq, abs_of_pos hu] using h)
    rw [hfu, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hu _)]
    exact mul_le_mul_of_nonneg_left
      (hgu.le.trans ((le_max_left ..).trans (le_mul_of_one_le_right hM he))) (pow_nonneg hu.le _)
  · have hscale : C ≤ M * u^n := calc
          C ≤ M * δ^n := (div_le_iff₀ (pow_pos hδ n)).mp (le_max_right ..)
          _ ≤ M * u^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (le_of_not_gt h) _) hM
    exact (growth u hu).trans (by
      calc C * exp (D*u) ≤ (M*u^n) * exp (D*u) := mul_le_mul_of_nonneg_right hscale (exp_pos _).le
           _ = _ := by ring)

/-- If F(u) starts with u^n g(0), then the first term of its ray sum is n! g(0)/x^n. -/
theorem raySum_leading {F g : ℝ → ℂ} {n : ℕ} {C D : ℝ}
    (cont : ContinuousOn F (Ioi 0)) (hD : 0 ≤ D)
    (growth : ∀ u > 0, ‖F u‖ ≤ C * exp (D*u))
    (hg : ContinuousAt g 0) (fac : ∀ᶠ u in 𝓝 0, F u = u^n • g u) :
    Tendsto (fun x : ℝ ↦ x^n • raySum F x) atTop (𝓝 ((n.factorial : ℝ) • g 0)) := by
  obtain ⟨M,hM,hmajor⟩ := factored_bound hD growth hg fac
  let integrand (x u : ℝ) : ℂ := (x^n * exp (-u)) • F (u/x)
  let bound (u : ℝ) := M * (u^n * exp (-((1/2:ℝ)*u)))
  have hmoment := moment n (r := 1/2) (by norm_num)
  have hi : IntegrableOn (fun u : ℝ ↦ u^n * exp (-((1/2:ℝ)*u))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [hmoment]; positivity)
  have hmeas : ∀ᶠ x : ℝ in atTop, AEStronglyMeasurable (integrand x) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact ((by fun_prop : Continuous (fun u : ℝ ↦ x^n * exp (-u))).continuousOn.smul
      (cont.comp (continuous_id.div_const x).continuousOn (fun _ hu ↦ div_pos hu hx))).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖integrand x u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*D)] with x hx hxD
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    change 0 < u at hu
    have hxpow := pow_pos hx n
    have cancel : x^n * (u/x)^n = u^n := by rw [← mul_pow]; congr 1; field_simp
    have hexp : exp (-u) * exp (D*(u/x)) ≤ exp (-((1/2:ℝ)*u)) := by
      rw [← exp_add, exp_le_exp]
      have hz : D*(u/x) ≤ u/2 := by
        rw [← mul_div_assoc, div_le_iff₀ hx]; nlinarith [mul_le_mul_of_nonneg_right hxD hu.le]
      linarith
    calc ‖integrand x u‖ = (x^n * exp (-u)) * ‖F (u/x)‖ := by
           change ‖(x^n * exp (-u)) • F (u/x)‖ = _
           rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hxpow (exp_pos _))]
         _ ≤ _ := mul_le_mul_of_nonneg_left (hmajor _ (div_pos hu hx)) (mul_pos hxpow (exp_pos _)).le
         _ = M * (u^n * (exp (-u) * exp (D*(u/x)))) := by
           rw [← cancel]; ring
         _ ≤ bound u := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (pow_nonneg hu.le _)) hM
  have hpoint (u : ℝ) : Tendsto (fun x ↦ integrand x u) atTop
      (𝓝 ((u^n * exp (-u)) • g 0)) := by
    have hux : Tendsto (fun x : ℝ ↦ u/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    apply ((hg.tendsto.comp hux).const_smul (u^n * exp (-u))).congr'
    filter_upwards [hux.eventually fac, eventually_gt_atTop (0:ℝ)] with x he hx
    change (u^n * exp (-u)) • g (u/x) = (x^n * exp (-u)) • F (u/x)
    rw [he, smul_smul, div_pow]
    congr 1
    field_simp
  have h := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound
    (hi.const_mul M) (ae_of_all _ hpoint)
  have hres : ∫ u in Ioi (0:ℝ), (u^n * exp (-u)) • g 0 = (n.factorial : ℝ) • g 0 := by
    rw [integral_smul_const]
    congr 1
    simpa using moment n (r := 1) zero_lt_one
  rw [hres] at h
  apply h.congr
  intro x
  simp only [integrand, ← smul_smul, integral_smul, raySum]

/-- An analytic kernel of exponential growth has either identically zero ray sum
on the positive ray or a first nonzero power-normalized limit. -/
theorem raySum_dichotomy {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ici 0))
    {C D : ℝ} (hD : 0 ≤ D) (growth : ∀ u > 0, ‖F u‖ ≤ C * exp (D*u)) :
    (∀ x > 0, raySum F x = 0) ∨ ∃ (n : ℕ) (z : ℂ), z ≠ 0 ∧
      Tendsto (fun x : ℝ ↦ x^n • raySum F x) atTop (𝓝 z) := by
  by_cases hz : ∀ᶠ u in 𝓝 (0 : ℝ), F u = 0
  · left
    have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ici (show (0:ℝ) ∈ Ici 0 by simp) hz
    intro x hx
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    simp [hall (div_pos hu hx).le]
  · right
    obtain ⟨n,g,hg,hg0,fac⟩ := (hF 0 (by simp)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    refine ⟨n,_, smul_ne_zero (by positivity : (n.factorial:ℝ) ≠ 0) hg0, ?_⟩
    exact raySum_leading (hF.continuousOn.mono Ioi_subset_Ici_self) hD growth hg.continuousAt
      (by simpa using fac)
end
end CubicTheta
end Helminen_Laplace

section Helminen_LaplaceProduct
/-! Multiplication of normalized Laplace transforms requires one power of x.
Using the primitive convolution avoids differentiating an endpoint singularity. -/
namespace CubicTheta
open Real MeasureTheory Set
noncomputable section

def borelProduct (F G : ℝ → ℂ) (v : ℝ) := ∫ t in 0..v, F t * G (v-t)

def weighted (x : ℝ) (F : ℝ → ℂ) (u : ℝ) := exp (-(x*u)) • F u

theorem raySum_eq_weighted (F : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    raySum F x = x • ∫ u in Ioi (0:ℝ), weighted x F u := by
  have h := integral_comp_mul_left_Ioi' (fun v : ℝ ↦ exp (-v) • F (v/x)) 0 hx
  simpa only [mul_zero, mul_div_cancel_left₀ _ hx.ne', raySum, weighted] using h.symm

theorem raySum_product (F G : ℝ → ℂ) {x : ℝ} (hx : 0 < x)
    (hF : IntegrableOn (weighted x F) (Ioi 0))
    (hG : IntegrableOn (weighted x G) (Ioi 0)) :
    raySum F x * raySum G x = x • raySum (borelProduct F G) x := by
  have h := integral_posConvolution hF hG (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  have inner (v : ℝ) : (∫ t in 0..v, weighted x F t * weighted x G (v-t)) =
      weighted x (borelProduct F G) v := by
    unfold weighted borelProduct
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    have he : exp (-(x*v)) = exp (-(x*t)) * exp (-(x*(v-t))) := by
      rw [← exp_add]; congr 1; ring
    change ((exp (-(x*t)) : ℂ) * F t) * ((exp (-(x*(v-t))) : ℂ) * G (v-t)) =
      (exp (-(x*v)) : ℂ) * (F t * G (v-t))
    rw [he, Complex.ofReal_mul]; ring
  simp_rw [inner] at h
  rw [raySum_eq_weighted F hx, raySum_eq_weighted G hx, raySum_eq_weighted _ hx,
    smul_mul_assoc, mul_smul_comm, ← h]

/-- A one-unit increase in exponential type absorbs the length of the convolution interval. -/
theorem borelProduct_bound {F G : ℝ → ℂ} {C E D : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hF : ∀ u ≥ 0, ‖F u‖ ≤ C * exp (D*u)) (hG : ∀ u ≥ 0, ‖G u‖ ≤ E * exp (D*u))
    {v : ℝ} (hv : 0 ≤ v) : ‖borelProduct F G v‖ ≤ C * E * exp ((D+1)*v) := by
  have hle (u : ℝ) (hu : u ∈ uIoc 0 v) : ‖F u * G (v-u)‖ ≤ C*E*exp (D*v) := by
    rw [uIoc_of_le hv] at hu
    rw [norm_mul]
    calc _ ≤ (C*exp (D*u))*(E*exp (D*(v-u))) :=
           mul_le_mul (hF u hu.1.le) (hG _ (sub_nonneg.mpr hu.2)) (norm_nonneg _) (by positivity)
         _ = C*E*(exp (D*u)*exp (D*(v-u))) := by ring
         _ = _ := by rw [← exp_add]; congr 2; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [sub_zero,abs_of_nonneg hv] at h
  apply h.trans
  rw [add_mul, one_mul, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans (by linarith : v ≤ v+1) (add_one_le_exp v)) (by positivity)

end
end CubicTheta
end Helminen_LaplaceProduct

section Helminen_PakStokes_BackgroundContour
/-! Exact straightening of the physical background contour at positive
inverse square-root temperature. Remote vertical connectors are exponentially small. -/
namespace CubicTheta.Physical.BackgroundInverse
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def weight (p b : ℝ) (y : ℂ) := Complex.exp (-(p:ℂ)*phase b y)

private theorem weight_entire (p b : ℝ) : Differentiable ℂ (weight p b) := by
  unfold weight phase; fun_prop

private theorem jac_cont {b : ℝ} (hb : 0<b) : ContinuousOn (jacobian hb) (Ici 0) := by
  have c := (inverse_analytic hb).continuousOn
  unfold jacobian
  apply ContinuousOn.inv₀ ((continuousOn_const.mul (c.pow 2)).add continuousOn_const)
  intro x hx h
  have pos := phase_regular hb (inverse_wedge hb hx)
  change 3*(inverse hb x)^2+k*b=0 at h
  simp [h] at pos

private theorem vertical_bound {p b : ℝ} (hp : 0<p) (hb : 0<b) {y : ℂ} (hy : Wedge y)
    {w : ℝ} (hw : w ∈ Icc y.im 0) :
    ‖weight p b (y.re+w*I)‖ ≤ Real.exp (-(p*(k.re*b))*y.re) := by
  have ht : 0 ≤ -w := neg_nonneg.mpr hw.2
  have sq := pow_le_pow_left₀ ht ((neg_le_neg hw.1).trans hy.2.2) 2
  have sr := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  rw [div_pow,sr] at sq
  have cubic : 0 ≤ y.re*(y.re^2-3*w^2) := mul_nonneg hy.1 (by nlinarith)
  have linear : 0 ≤ k.im*b*(-w) := mul_nonneg (by unfold k; positivity) ht
  have lower : k.re*b*y.re ≤ (phase b (y.re+w*I)).re := by
    simp [phase,pow_succ,Complex.mul_re,Complex.mul_im]
    linarith
  simp only [weight,norm_exp,Complex.mul_re,neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,
    zero_mul,sub_zero,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left lower hp.le]

private theorem inverse_zero {b : ℝ} (hb : 0<b) : inverse hb 0 = 0 := by
  apply phase_injective hb (inverse_wedge hb le_rfl) (by simp [Wedge])
  rw [inverse_spec]; simp [phase]

/-- Finite deformation with the connector error exposed at its exact endpoint. -/
theorem truncation_error {p b V : ℝ} (hp : 0<p) (hb : 0<b) (hV : 0≤V) :
    let y := inverse hb V
    ‖(∫ r in (0:ℝ)..y.re, weight p b r) -
      (∫ v in (0:ℝ)..V, jacobian hb v * Complex.exp (-(p:ℂ)*v))‖ ≤
      (-y.im)*Real.exp (-(p*(k.re*b))*y.re) := by
  let y := inverse hb V
  have hy := inverse_wedge hb hV
  obtain ⟨G,hG⟩ := (weight_entire p b).isExactOn_univ
  have hg w := hG w (Set.mem_univ w)
  have realPath : (∫ r in (0:ℝ)..y.re, weight p b r) = G (y.re:ℂ)-G 0 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ G r)
      (a := 0) (b := y.re) (f' := fun r : ℝ ↦ weight p b r) (fun r _ ↦ by
        simpa [Function.comp_def] using! (hg (r:ℂ)).scomp r (Complex.ofRealCLM.hasDerivAt (x := r)))
      (((weight_entire p b).continuous.comp Complex.continuous_ofReal).intervalIntegrable ..)
  have curved : (∫ v in (0:ℝ)..V, jacobian hb v * Complex.exp (-(p:ℂ)*v)) = G y-G 0 := by
    rw [← inverse_zero hb]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G ∘ inverse hb)
    · intro v hv
      rw [uIcc_of_le hV] at hv
      simpa only [weight,inverse_spec,smul_eq_mul] using! (hg (inverse hb v)).scomp v (inverse_derivative hb hv.1)
    · exact (((jac_cont hb).mono (Icc_subset_Ici_self : Icc 0 V ⊆ Ici 0)).mul
        (by fun_prop : Continuous (fun v : ℝ ↦ Complex.exp (-(p:ℂ)*v))).continuousOn).intervalIntegrable_of_Icc hV
  have edge : (∫ w : ℝ in y.im..0, I * weight p b (y.re+w*I)) = G y.re-G y := by
    have path (w : ℝ) : HasDerivAt (fun w : ℝ ↦ G (y.re+w*I)) (I*weight p b (y.re+w*I)) w := by
      have h : HasDerivAt (fun t : ℝ ↦ (y.re:ℂ)+t*I) I w := by
        simpa using! ((Complex.ofRealCLM.hasDerivAt (x := w)).mul_const I).const_add (y.re:ℂ)
      simpa [Function.comp_def,smul_eq_mul] using! (hg ((y.re:ℂ)+w*I)).scomp w h
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w : ℝ ↦ G (y.re+w*I))
      (f' := fun w : ℝ ↦ I*weight p b (y.re+w*I)) (a := y.im) (b := 0)
      (fun w _ ↦ path w) ((continuous_const.mul ((weight_entire p b).continuous.comp (by fun_prop))).intervalIntegrable ..)
    simpa using he
  change ‖_ - _‖ ≤ _
  rw [realPath,curved,sub_sub_sub_cancel_right,← edge]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a := y.im) (b := 0)
    (f := fun w : ℝ ↦ I*weight p b (y.re+w*I)) (C := Real.exp (-(p*(k.re*b))*y.re)) (by
      intro w hw
      rw [uIoc_of_le hy.2.1] at hw
      simpa [norm_mul] using vertical_bound hp hb hy (Set.Ioc_subset_Icc_self hw))
  have hneg : y.im ≤ 0 := hy.2.1
  simpa only [zero_sub,abs_neg,abs_of_nonpos hneg,mul_comm (Real.exp _) _] using! est

private theorem jac_integrable {p b : ℝ} (hp : 0<p) (hb : 0<b) :
    IntegrableOn (fun v : ℝ ↦ jacobian hb v * Complex.exp (-(p:ℂ)*v)) (Ioi 0) := by
  have ha : 0 < k.re*b := by unfold k; positivity
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).const_mul (k.re*b)⁻¹).mono'
  · exact (((jac_cont hb).mono Ioi_subset_Ici_self).mul
      (by fun_prop : Continuous (fun v : ℝ ↦ Complex.exp (-(p:ℂ)*v))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have hw := inverse_wedge hb hv.le
  have d : k.re*b ≤ ‖3*(inverse hb v)^2+k*b‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [pow_two,add_re,mul_re (3:ℂ),re_ofNat,im_ofNat,zero_mul,sub_zero,
      mul_re k,ofReal_re,ofReal_im,mul_zero]
    linarith [wedge_prod hw hw]
  simp only [norm_mul,jacobian,norm_inv,Complex.norm_exp,Complex.mul_re,neg_re,neg_im,
    ofReal_re,ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha d) (Real.exp_pos _).le

/-- The straightened positive ray and the original real contour have exactly
the same improper integral before taking any real parts. -/
theorem straightened_integral {p b : ℝ} (hp : 0<p) (hb : 0<b) :
    (∫ r in Ioi (0:ℝ), weight p b r) =
    ∫ v in Ioi (0:ℝ), jacobian hb v * Complex.exp (-(p:ℂ)*v) := by
  let s := abscissa b
  let V (u : ℝ) := (phase b (curve b u)).re
  have ha : 0 < k.re*b := by unfold k; positivity
  have cc : 0 < Real.sqrt (k.re*b/3) := by positivity
  have sr : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const cc)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left _ hu
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ha.le (denom_pos u) (sub_le_self _ (sq_nonneg _)))
  have vr : Tendsto V atTop atTop := tendsto_atTop_mono' _ ((eventually_ge_atTop (0:ℝ)).mono
    fun u hu ↦ curve_lower hb hu) (tendsto_id.atTop_mul_const (mul_pos cc ha))
  have wl : IntegrableOn (fun r : ℝ ↦ weight p b r) (Ioi 0) := by
    apply (J_integrable hp (-(p:ℂ)*k*b)).congr_fun _ measurableSet_Ioi
    intro r _; dsimp [weight,phase]; apply congrArg Complex.exp; ring
  have left := intervalIntegral_tendsto_integral_Ioi 0 wl sr
  have right := intervalIntegral_tendsto_integral_Ioi 0 (jac_integrable hp hb) vr
  apply sub_eq_zero.mp (tendsto_nhds_unique (left.sub right) ?_)
  apply squeeze_zero_norm' (a := fun u ↦ s u*Real.exp (-(p*(k.re*b))*s u))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    have non : 0 ≤ V u := (mul_nonneg hu (mul_nonneg cc.le ha.le)).trans (curve_lower hb hu)
    have wy := curve_wedge (b := b) hu
    have eqn : inverse hb (V u) = curve b u := by
      apply phase_injective hb (inverse_wedge hb non) wy
      rw [inverse_spec]; exact Complex.ext rfl (phase_curve_real hb u).symm
    have bound := truncation_error hp hb non
    dsimp only at bound
    rw [eqn] at bound
    have small : -(curve b u).im ≤ s u := wy.2.2.trans (div_le_self wy.1 (by norm_num))
    exact bound.trans (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le)
  · simpa [Function.comp_def] using! (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) _ (mul_pos hp ha)).comp sr


private theorem rescale_J {p : ℝ} (hp : 0<p) (b : ℝ) :
    J (1/p^2) (-k*b) = p • ∫ r in Ioi (0:ℝ), weight p b r := by
  let f (r : ℝ) := Complex.exp (-((1/p^2:ℝ):ℂ)*(r:ℂ)^3+(-k*b)*r)
  have eqn (r : ℝ) : f (p*r) = weight p b r := by
    unfold f weight phase; congr 1; push_cast; field_simp [hp.ne']; ring
  have sc := integral_comp_mul_left_Ioi' f 0 hp
  simpa only [mul_zero,eqn,J,f] using! sc.symm

private def projection : ℂ →L[ℝ] ℂ :=
  (2:ℝ) • (Complex.ofRealCLM.comp (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (I*k))))

private theorem projection_apply (z : ℂ) : projection z = ((2*(I*k*z).re:ℝ):ℂ) := by
  simp [projection, Complex.real_smul]

/-- One physical Fourier background mode is precisely the normalized ordinary
Laplace sum of its subtracted analytic inverse-cubic kernel. -/
theorem backgroundMode_eq_raySum {p b : ℝ} (hp : 0<p) (hb : 0<b) :
    backgroundMode (1/p^2) b = raySum (kernel hb) p := by
  let f (v : ℝ) := jacobian hb v * Complex.exp (-(p:ℂ)*v)
  have proj (v : ℝ) : projection (jacobian hb v) = kernel hb v := by
    rw [projection_apply]; simp [kernel,jacobian,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
  have exp_real (v : ℝ) : Complex.exp (-(p:ℂ)*v) = ((Real.exp (-(p*v)):ℝ):ℂ) := by
    rw [ofReal_exp]; push_cast; rw [neg_mul]
  have wy (v : ℝ) : weighted p (kernel hb) v = projection (f v) := by
    unfold weighted f; rw [exp_real,← proj,← map_smul,Complex.real_smul]; congr 1; ring
  unfold backgroundMode
  rw [← projection_apply]
  rw [rescale_J hp,straightened_integral hp hb,map_smul,raySum_eq_weighted _ hp]
  simp only [wy]
  rw [projection.integral_comp_comm (jac_integrable hp hb)]

theorem mode_pos (n : ℕ+) : 0 < 2*Real.pi*(n:ℝ) :=
  mul_pos (mul_pos two_pos Real.pi_pos) (by exact_mod_cast n.property)

def fullKernel (v : ℝ) : ℂ := ∑' n : ℕ+, kernel (mode_pos n) v

def modeBudget (n : ℕ+) := (((n:ℝ)^4)⁻¹)
def kernelConstant := 6/(k.re^3*(2*Real.pi)^4)

private theorem budget_summable : Summable modeBudget := by
  exact (Real.summable_nat_pow_inv.mpr (by decide : 1<4)).subtype (fun n ↦ 0<n)

private theorem mode_bound (n : ℕ+) {v : ℝ} (hv : 0≤v) :
    ‖kernel (mode_pos n) v‖ ≤ modeBudget n * (kernelConstant*v^2) := by
  apply (kernel_bound (mode_pos n) hv).trans_eq
  unfold modeBudget kernelConstant; ring

theorem fullKernel_bound {v : ℝ} (hv : 0≤v) :
    ‖fullKernel v‖ ≤ (∑' n, modeBudget n) * (kernelConstant*v^2) := by
  have hs := budget_summable.mul_right (kernelConstant*v^2)
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ mode_bound n hv) hs
  exact ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n ↦ mode_bound n hv) hs)).trans_eq
    (budget_summable.tsum_mul_right ..)

/-- The zero-action term of the original Poisson series at every positive p
is the normalized Laplace sum of one explicitly specified real-axis kernel. -/
theorem background_eq_raySum {p : ℝ} (hp : 0<p) :
    (∑' n : ℕ+, backgroundMode (1/p^2) (2*Real.pi*n)) = raySum fullKernel p := by
  let f (n : ℕ+) (u : ℝ) := Real.exp (-u) • kernel (mode_pos n) (u/p)
  let M (u : ℝ) := (kernelConstant/p^2)*(Real.exp (-u)*u^2)
  have hi : IntegrableOn M (Ioi 0) := by
    simpa only [M, IntegrableOn, show (3:ℝ)-1=2 by norm_num,Real.rpow_two] using!
      (Real.GammaIntegral_convergent (s := 3) (by norm_num)).const_mul (kernelConstant/p^2)
  have major (n : ℕ+) (u : ℝ) (hu : 0<u) : ‖f n u‖ ≤ modeBudget n*M u := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (mode_bound n (div_nonneg hu.le hp.le)) (Real.exp_pos _).le).trans_eq
    dsimp [M]; ring
  have fi (n : ℕ+) : IntegrableOn (f n) (Ioi 0) := by
    apply (hi.const_mul (modeBudget n)).mono' _ ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (major n))
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-u))).continuousOn.smul
    exact (kernel_analytic (mode_pos n)).continuousOn.comp (continuous_id.div_const p).continuousOn
      (fun u hu ↦ div_nonneg (le_of_lt hu) hp.le)
  have hs : HasSum (fun n ↦ ∫ u in Ioi 0, f n u) (∫ u in Ioi 0, ∑' n, f n u) := by
    apply hasSum_integral_of_summable_integral_norm fi
    apply Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) _ (budget_summable.mul_right (∫ u in Ioi 0, M u))
    intro n; rw [← integral_const_mul]
    exact integral_mono_ae (fi n).norm (hi.const_mul (modeBudget n)) ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (major n))
  calc _ = ∑' n, ∫ u in Ioi 0, f n u := tsum_congr (fun n ↦ backgroundMode_eq_raySum hp (mode_pos n))
       _ = _ := by
         rw [hs.tsum_eq]; unfold raySum fullKernel
         apply setIntegral_congr_fun measurableSet_Ioi; intro u _
         simp only [f,Complex.real_smul,tsum_mul_left]


end
end CubicTheta.Physical.BackgroundInverse
end Helminen_PakStokes_BackgroundContour

section Helminen_PakStokes_BackgroundAnalytic
/-! Complex normal convergence of the physical background kernel. The inverse
at unit frequency supplies one analytic germ at zero for the whole tail. -/
namespace CubicTheta.Physical.BackgroundInverse
open Complex Set Filter
open scoped Topology
noncomputable section

private theorem odd_inverse {b : ℝ} (hb : 0<b) (v : ℝ) :
    inverse hb (-v) = -inverse hb v := by simp [inverse]

private theorem root_scale {b : ℝ} (hb : 0<b) (v : ℝ) :
    inverse hb v = (Real.sqrt b:ℂ)*inverse (b := 1) (by norm_num) (v/(Real.sqrt b*b)) := by
  let s := Real.sqrt b
  have sp : 0<s := Real.sqrt_pos.mpr hb
  have sq : (s:ℂ)^2=(b:ℂ) := by exact_mod_cast Real.sq_sqrt hb.le
  have positive (u : ℝ) (hu : 0≤u) := inverse_wedge (b := 1) (by norm_num) (div_nonneg hu (mul_nonneg sp.le hb.le))
  have eqpos (u : ℝ) (hu : 0≤u) : inverse hb u = (s:ℂ)*inverse (b := 1) (by norm_num) (u/(s*b)) := by
    let y := inverse (b := 1) (by norm_num) (u/(s*b))
    have hy : Wedge y := positive u hu
    have hw : Wedge ((s:ℂ)*y) := by
      simp only [Wedge,mul_re,mul_im,ofReal_im,ofReal_re,zero_mul,sub_zero,add_zero]
      refine ⟨mul_nonneg sp.le hy.1,mul_nonpos_of_nonneg_of_nonpos sp.le hy.2.1,?_⟩
      simpa [neg_mul,div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hy.2.2 sp.le
    apply phase_injective hb (inverse_wedge hb hu) hw
    have he := inverse_spec (b := 1) (by norm_num) (u/(s*b))
    change phase 1 y = _ at he
    rw [inverse_spec]
    unfold phase at he ⊢; push_cast at he
    have sc : (s:ℂ)*(b:ℂ)*((u:ℂ)/((s:ℂ)*(b:ℂ)))=u := mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr sp.ne') (ofReal_ne_zero.mpr hb.ne'))
    linear_combination -((s:ℂ)*(b:ℂ))*he - (s:ℂ)*y^3*sq - sc
  by_cases hv : 0≤v
  · exact eqpos v hv
  · have he := eqpos (-v) (neg_nonneg.mpr (le_of_not_ge hv))
    rw [neg_div,odd_inverse,odd_inverse,mul_neg,neg_inj] at he
    exact he

private def unitRoot (v : ℝ) := inverse (b := 1) (by norm_num) v
private def rationalFactor (y : ℂ) := -3*I/((y^2+k)^2*(3*y^2+k))

private theorem unit_germ : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
    ∀ᶠ v : ℝ in 𝓝 0, A v = rationalFactor (unitRoot v) := by
  have poly : AnalyticAt ℂ (phase 1) 0 := by unfold phase; fun_prop
  have d : HasDerivAt (phase 1) k 0 := by
    unfold phase; push_cast
    simpa [Pi.add_def] using! ((hasDerivAt_pow 3 (0:ℂ)).add ((hasDerivAt_id (0:ℂ)).const_mul k))
  have kn : k ≠ 0 := by intro h; have hp := linear_pos (b := 1) (by norm_num); simp [h] at hp
  have hn : deriv (phase 1) 0 ≠ 0 := by rwa [d.deriv]
  let g := poly.hasStrictDerivAt.localInverse (phase 1) _ 0 hn
  have hg : AnalyticAt ℂ g 0 := by simpa [phase] using poly.analyticAt_localInverse hn
  have eqn := poly.hasStrictDerivAt.eventually_left_inverse hn
  have cont : Continuous unitRoot := (posRoot_continuous _).sub ((posRoot_continuous _).comp continuous_neg)
  have z : unitRoot 0 = 0 := inverse_zero _
  have eqn' : ∀ᶠ x in 𝓝 (unitRoot 0), g (phase 1 x) = x := by rw [z]; exact eqn
  have near := (show ContinuousAt unitRoot 0 from cont.continuousAt).preimage_mem_nhds eqn'
  have eg : ∀ᶠ v : ℝ in 𝓝 0, g v = unitRoot v := by
    filter_upwards [near] with v hv
    change g (phase 1 (unitRoot v)) = unitRoot v at hv
    rwa [show phase 1 (unitRoot v) = v from inverse_spec _ v] at hv
  have g0 : g 0 = 0 := by simpa [z] using eg.self_of_nhds
  have factor : AnalyticAt ℂ rationalFactor 0 := by unfold rationalFactor; fun_prop (disch := simp [kn])
  exact ⟨rationalFactor ∘ g,(g0.symm ▸ factor).comp hg,eg.mono (fun v he ↦ congrArg rationalFactor he)⟩

private def realProjection : ℂ →L[ℝ] ℂ := (2:ℝ) • Complex.ofRealCLM.comp Complex.reCLM

private theorem realProjection_apply (z : ℂ) : realProjection z = ((2*z.re:ℝ):ℂ) := by
  simp [realProjection,Complex.real_smul]

private theorem kernel_factor {b : ℝ} (hb : 0<b) (v : ℝ) :
    kernel hb v = realProjection ((v:ℂ)^2/(b:ℂ)^4 * rationalFactor (unitRoot (v/(Real.sqrt b*b)))) := by
  let s := Real.sqrt b
  let y := unitRoot (v/(s*b))
  have sp : 0<s := Real.sqrt_pos.mpr hb
  have sq : (s:ℂ)^2=b := by exact_mod_cast Real.sq_sqrt hb.le
  have he := inverse_spec (b := 1) (by norm_num) (v/(s*b))
  change phase 1 y = _ at he
  unfold phase at he; push_cast at he
  have den (u : ℝ) (hu : 0≤u) :
      0 < ((unitRoot u)^2+k).re ∧ 0 < (3*(unitRoot u)^2+k).re := by
    have hw := inverse_wedge (b := 1) (by norm_num) hu
    have hp := linear_pos (b := 1) (by norm_num)
    have d := phase_regular (b := 1) (by norm_num) hw
    simp only [ofReal_one,mul_one] at hp d
    exact ⟨by rw [pow_two,add_re]; exact add_pos_of_nonneg_of_pos (wedge_prod hw hw) hp, d⟩
  have dpos (u : ℝ) : 0 < ((unitRoot u)^2+k).re ∧ 0 < (3*(unitRoot u)^2+k).re := by
    by_cases h : 0≤u
    · exact den u h
    · simpa [unitRoot,odd_inverse] using den (-u) (neg_nonneg.mpr (le_of_not_ge h))
  obtain ⟨h₁,h₂⟩ := dpos (v/(s*b))
  have n₁ : y^2+k ≠ 0 := fun h ↦ by change 0 < (y^2+k).re at h₁; simp [h] at h₁
  have n₂ : 3*y^2+k ≠ 0 := fun h ↦ by change 0 < (3*y^2+k).re at h₂; simp [h] at h₂
  have bn := ofReal_ne_zero.mpr hb.ne'
  have sn := ofReal_ne_zero.mpr sp.ne'
  have vEq : (v:ℂ) = (s:ℂ)*(b:ℂ)*y*(y^2+k) := by
    field_simp [sn,bn] at he; linear_combination -he
  rw [realProjection_apply,kernel,root_scale hb]
  congr 3
  change I*k/(3*((s:ℂ)*y)^2+k*b)-I/b = (v:ℂ)^2/(b:ℂ)^4*rationalFactor y
  rw [mul_pow,sq,show 3*((b:ℂ)*y^2)+k*b = b*(3*y^2+k) by ring,vEq]
  unfold rationalFactor
  field_simp [n₁,n₂,bn]; ring_nf; rw [sq]; ring

/-- The locally uniform complex tail proves analyticity of the full kernel,
including a two-sided neighborhood of the origin. -/
theorem fullKernel_analytic : AnalyticOnNhd ℝ fullKernel (Ici 0) := by
  classical
  intro x hx
  obtain ⟨A,hA,hagree⟩ := unit_germ
  let M := ‖A 0‖+1
  have mpos : 0<M := by dsimp [M]; positivity
  have hsmall := hA.eventually_analyticAt.and (hA.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖A 0‖ < M by simp [M])))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨d,hd,hdisk⟩ := Metric.mem_nhds_iff.mp hagree
  let δ := min r d
  have hδ : 0<δ := lt_min hr hd
  let R := |x|+1
  have hrx : |x|<R := by simp [R]
  have hR := (abs_nonneg x).trans_lt hrx
  obtain ⟨N,hN⟩ := exists_nat_gt (R/δ)
  let S : Set ℕ+ := {n | (n:ℕ) ≤ N}
  have finiteS : S.Finite := (Set.finite_le_nat N).preimage PNat.coe_injective.injOn
  let : Fintype S := finiteS.fintype
  let b (n : ℕ+) : ℝ := 2*Real.pi*n
  have bn (n : ℕ+) : (n:ℝ) ≤ b n := by
    have h : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
    simpa [b] using mul_le_mul_of_nonneg_right h (by positivity : 0≤(n:ℝ))
  have npos (n : ℕ+) : 0 < (n:ℝ) := by exact_mod_cast n.property
  let scale (n : ℕ+) := Real.sqrt (b n)*b n
  have sc (n : ℕ+) : (n:ℝ) ≤ scale n := by
    have hb1 : 1 ≤ b n := (show 1≤(n:ℝ) by exact_mod_cast n.property).trans (bn n)
    exact (bn n).trans (le_mul_of_one_le_left (zero_le_one.trans hb1) (Real.one_le_sqrt.mpr hb1))
  have scpos (n : ℕ+) : 0 < scale n := (npos n).trans_le (sc n)
  have small (n : ↑Sᶜ) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
      ‖z/(scale n:ℂ)‖ < δ := by
    have hnat : N < (n.val:ℕ) := lt_of_not_ge n.property
    have hn : R/δ < scale n := hN.trans_le ((show (N:ℝ) ≤ (n.val:ℝ) by exact_mod_cast hnat.le).trans (sc n))
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (scpos _),div_lt_iff₀ (scpos _)]
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact hz.trans (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn)
  let f (n : ↑Sᶜ) (z : ℂ) := z^2/(b n:ℂ)^4*A (z/(scale n:ℂ))
  have terms (n : ↑Sᶜ) : DifferentiableOn ℂ (f n) (Metric.ball 0 R) := by
    intro z hz
    have hr' := (small n hz).trans_le (min_le_left r d)
    have h := (hball (show z/(scale n:ℂ) ∈ Metric.ball 0 r by simpa using hr')).1
    exact ((differentiableAt_id.pow 2).div_const _ |>.mul (h.differentiableAt.comp z
      (differentiableAt_id.div_const _))).differentiableWithinAt
  have bound (n : ↑Sᶜ) (z : ℂ) (hz : z ∈ Metric.ball 0 R) :
      ‖f n z‖ ≤ modeBudget n*(R^2*M) := by
    have hr' := (small n hz).trans_le (min_le_left r d)
    have hh := (hball (show z/(scale n:ℂ) ∈ Metric.ball 0 r by simpa using hr')).2
    have hb : 0 < b n := mode_pos n
    have nr : ‖z‖ ≤ R := by simpa using le_of_lt (Metric.mem_ball.mp hz)
    have hb4 : (n.val:ℝ)^4 ≤ (b n)^4 := pow_le_pow_left₀ (npos _).le (bn _) _
    simp only [f,norm_mul,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hb]
    apply (mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) nr 2)
      (pow_pos (npos _) 4) hb4) hh.le (norm_nonneg _) (by positivity)).trans_eq
    unfold modeBudget; ring
  have budgets := (budget_summable.subtype (· ∈ Sᶜ)).mul_right (R^2*M)
  have holo := Complex.differentiableOn_tsum_of_summable_norm budgets terms Metric.isOpen_ball bound
  have xball : (x:ℂ) ∈ Metric.ball 0 R := by simpa [Real.norm_eq_abs] using hrx
  have tail := (holo.analyticOnNhd Metric.isOpen_ball _ xball).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
  have finitePart : AnalyticAt ℝ (fun u ↦ ∑ n : S, kernel (mode_pos n) u) x :=
    Finset.analyticAt_fun_sum _ (fun n _ ↦ kernel_analytic _ _ hx)
  apply (finitePart.add ((realProjection.analyticAt _).comp tail)).congr
  have neigh : ∀ᶠ u : ℝ in 𝓝 x, (u:ℂ) ∈ Metric.ball 0 R :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds xball)
  filter_upwards [neigh] with u hu
  have normsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ bound n u hu) budgets
  have eqmode (n : ↑Sᶜ) : realProjection (f n u) = kernel (mode_pos n) u := by
    rw [kernel_factor]
    have sm := (small n hu).trans_le (min_le_right r d)
    have dist : (u/scale n) ∈ Metric.ball (0:ℝ) d := by
      simpa [← Complex.ofReal_div,Real.norm_eq_abs] using sm
    simpa only [f,scale,b,Complex.ofReal_div] using
      congrArg (fun z ↦ realProjection ((u:ℂ)^2/(b n:ℂ)^4*z)) (hdisk dist)
  change (∑ n : S, kernel (mode_pos n) u) + realProjection (∑' n : ↑Sᶜ, f n u) = fullKernel u
  rw [realProjection.map_tsum normsum.of_norm,tsum_congr eqmode]
  have sumtail := (realProjection.summable normsum.of_norm).congr eqmode
  have front : Summable (fun n : S ↦ kernel (mode_pos n) u) := (hasSum_fintype _).summable
  simpa only [tsum_fintype,fullKernel] using (Summable.tsum_add_tsum_compl (s := S)
    (f := fun n ↦ kernel (mode_pos n) u) front sumtail)


end
end CubicTheta.Physical.BackgroundInverse
end Helminen_PakStokes_BackgroundAnalytic

section Helminen_LaplaceDerivative
/-! Differentiation of an ordinary Laplace transform on its half-line of convergence. -/
namespace CubicTheta
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section

theorem weighted_integrable {F : ℝ → ℂ} (hF : ContinuousOn F (Ioi 0)) {C D x : ℝ}
    (growth : ∀ u > 0, ‖F u‖ ≤ C * exp (D*u)) (hx : D < x) :
    IntegrableOn (weighted x F) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hx) 0).const_mul C).mono'
  · exact ((by fun_prop : Continuous (fun u : ℝ ↦ exp (-(x*u)))).continuousOn.smul hF).aestronglyMeasurable
      measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  change ‖exp (-(x*u)) • F u‖ ≤ C * exp ((D-x)*u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc _ ≤ exp (-(x*u)) * (C * exp (D*u)) := mul_le_mul_of_nonneg_left (growth u hu) (exp_pos _).le
       _ = C * (exp (-(x*u)) * exp (D*u)) := by ring
       _ = _ := by rw [← exp_add]; congr 2; ring

/-- On a tail, differentiating the integral replaces F(u) by -u F(u). The
explicit unit of slack is sufficient for every asymptotic germ used here. -/
theorem rawLaplace_deriv {F : ℝ → ℂ} (hF : ContinuousOn F (Ioi 0)) {C D x : ℝ}
    (growth : ∀ u > 0, ‖F u‖ ≤ C * exp (D*u)) (hx : D+1 < x) :
    HasDerivAt (fun y ↦ ∫ u in Ioi (0:ℝ), weighted y F u)
      (∫ u in Ioi (0:ℝ), weighted x (fun v ↦ (-v) • F v) u) x := by
  let F' (y u : ℝ) : ℂ := weighted y (fun v ↦ (-v) • F v) u
  have hmeas (y : ℝ) {G : ℝ → ℂ} (hc : ContinuousOn G (Ioi 0)) :
      AEStronglyMeasurable (weighted y G) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous (fun u : ℝ ↦ exp (-(y*u)))).continuousOn.smul hc).aestronglyMeasurable measurableSet_Ioi
  have hmajor : IntegrableOn (fun u : ℝ ↦ C*(exp (-u)*u)) (Ioi 0) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num, rpow_one, IntegrableOn] using! (GammaIntegral_convergent (s := 2) (by norm_num)).const_mul C
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := fun u : ℝ ↦ C*(exp (-u)*u))
    (Ioi_mem_nhds hx) (.of_forall (fun y ↦ hmeas y hF)) (weighted_integrable hF growth (by linarith))
    (hmeas x (continuous_id.neg.continuousOn.smul hF)) ?_ hmajor ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    intro y hy
    change 0 < u at hu
    change D+1 < y at hy
    change ‖exp (-(y*u)) • (-u) • F u‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), abs_neg, abs_of_pos hu]
    calc _ ≤ exp (-(y*u)) * (u * (C * exp (D*u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (growth u hu) hu.le) (exp_pos _).le
         _ = (C*u) * (exp (-(y*u)) * exp (D*u)) := by ring
         _ ≤ (C*u) * exp (-u) := by
            have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (growth u hu)) (exp_pos _)
            rw [← exp_add]
            exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hy) hu]))
              (mul_nonneg hC hu.le)
         _ = _ := by ring
  · refine ae_of_all _ (fun u y _ ↦ ?_)
    have h := (((hasDerivAt_id y).mul_const u).neg.exp).smul_const (F u)
    simpa only [weighted, F', id_eq, one_mul, smul_smul, Function.comp_def] using! h

end
end CubicTheta
end Helminen_LaplaceDerivative

section Helminen_PakStokes_BackgroundJets
/-! Every ordinary derivative of the physical zero-action background is a
combination of two polynomial moments of one analytic Laplace kernel. -/
namespace CubicTheta.Physical.BackgroundInverse
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def momentKernel (j : ℕ) (v : ℝ) : ℂ := (-v)^j • fullKernel v

theorem momentKernel_analytic (j : ℕ) : AnalyticOnNhd ℝ (momentKernel j) (Ici 0) :=
  fun _ hx ↦ (analyticAt_id.neg.pow j).smul (fullKernel_analytic _ hx)

theorem momentKernel_growth (j : ℕ) : ∃ C : ℝ, ∀ v>0, ‖momentKernel j v‖ ≤ C*Real.exp v := by
  let A := (∑' n, modeBudget n)*kernelConstant
  have ha : 0 ≤ A := by
    apply mul_nonneg (tsum_nonneg (fun _ ↦ by unfold modeBudget; positivity))
    unfold kernelConstant k; positivity
  refine ⟨A*(j+2).factorial,fun v hv ↦ ?_⟩
  have h := fullKernel_bound hv.le
  have bound : ‖fullKernel v‖ ≤ A*v^2 := h.trans_eq (by dsimp [A]; ring)
  have large := Real.pow_div_factorial_le_exp v hv.le (j+2)
  rw [div_le_iff₀ (by positivity : (0:ℝ)<(j+2).factorial)] at large
  rw [momentKernel,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_pos hv]
  calc _ ≤ v^j*(A*v^2) := mul_le_mul_of_nonneg_left bound (pow_nonneg hv.le _)
       _ = A*v^(j+2) := by rw [pow_add]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left large ha).trans_eq (by ring)

def rawMoment (j : ℕ) (p : ℝ) := ∫ v in Ioi (0:ℝ), weighted p (momentKernel j) v

def background (p : ℝ) := ∑' n : ℕ+, backgroundMode (1/p^2) (2*Real.pi*n)

theorem rawMoment_deriv (j : ℕ) {p : ℝ} (hp : 2<p) :
    HasDerivAt (rawMoment j) (rawMoment (j+1) p) p := by
  obtain ⟨C,hC⟩ := momentKernel_growth j
  have hd := rawLaplace_deriv ((momentKernel_analytic j).continuousOn.mono Ioi_subset_Ici_self)
    (D := 1) (by simpa using hC) (x := p) (by linarith)
  convert! hd using 1
  unfold rawMoment
  congr 1; ext v
  simp [weighted,momentKernel,pow_succ,mul_comm,mul_left_comm,mul_assoc]

private theorem background_raw {p : ℝ} (hp : 0<p) : background p = (p:ℂ)*rawMoment 0 p := by
  rw [background,background_eq_raySum hp,raySum_eq_weighted _ hp]
  have hz : momentKernel 0 = fullKernel := funext fun v ↦ by simp [momentKernel]
  simp [rawMoment,hz,Complex.real_smul]

/-- The two moments have adjacent integer powers in the normalized convention.
This formula is for the *original rotated Poisson background* at every order. -/
theorem background_derivatives (j : ℕ) :
    iteratedDeriv (j+1) background =ᶠ[atTop] fun p ↦
      (p:ℂ)*rawMoment (j+1) p + ((j+1:ℕ):ℂ)*rawMoment j p := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
    have he : background =ᶠ[𝓝 p] (fun u : ℝ ↦ (u:ℂ)*rawMoment 0 u) :=
      (lt_mem_nhds (show 0<p by linarith)).mono fun _ hu ↦ background_raw hu
    have h := (Complex.ofRealCLM.hasDerivAt (x := p)).mul (rawMoment_deriv 0 hp)
    rw [Nat.zero_add, iteratedDeriv_one, Nat.cast_one]
    rw [he.deriv_eq]
    change HasDerivAt (fun u : ℝ ↦ (u:ℂ)*rawMoment 0 u) ((1:ℂ)*rawMoment 0 p + (p:ℂ)*rawMoment 1 p) p at h
    simpa [add_comm] using! h.deriv
  | succ j ih =>
    obtain ⟨L,hL⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_gt_atTop L,eventually_gt_atTop (2:ℝ)] with p hL' hp
    have near : iteratedDeriv (j+1) background =ᶠ[𝓝 p] (fun u : ℝ ↦
      (u:ℂ)*rawMoment (j+1) u + ((j+1:ℕ):ℂ)*rawMoment j u) :=
      (lt_mem_nhds hL').mono fun u hu ↦ hL u hu.le
    have h := ((Complex.ofRealCLM.hasDerivAt (x := p)).mul (rawMoment_deriv (j+1) hp)).add
      ((rawMoment_deriv j hp).const_mul ((j+1:ℕ):ℂ))
    rw [iteratedDeriv_succ,near.deriv_eq]
    change HasDerivAt (fun u : ℝ ↦ (u:ℂ)*rawMoment (j+1) u + ((j+1:ℕ):ℂ)*rawMoment j u)
      ((1:ℂ)*rawMoment (j+1) p + (p:ℂ)*rawMoment (j+1+1) p + ((j+1:ℕ):ℂ)*rawMoment (j+1) p) p at h
    rw [h.deriv]; push_cast; ring

theorem rawMoment_normalized (j : ℕ) {p : ℝ} (hp : 0<p) :
    (p:ℂ)*rawMoment j p = raySum (momentKernel j) p := by
  rw [raySum_eq_weighted _ hp]; rfl

end
end CubicTheta.Physical.BackgroundInverse
end Helminen_PakStokes_BackgroundJets

section Helminen_PakStokes_AiryWronskian
/-! An identification test for the Airy contour and the Kummer integral.
The bounded and recessive solutions can be compared on one fixed ray. -/
namespace CubicTheta.Physical
open Complex Filter Set
open scoped Topology
noncomputable section

theorem recessive_eq_of_wronskian (q f f' g g' : ℝ → ℂ)
    (df : ∀ x > 0, HasDerivAt f (f' x) x) (ddf : ∀ x > 0, HasDerivAt f' (q x*f x) x)
    (dg : ∀ x > 0, HasDerivAt g (g' x) x) (ddg : ∀ x > 0, HasDerivAt g' (q x*g x) x)
    (bf : IsBoundedUnder (· ≤ ·) atTop (norm ∘ f)) (bf' : IsBoundedUnder (· ≤ ·) atTop (norm ∘ f'))
    (dec : Tendsto g atTop (𝓝 0)) (dec' : Tendsto g' atTop (𝓝 0)) (nz : ∀ x > 0, g x ≠ 0)
    {v : ℂ} (hv : v ≠ 0) (f0 : Tendsto f (𝓝[>] 0) (𝓝 v)) (g0 : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    ∀ x > 0, f x = g x := by
  let W (x : ℝ) := f x*g' x - f' x*g x
  have dw (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x := by
    convert! (((df x hx).mul (ddg x hx)).sub ((ddf x hx).mul (dg x hx))) using 1; ring
  have constant {H : ℝ → ℂ} (h : ∀ x > 0, HasDerivAt H 0 x) {x y : ℝ}
      (hx : 0<x) (hy : 0<y) : H x = H y := by
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (h t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (h t ht).deriv) hx hy
  have wzero (x : ℝ) (hx : 0<x) : W x = 0 := by
    have htop : Tendsto W atTop (𝓝 0) := by
      simpa [W] using (isBoundedUnder_le_mul_tendsto_zero bf dec').sub
        (isBoundedUnder_le_mul_tendsto_zero bf' dec)
    apply tendsto_nhds_unique _ htop
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℝ)).mono fun y hy ↦ constant dw hx hy)
  have ratio (x : ℝ) (hx : 0<x) : HasDerivAt (fun t ↦ f t/g t) 0 x := by
    convert! (df x hx).div (dg x hx) (nz x hx) using 1
    have eqn := sub_eq_zero.mp (wzero x hx)
    simp [eqn.symm]
  have hlim := f0.div g0 hv
  rw [div_self hv] at hlim
  change Tendsto (fun y : ℝ ↦ f y / g y) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 1) at hlim
  intro x hx
  have h : f x/g x = 1 := tendsto_nhds_unique' (f := fun y : ℝ ↦ f y/g y)
    (l := 𝓝[Ioi (0 : ℝ)] 0) (nhdsGT_neBot _)
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ constant ratio hx hy)) hlim
  exact (div_eq_one_iff_eq (nz x hx)).mp h

/-- Clearing the denominators in the Kummer integration-by-parts identity.
Write s=v+2z and w=e^(-v)v^(-1/6)s^(-1/6). The left side is the kernel
of 3z T''+(1-6z)T'-T divided by w, and the right side is (v w/s)'/w. -/
theorem kummer_ibp_identity (v z : ℂ) (hn : v+2*z ≠ 0) :
    7*z/(3*(v+2*z)^2) - (1-6*z)/(3*(v+2*z))-1 =
      2*z/(v+2*z)^2-v/(v+2*z)-1/(6*(v+2*z))-v/(6*(v+2*z)^2) := by
  generalize eq : v+2*z = s at hn ⊢
  field_simp [hn]; rw [← eq]; ring

end
end CubicTheta.Physical
end Helminen_PakStokes_AiryWronskian

section Helminen_PakStokes_AiryContourODE
/-! The contour side of the Airy comparison on the actual ray X=hr. -/
namespace CubicTheta.Physical
open Set Filter MeasureTheory Complex
open scoped Topology
noncomputable section

private def density (c : ℂ) (x r : ℝ) := Complex.exp (-(r:ℂ)^3/3-c*x*r)
private def leg (c : ℂ) (j : ℕ) (x : ℝ) :=
  ∫ r in Ioi (0:ℝ), (r:ℂ)^j * density c x r

private theorem majorInt (j : ℕ) : IntegrableOn (fun r : ℝ ↦ r^j * Real.exp (-r^3/3)) (Ioi 0) := by
  apply ((moment_integrable (t := 1/3) (by norm_num) j).integrableOn (s := Ioi 0)).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  simp [envelope,abs_of_pos (show 0<r from hr)]; ring_nf; simp

private theorem major {c : ℂ} (hc : 0 ≤ c.re) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖(r:ℂ)^j * density c x r‖ ≤ r^j * Real.exp (-r^3/3) := by
  have he : -(r:ℂ)^3/3 = ((-r^3/3:ℝ):ℂ) := by push_cast; rfl
  simp only [density,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_exp,he,sub_re,
    ofReal_re,Complex.mul_re,ofReal_im,mul_zero,sub_zero]
  gcongr
  nlinarith [mul_nonneg (mul_nonneg hc hx) hr.le]

private theorem legInt {c : ℂ} (hc : 0 ≤ c.re) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (r:ℂ)^j * density c x r) (Ioi 0) := by
  apply (majorInt j).mono'
  · exact (by unfold density; fun_prop : Continuous (fun r : ℝ ↦ (r:ℂ)^j * density c x r)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  exact major hc hx j hr

private theorem legDeriv {c : ℂ} (hc : 0 ≤ c.re) {x : ℝ} (hx : 0<x) (j : ℕ) :
    HasDerivAt (leg c j) (-c*leg c (j+1) x) x := by
  let f (y r : ℝ) := (r:ℂ)^j * density c y r
  let df (y r : ℝ) := -c*((r:ℂ)^(j+1)*density c y r)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
    (bound := fun r : ℝ ↦ ‖c‖*(r^(j+1)*Real.exp (-r^3/3))) (Ioi_mem_nhds hx)
    (eventually_of_mem (Ioi_mem_nhds hx) (fun y hy ↦ (legInt hc (le_of_lt hy) j).aestronglyMeasurable))
    (legInt hc hx.le j) ((legInt hc hx.le (j+1)).aestronglyMeasurable.const_mul (-c))
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr y hy
      simpa [df,norm_mul] using mul_le_mul_of_nonneg_left (major hc (le_of_lt hy) (j+1) hr) (norm_nonneg c))
    ((majorInt (j+1)).const_mul ‖c‖) (by
      apply ae_of_all; intro r y _
      have d := ((((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c).mul_const (r:ℂ)).const_sub
        (-(r:ℂ)^3/3)).cexp.const_mul ((r:ℂ)^j)
      convert! d using 1; simp [df,density,pow_succ]; ring)
  simpa only [df,integral_const_mul,leg] using! h.2

private theorem legRec {c : ℂ} (hc : 0 ≤ c.re) {x : ℝ} (hx : 0 < x) :
    leg c 2 x + c*x*leg c 0 x = 1 := by
  let f (r : ℝ) := density c x r
  let D (r : ℝ) := -((r:ℂ)^2*f r + c*x*f r)
  have der (r : ℝ) : HasDerivAt f (D r) r := by
    have dr := Complex.ofRealCLM.hasDerivAt (x := r)
    have d := ((((dr.pow 3).neg.div_const (3:ℂ)).sub (dr.const_mul (c*x))).cexp)
    convert! d using 1; simp [D,f,density]; ring
  have it := ((legInt hc hx.le 2).add ((legInt hc hx.le 0).const_mul (c*x))).neg
  simp only [pow_zero,one_mul] at it
  have decay : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r : ℝ ↦ Real.exp (-r))
    · filter_upwards [eventually_ge_atTop (3:ℝ)] with r hr
      have hm := major hc hx.le 0 (show 0 < r by linarith)
      simp only [pow_zero,one_mul] at hm
      apply hm.trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_nonneg (by nlinarith [sq_nonneg (r-3)] : 0 ≤ r^2-3) (by linarith : 0 ≤ r)]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ der r) (show IntegrableOn D (Ioi 0) from it) decay
  dsimp only [D] at h
  rw [integral_neg,integral_add (legInt hc hx.le 2)
    (by simpa [f] using! (legInt hc hx.le 0).const_mul (c*x)),integral_const_mul] at h
  simpa [leg,f,density] using congrArg Neg.neg h

private def radialJet (j : ℕ) (x : ℝ) :=
  (upper * (-(h*upper))^j * leg (h*upper) j x -
   lower * (-(h*lower))^j * leg (h*lower) j x) / (2*Real.pi*I)

private theorem upperPos : 0 ≤ (h*upper).re := by rw [roots.1]; unfold k; simp; positivity
private theorem lowerPos : 0 ≤ (h*lower).re := by rw [roots.2.1]; simp

private theorem radialDeriv (j : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (radialJet j) (radialJet (j+1) x) x := by
  have d := (((legDeriv upperPos hx j).const_mul (upper * (-(h*upper))^j)).sub
    ((legDeriv lowerPos hx j).const_mul (lower * (-(h*lower))^j))).div_const (2*Real.pi*I)
  convert! d using 1; unfold radialJet; rw [pow_succ,pow_succ]; ring

private theorem fromContour (x : ℝ) : airyContour (h*x) = radialJet 0 x := by
  have term (v : ℂ) : J (1/3) (-(h*x)*v) = leg (h*v) 0 x := by
    unfold J leg; apply setIntegral_congr_fun measurableSet_Ioi; intro r _
    simp only [pow_zero,one_mul,density]; congr 1; push_cast; ring
  rw [airyContour,term,term]; simp [radialJet]

theorem physical_contour_ODE {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (fun y : ℝ ↦ airyContour (h*y)) x = h^3*x*airyContour (h*x) := by
  have funEq := funext fromContour
  rw [funEq,iteratedDeriv_succ,iteratedDeriv_one]
  have eqn : deriv (radialJet 0) =ᶠ[𝓝 x] radialJet 1 :=
    (lt_mem_nhds hx).mono fun y hy ↦ (radialDeriv 0 hy).deriv
  rw [eqn.deriv_eq,(radialDeriv 1 hx).deriv,fromContour]
  have up := eq_sub_of_add_eq (legRec upperPos hx)
  have lo := eq_sub_of_add_eq (legRec lowerPos hx)
  simp only [radialJet,up,lo,pow_zero,mul_one]
  have cu := roots.2.2.1
  have cl := roots.2.2.2
  field_simp
  simp only [mul_comm upper h] at *
  linear_combination (norm := ring_nf)
    (h^2 * (1-h*upper*x*leg (h*upper) 0 x)) * cu -
    (h^2 * (1-h*lower*x*leg (h*lower) 0 x)) * cl

private theorem radialBound (j : ℕ) : IsBoundedUnder (· ≤ ·) atTop (norm ∘ radialJet j) := by
  let M := ∫ r in Ioi (0:ℝ), r^j*Real.exp (-r^3/3)
  let U := upper * (-(h*upper))^j
  let L := lower * (-(h*lower))^j
  refine ⟨(‖U‖*M+‖L‖*M)/‖2*(Real.pi:ℂ)*I‖, eventually_map.2 ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change ‖(U*leg (h*upper) j x-L*leg (h*lower) j x)/(2*↑Real.pi*I)‖ ≤ _
  have bound {c : ℂ} (hc : 0 ≤ c.re) : ‖leg c j x‖ ≤ M := by
    apply norm_integral_le_of_norm_le (majorInt j)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact major hc hx.le j hr
  rw [norm_div]; apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le ..).trans
  simp only [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (bound upperPos) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (bound lowerPos) (norm_nonneg _))

private theorem radialOrigin : Tendsto (radialJet 0) (𝓝[>] 0) (𝓝 (airyContour 0)) := by
  have limit {c : ℂ} (hc : 0 ≤ c.re) : Tendsto (leg c 0) (𝓝[>] 0) (𝓝 (leg c 0 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (majorInt 0) ?_
    · exact eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (legInt hc (le_of_lt hx) 0).aestronglyMeasurable
    · apply eventually_of_mem self_mem_nhdsWithin; intro x hx
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      exact major hc (le_of_lt hx) 0 hr
    · apply ae_of_all; intro r
      apply ContinuousAt.continuousWithinAt
      unfold density; fun_prop
  have eqn := fromContour 0
  change Tendsto (fun y ↦ radialJet 0 y) _ _
  simpa [radialJet,show airyContour 0 = radialJet 0 0 by simpa using eqn] using
    (((limit upperPos).const_mul upper).sub ((limit lowerPos).const_mul lower)).div_const (2*(Real.pi:ℂ)*I)

private theorem origin_nonzero : airyContour 0 ≠ 0 := by
  have j : J (1/3) 0 ≠ 0 := by
    rw [zero_mode (by norm_num),Complex.ofReal_ne_zero]; positivity
  have dif : upper-lower ≠ 0 := by
    apply sub_ne_zero.mpr; intro hh
    have eqn := congrArg Complex.im hh
    simp [upper,lower] at eqn
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  simp only [airyContour,neg_zero,zero_mul,← sub_mul]
  exact div_ne_zero (mul_ne_zero dif j) (mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

/-- Identify a proposed recessive solution with the physical Airy contour.
Only properties of the proposed solution occur in the hypotheses. -/
theorem identify_physical_contour (g g' : ℝ → ℂ)
    (dg : ∀ x > 0, HasDerivAt g (g' x) x)
    (ddg : ∀ x > 0, HasDerivAt g' (h^3*x*g x) x)
    (dec : Tendsto g atTop (𝓝 0)) (dec' : Tendsto g' atTop (𝓝 0))
    (nz : ∀ x > 0, g x ≠ 0) (g0 : Tendsto g (𝓝[>] 0) (𝓝 (airyContour 0))) :
    ∀ (x : ℝ), 0 < x → airyContour (h*x) = g x := by
  intro x hx
  rw [fromContour]
  apply recessive_eq_of_wronskian (fun y ↦ h^3*y) _ (radialJet 1) g g' (fun _ hy ↦ radialDeriv 0 hy)
    ?_ dg ddg (radialBound 0) (radialBound 1) dec dec' nz origin_nonzero radialOrigin g0 x hx
  intro y hy
  have he : deriv (radialJet 0) =ᶠ[𝓝 y] radialJet 1 :=
    (lt_mem_nhds hy).mono fun _ hp ↦ (radialDeriv 0 hp).deriv
  have ode := physical_contour_ODE hy
  rw [funext fromContour,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,(radialDeriv 1 hy).deriv,fromContour] at ode
  exact ode ▸ radialDeriv 1 hy

end
end CubicTheta.Physical
end Helminen_PakStokes_AiryContourODE

section Helminen_PakStokes_KummerEquation
/-! The exact Kummer integral remaining in the physical-ray comparison.
Parameter differentiation and a single integration by parts give its ODE. -/
namespace CubicTheta.Physical
open MeasureTheory Set Complex Filter
open scoped Topology
noncomputable section

def exponent (j : ℕ) : ℝ := -(1/6) - j
private def base (v : ℝ) : ℂ := (Real.exp (-v):ℂ)*(v:ℂ)^(-(1/6:ℂ))
private def integrand (j : ℕ) (z : ℂ) (v : ℝ) := base v*((v:ℂ)+2*z)^((exponent j:ℝ):ℂ)
def kummerMoment (j : ℕ) (z : ℂ) := ∫ v in Ioi (0:ℝ), integrand j z v

private theorem baseInt : IntegrableOn base (Ioi 0) := by
  unfold base
  simpa only [show (5/6:ℂ)-1= -(1/6:ℂ) by norm_num] using
    GammaIntegral_convergent (s := 5/6) (by norm_num)

private theorem real_lower {z : ℂ} {v a : ℝ} (hv : 0 ≤ v) (ha : a ≤ z.re) (ha0 : 0 ≤ a) :
    a ≤ ((v:ℂ)+2*z).re := by simp [add_re]; linarith

private theorem bound {z : ℂ} {v a : ℝ} (hv : 0 ≤ v) (ha : a ≤ z.re) (ha0 : 0 < a) (j : ℕ) :
    ‖integrand j z v‖ ≤ ‖base v‖*a^(exponent j) := by
  rw [integrand,norm_mul,Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha0
    ((real_lower hv ha ha0.le).trans (Complex.re_le_norm _)) (by unfold exponent; linarith [Nat.cast_nonneg (α := ℝ) j])) (norm_nonneg _)

private theorem momentInt {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    IntegrableOn (integrand j z) (Ioi 0) := by
  apply (baseInt.norm.mul_const (z.re^(exponent j))).mono'
  · have cc : ContinuousOn (fun v : ℝ ↦ ((v:ℂ)+2*z)^((exponent j:ℝ):ℂ)) (Ioi 0) :=
      ContinuousOn.cpow (by fun_prop) continuousOn_const fun v hv ↦ mem_slitPlane_iff.mpr
        (.inl (hz.trans_le (real_lower (le_of_lt hv) le_rfl hz.le)))
    exact baseInt.aestronglyMeasurable.mul (cc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact bound (le_of_lt hv) le_rfl hz j

theorem kummerMoment_deriv {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    HasDerivAt (kummerMoment j) ((2*(exponent j:ℂ))*kummerMoment (j+1) z) z := by
  let s := {w : ℂ | z.re/2 < w.re}
  have hpos : 0 < z.re/2 := by linarith
  have near : s ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp; linarith)
  let D (w : ℂ) (v : ℝ) := (2*(exponent j:ℂ))*integrand (j+1) w v
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand j) (F' := D)
    (bound := fun v ↦ ‖2*(exponent j:ℂ)‖*(‖base v‖*(z.re/2)^exponent (j+1))) near
    (eventually_of_mem near fun w hw ↦ (momentInt (hpos.trans hw) j).aestronglyMeasurable)
    (momentInt hz j) ((momentInt hz (j+1)).aestronglyMeasurable.const_mul (2*(exponent j:ℂ)))
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv w hw
      simpa [D,norm_mul] using mul_le_mul_of_nonneg_left (bound (le_of_lt hv) (le_of_lt hw) hpos (j+1))
        (norm_nonneg (2*(exponent j:ℂ))))
    ((baseInt.norm.mul_const _).const_mul _) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv w hw
      have lin := ((hasDerivAt_id w).const_mul (2:ℂ)).const_add (v:ℂ)
      have slit : (v:ℂ)+2*w ∈ slitPlane := mem_slitPlane_iff.mpr
        (.inl (hpos.trans_le (real_lower (le_of_lt hv) (le_of_lt hw) hpos.le)))
      have d := (lin.cpow_const (c := (exponent j:ℂ)) slit).const_mul (base v)
      convert! d using 1
      have e : (exponent (j+1):ℂ) = (exponent j:ℂ)-1 := by unfold exponent; push_cast; ring
      dsimp only [D,integrand]; rw [e]; simp; ring)
  simpa [kummerMoment,D,integral_const_mul] using! h.2

private def primitive (z : ℂ) (v : ℝ) :=
  (Real.exp (-v):ℂ)*(v:ℂ)^((5/6:ℝ):ℂ)*((v:ℂ)+2*z)^((-(7/6:ℝ):ℝ):ℂ)

private def rhs (z : ℂ) (v : ℝ) :=
  (7*z/3)*integrand 2 z v - ((1-6*z)/3)*integrand 1 z v - integrand 0 z v

private theorem primitive_deriv {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (primitive z) (rhs z v) v := by
  have slit : (v:ℂ)+2*z ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (hz.trans_le (real_lower hv.le le_rfl hz.le)))
  have vn : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have sn := slitPlane_ne_zero slit
  have hE := (hasDerivAt_id v).neg.exp.ofReal_comp
  have hV := ((hasDerivAt_id (v:ℂ)).cpow_const (c := (5/6:ℂ)) (ofReal_mem_slitPlane.mpr hv)).comp_ofReal
  have hS := (((hasDerivAt_id (v:ℂ)).add_const (2*z)).cpow_const (c := -(7/6:ℂ)) slit).comp_ofReal
  have deriv := (hE.mul hV).mul hS
  convert! deriv using 1
  · funext y; simp [primitive]
  let s := (v:ℂ)+2*z
  have pe : (v:ℂ)^(5/6:ℂ) = (v:ℂ)^(-(1/6:ℂ)) * v := by
    rw [show (5/6:ℂ)= -(1/6:ℂ)+1 by norm_num,cpow_add _ _ vn,cpow_one]
  have sub1 : s^(-(7/6:ℂ)) = s^(-(1/6:ℂ))/s := by
    rw [show -(7/6:ℂ)= -(1/6:ℂ)-1 by norm_num,cpow_sub _ _ sn,cpow_one]
  have sub2 : s^(-(13/6:ℂ)) = s^(-(1/6:ℂ))/s^2 := by
    rw [show -(13/6:ℂ)= -(1/6:ℂ)-2 by norm_num,cpow_sub _ _ sn,cpow_ofNat]
  dsimp [rhs,integrand,base,exponent]
  norm_num
  generalize hs : (v:ℂ)+2*z = S at *
  dsimp [s] at sub1 sub2
  rw [hs] at sub1 sub2
  rw [pe,sub1,sub2]
  field_simp [sn]
  rw [← hs]; ring

theorem kummerMoment_equation {z : ℂ} (hz : 0 < z.re) :
    (7*z/3)*kummerMoment 2 z - ((1-6*z)/3)*kummerMoment 1 z - kummerMoment 0 z = 0 := by
  have cc : ContinuousWithinAt (primitive z) (Ici 0) 0 := by
    unfold primitive
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · apply ContinuousAt.mul (by fun_prop)
      exact (continuousAt_cpow_const_of_re_pos (.inl (by norm_num)) (by norm_num)).comp continuous_ofReal.continuousAt
    · exact (continuousAt_cpow_const (mem_slitPlane_iff.mpr (.inl (by simpa using (by linarith : 0<2*z.re))))).comp (by fun_prop)
  have it : IntegrableOn (rhs z) (Ioi 0) := by
    unfold rhs; exact  (((momentInt hz 2).const_mul (7*z/3)).sub ((momentInt hz 1).const_mul ((1-6*z)/3))).sub (momentInt hz 0)
  have decay : Tendsto (primitive z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun v : ℝ ↦ (v^(5/6:ℝ)*Real.exp (-1*v))*z.re^(-(7/6:ℝ)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      simp only [primitive,norm_mul,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),abs_of_pos hv,neg_one_mul]
      rw [mul_comm (Real.exp _)]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hz ((real_lower hv.le le_rfl hz.le).trans (Complex.re_le_norm _)) (by norm_num)
    · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/6) 1 zero_lt_one).mul_const (z.re^(-(7/6:ℝ)))
  have result := integral_Ioi_of_hasDerivAt_of_tendsto cc (fun _ hv ↦ primitive_deriv hz hv) (show IntegrableOn (rhs z) (Ioi 0) from it) decay
  unfold rhs at result
  rw [integral_sub (f := fun v ↦ (7*z/3)*integrand 2 z v - ((1-6*z)/3)*integrand 1 z v) (g := integrand 0 z) (((momentInt hz 2).const_mul _).sub ((momentInt hz 1).const_mul _)) (momentInt hz 0),
    integral_sub ((momentInt hz 2).const_mul _) ((momentInt hz 1).const_mul _),
    integral_const_mul,integral_const_mul] at result
  simpa [kummerMoment,primitive,Complex.zero_cpow] using result

private theorem moment_bound_on_halfplane {a : ℝ} (ha : 0<a) {z : ℂ} (hz : a ≤ z.re) (j : ℕ) :
    ‖kummerMoment j z‖ ≤ (∫ v in Ioi (0:ℝ), ‖base v‖)*a^exponent j := by
  rw [← integral_mul_const]; apply norm_integral_le_of_norm_le (baseInt.norm.mul_const _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact bound (le_of_lt hv) hz ha j

private theorem sixth_pos {s : ℂ} (hs : s ≠ 0) : 0 < (s^(-(1/6:ℂ))).re := by
  rw [cpow_def_of_ne_zero hs,Complex.exp_re]
  apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
  simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.one_re,Complex.one_im,zero_div,neg_zero,mul_zero,zero_add,log_im]
  constructor <;> linarith [Complex.neg_pi_lt_arg s,Complex.arg_le_pi s,Real.pi_pos]

theorem kummerMoment_ne_zero {z : ℂ} (hz : 0<z.re) : kummerMoment 0 z ≠ 0 := by
  have pos (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) : 0 < (integrand 0 z v).re := by
    have s : (v:ℂ)+2*z ≠ 0 := fun h ↦ by have := hz.trans_le (real_lower (le_of_lt hv) le_rfl hz.le); simp [h] at this
    have realpow := Complex.ofReal_cpow (le_of_lt hv) (-(1/6:ℝ))
    simp only [ofReal_neg,ofReal_div,ofReal_one,ofReal_ofNat] at realpow
    simp only [integrand,base,exponent,Nat.cast_zero,sub_zero,ofReal_neg,ofReal_div,ofReal_one,ofReal_ofNat]
    rw [← realpow,← ofReal_mul,re_ofReal_mul]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _)) (sixth_pos s)
  have ip := (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun v hv ↦ (pos v hv).le)
    (momentInt hz 0).re).mpr (by
      rw [inter_eq_right.mpr (fun v hv ↦ Function.mem_support.mpr (pos v hv).ne')]
      simp)
  unfold kummerMoment; intro he
  change 0 < ∫ v in Ioi (0:ℝ), RCLike.re (integrand 0 z v) at ip
  rw [integral_re (momentInt hz 0),he] at ip
  exact (lt_irrefl _ ip)

theorem kummerMoment_origin {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 0)) (pos : ∀ᶠ i in l, 0 < (z i).re) :
    Tendsto (fun i ↦ kummerMoment 0 (z i)) l (𝓝 (Gamma (2/3))) := by
  have hg := GammaIntegral_convergent (s := (2/3:ℂ)) (by norm_num)
  let g (v : ℝ) := (Real.exp (-v):ℂ)*(v:ℂ)^(-(1/3:ℂ))
  have gi : IntegrableOn g (Ioi 0) := by
    simpa only [g,show (2/3:ℂ)-1= -(1/3:ℂ) by norm_num] using! hg
  have val : Gamma (2/3) = ∫ v in Ioi (0:ℝ), g v := by
    rw [Gamma_eq_integral (by norm_num),GammaIntegral]; norm_num [g]
  rw [val]
  refine tendsto_integral_filter_of_dominated_convergence _ (pos.mono fun i hi ↦ (momentInt hi 0).aestronglyMeasurable)
    ?_ gi.norm ?_
  · filter_upwards [pos] with i hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    change 0 < v at hv
    have lo : v ≤ ‖(v:ℂ)+2*z i‖ := le_trans (by simp [Complex.add_re]; linarith : v ≤ ((v:ℂ)+2*z i).re) (Complex.re_le_norm _)
    have ineq := Real.rpow_le_rpow_of_nonpos hv lo (by norm_num : -(1/6:ℝ)≤0)
    have half : (-(1/3:ℂ))= -(1/6:ℂ) + -(1/6:ℂ) := by norm_num
    simp only [integrand,base,g,exponent,Nat.cast_zero,sub_zero,half,Complex.cpow_add _ _ (ofReal_ne_zero.mpr hv.ne'),
      norm_mul,Complex.norm_cpow_real]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]; simpa using ineq
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have h := ((hz.const_mul 2).const_add (v:ℂ))
    simp only [mul_zero,add_zero] at h
    have l := (continuousAt_cpow_const (b := -(1/6:ℂ)) (ofReal_mem_slitPlane.mpr hv)).tendsto.comp h
    have q := l.const_mul (base v)
    have vn : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hv)
    have ve : (v:ℂ)^(-(1/3:ℂ)) = (v:ℂ)^(-(1/6:ℂ))*(v:ℂ)^(-(1/6:ℂ)) := by
      rw [← Complex.cpow_add _ _ vn]; norm_num
    dsimp only [g]; rw [ve]
    simpa [integrand,exponent,base,mul_assoc] using! q

end
end CubicTheta.Physical
end Helminen_PakStokes_KummerEquation

section Helminen_PakStokes_BetaGammaTransport
/-! A test-function version of the beta–gamma identity. It identifies an
ordinary ray sum of a scaled Euler kernel with a single Kummer integral. -/
namespace CubicTheta
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def betaAverage (a b : ℂ) (f : ℝ → ℂ) (r : ℝ) :=
  ∫ t in (0:ℝ)..1, (t:ℂ)^(a-1) * (1-(t:ℂ))^(b-1) * f (r*t)

private theorem beta_scale (a b : ℂ) (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ y in (0:ℝ)..r, (y:ℂ)^(a-1) * ((r:ℂ)-y)^(b-1) * f y) =
      (r:ℂ)^(a+b-1)*betaAverage a b f r := by
  have rn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have factor : (r:ℂ)^(a+b-1) = r*((r:ℂ)^(a-1)*(r:ℂ)^(b-1)) := by
    rw [show a+b-1=1+(a-1)+(b-1) by ring,cpow_add _ _ rn,cpow_add _ _ rn,cpow_one,mul_assoc]
  rw [betaAverage,factor,mul_assoc,← intervalIntegral.integral_const_mul,← real_smul,
    ← zero_div r, ← div_self hr.ne', ← intervalIntegral.integral_comp_div _ hr.ne',zero_div]
  rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [mul_div_cancel₀ _ hr.ne']
  rw [← mul_assoc ((r:ℂ)^(a-1)*(r:ℂ)^(b-1)),mul_mul_mul_comm,
    ← mul_cpow_ofReal_nonneg hr.le (div_pos hx.1 hr).le, ofReal_div,mul_div_cancel₀ _ rn,
    (by push_cast; rfl : (1:ℂ)-(x:ℂ)/r=↑(1-x/r)),
    ← mul_cpow_ofReal_nonneg hr.le (sub_nonneg.mpr ((div_le_one hr).mpr hx.2))]
  push_cast; rw [mul_sub,mul_one,mul_div_cancel₀ _ rn]

/-- With a+b=1, exponential averaging of f(vt) under a beta weight
reduces to gamma averaging of f(y). The two sides use actual integrals. -/
theorem beta_gamma_transport {a b : ℂ} (hab : a+b=1) (hb : 0 < b.re)
    (f : ℝ → ℂ)
    (hf : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y):ℂ)*(y:ℂ)^(a-1)*f y) (Ioi 0)) :
    (∫ v in Ioi (0:ℝ), (Real.exp (-v):ℂ)*betaAverage a b f v) =
    (∫ y in Ioi (0:ℝ), (Real.exp (-y):ℂ)*(y:ℂ)^(a-1)*f y) * Gamma b := by
  have hc := integral_posConvolution hf (GammaIntegral_convergent hb) (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at hc
  rw [Gamma_eq_integral hb,GammaIntegral,← hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have sc := beta_scale a b f hv
  rw [hab,sub_self,cpow_zero,one_mul] at sc
  dsimp only
  rw [← sc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have ex : (Real.exp (-v):ℂ) = (Real.exp (-y):ℂ)*(Real.exp (-(v-y)):ℂ) := by
    rw [← ofReal_mul,← Real.exp_add]; congr 2; ring
  dsimp only; rw [ex]; push_cast; ring

/-- The shape 5/6 is attached to the test variable, and 1/6 to its
complement. Consequently the two upper hypergeometric parameters differ. -/
def cubicBetaKernel (c : ℂ) (u : ℝ) : ℂ :=
  (Gamma (5/6)*Gamma (1/6))⁻¹ *
    betaAverage (5/6) (1/6) (fun y ↦ (1+(y:ℂ)/(2*c))^(-(1/6:ℂ))) u

private theorem kummer_integrable {d : ℂ} (hd : 0 ≤ d.re) :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-y):ℂ)*(y:ℂ)^((5/6:ℂ)-1)*
      (1+(y:ℂ)*d)^(-(1/6:ℂ))) (Ioi 0) := by
  have hg := GammaIntegral_convergent (s := (5/6:ℂ)) (by norm_num)
  have hpos (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : 1 ≤ (1+(y:ℂ)*d).re := by
    simp [Complex.add_re,Complex.mul_re,mul_nonneg (le_of_lt hy) hd]
  have cont : ContinuousOn (fun y : ℝ ↦ (1+(y:ℂ)*d)^(-(1/6:ℂ))) (Ioi 0) :=
    ContinuousOn.cpow (by fun_prop) continuousOn_const fun y hy ↦
      mem_slitPlane_iff.mpr (.inl (lt_of_lt_of_le zero_lt_one (hpos y hy)))
  apply hg.norm.mono'
  · exact hg.aestronglyMeasurable.mul (cont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have hn := (hpos y hy).trans (le_refl _)
  have bound := hn.trans (Complex.re_le_norm _)
  rw [show -(1/6:ℂ) = ((-(1/6:ℝ):ℝ):ℂ) by norm_num,Complex.norm_cpow_real]
  exact Real.rpow_le_one_of_one_le_of_nonpos bound (by norm_num)

theorem cubicBeta_raySum {c : ℂ} (hc : 0 < c.re) {p : ℝ} (hp : 0 < p) :
    raySum (cubicBetaKernel c) p =
      (Gamma (5/6))⁻¹ * ∫ y in Ioi (0:ℝ), (Real.exp (-y):ℂ)*(y:ℂ)^((5/6:ℂ)-1)*
        (1+(y:ℂ)/(2*c*p))^(-(1/6:ℂ)) := by
  let f (y : ℝ) := (1+(y:ℂ)/(2*c*p))^(-(1/6:ℂ))
  have hd : 0 ≤ ((2*c*p)⁻¹).re := by
    rw [Complex.inv_re]; apply div_nonneg _ (Complex.normSq_nonneg _)
    simp [Complex.mul_re]; positivity
  have hf := kummer_integrable hd
  simp only [← div_eq_mul_inv] at hf
  have tr := beta_gamma_transport (a := 5/6) (b := 1/6) (by norm_num) (by norm_num) f hf
  have sc (v : ℝ) : cubicBetaKernel c (v/p) =
      (Gamma (5/6)*Gamma (1/6))⁻¹ * betaAverage (5/6) (1/6) f v := by
    unfold cubicBetaKernel betaAverage f
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    push_cast
    rw [show (v:ℂ)/p*y/(2*c) = v*y/(2*c*p) by ring]
  unfold raySum
  simp only [sc,Complex.real_smul]
  simp_rw [mul_left_comm (b := (Gamma (5/6)*Gamma (1/6))⁻¹)]
  rw [integral_const_mul,tr]
  have hn : Gamma (1/6) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  dsimp [f]; field_simp

end
end CubicTheta
end Helminen_PakStokes_BetaGammaTransport

section Helminen_PakStokes_CubicEulerKernel
/-! Analyticity and the common unit bound for the same Euler kernel whose
ray sum is the physical Kummer integral in BetaGammaTransport. -/
namespace CubicTheta
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

private def weight (y : ℝ) : ℂ := (y:ℂ)^((5/6:ℂ)-1)*(1-(y:ℂ))^((1/6:ℂ)-1)
private abbrev μ := (volume : Measure ℝ).restrict (Ioc 0 1)
private def Z := Gamma (5/6)*Gamma (1/6)
private def avg (z : ℂ) := Z⁻¹ * ∫ y, weight y * (1+z*y)^(-(1/6:ℂ)) ∂μ
private def domain := {z : ℂ | -(1/2:ℝ) < z.re}

private theorem wInt : Integrable weight μ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (betaIntegral_convergent (u := 5/6) (v := 1/6) (by norm_num) (by norm_num))

private theorem mass : ∫ y, weight y ∂μ = Z := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change betaIntegral (5/6) (1/6) = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    show (5/6:ℂ)+1/6 = 1 by norm_num,Gamma_one,div_one]; rfl

private theorem absMass : (∫ y, ‖weight y‖ ∂μ) = ‖Z‖ := by
  have eqmass : ((∫ y, ‖weight y‖ ∂μ : ℝ):ℂ) = Z := by
    rw [← integral_complex_ofReal,← mass]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    have a (r : ℝ) (hr : 0 ≤ r) (d : ℝ) : ((r^d:ℝ):ℂ) = (r:ℂ)^(d:ℂ) :=
      Complex.ofReal_cpow hr d
    have we : weight y = ((y^((5/6:ℝ)-1)*(1-y)^((1/6:ℝ)-1):ℝ):ℂ) := by
      unfold weight; rw [ofReal_mul,a _ hy.1.le,a _ (sub_nonneg.mpr hy.2)]; push_cast; rfl
    rw [we,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))]
  rw [← eqmass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]

private theorem base_re {z : ℂ} (hz : z ∈ domain) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    1/2 ≤ (1+z*y).re := by
  change -(1/2:ℝ) < z.re at hz
  simp only [Complex.add_re,one_re,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  nlinarith [mul_nonneg (show 0 ≤ z.re+1/2 by linarith) hy.1.le,hy.2]

private theorem avgAnalytic : AnalyticOnNhd ℂ avg domain := by
  have op : IsOpen domain := isOpen_lt continuous_const continuous_re
  apply DifferentiableOn.analyticOnNhd _ op
  intro z hz
  let p : ℂ := -(1/6)
  let f (u : ℂ) (y : ℝ) := weight y*(1+u*y)^p
  let df (u : ℂ) (y : ℝ) := weight y*((y:ℂ)*p*(1+u*y)^(p-1))
  have slit (u) (hu : u ∈ domain) (y) (hy : y ∈ Ioc (0:ℝ) 1) : 1+u*y ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inl (lt_of_lt_of_le (by norm_num) (base_re hu hy)))
  have cc (u) (hu : u ∈ domain) (e : ℂ) :
      ContinuousOn (fun y : ℝ ↦ (1+u*y)^e) (Ioc 0 1) :=
    ContinuousOn.cpow (by fun_prop) continuousOn_const (slit u hu)
  have bound (u) (hu : u ∈ domain) (y) (hy : y ∈ Ioc (0:ℝ) 1) (r : ℝ) (hr : r ≤ 0) :
      ‖(1+u*y)^(r:ℂ)‖ ≤ (1/2:ℝ)^r := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) ((base_re hu hy).trans (Complex.re_le_norm _)) hr
  have meas (u) (hu : u ∈ domain) : AEStronglyMeasurable (f u) μ :=
    wInt.aestronglyMeasurable.mul ((cc u hu _).aestronglyMeasurable measurableSet_Ioc)
  have hInt : Integrable (f z) μ := by
    apply (wInt.norm.mul_const ((1/2:ℝ)^(-(1/6:ℝ)))).mono' (meas z hz)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    simpa [f,p,norm_mul] using
      mul_le_mul_of_nonneg_left (bound z hz y hy (-(1/6:ℝ)) (by norm_num)) (norm_nonneg (weight y))
  have dm : AEStronglyMeasurable (df z) μ := wInt.aestronglyMeasurable.mul
    (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul (cc z hz _)).aestronglyMeasurable measurableSet_Ioc)
  have derivative := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
    (bound := fun y ↦ ‖weight y‖*(‖p‖*(1/2:ℝ)^(-(7/6:ℝ)))) (op.mem_nhds hz)
    (eventually_of_mem (op.mem_nhds hz) meas) hInt dm
  have h := derivative (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy u hu
    have hy' : ‖(y:ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hy.1.le] using hy.2
    have hp : p-1 = ((-(7/6:ℝ):ℝ):ℂ) := by norm_num [p]
    simp only [df,norm_mul,hp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hy')
      (bound u hu y hy _ (by norm_num)) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (wInt.norm.mul_const _) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy u hu
      have d : HasDerivAt (fun w : ℂ ↦ 1+w*y) (y:ℂ) u := by
        simpa using ((hasDerivAt_id u).mul_const (y:ℂ)).const_add 1
      simpa [f,df,mul_assoc,mul_comm,mul_left_comm] using (d.cpow_const (c := p) (slit u hu y hy)).const_mul (weight y))
  exact (h.2.const_mul Z⁻¹).differentiableAt.differentiableWithinAt

private theorem ray_eq (c : ℂ) (u : ℝ) : cubicBetaKernel c u = avg (u/(2*c)) := by
  unfold cubicBetaKernel betaAverage avg
  rw [intervalIntegral.integral_of_le zero_le_one]; congr 1
  apply setIntegral_congr_fun measurableSet_Ioc; intro y _
  unfold weight; push_cast; ring_nf

private theorem inv_re_nonneg {c : ℂ} (hc : 0 < c.re) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((u:ℂ)/(2*c)).re := by
  rw [div_eq_mul_inv,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,Complex.inv_re]
  apply mul_nonneg hu (div_nonneg _ (normSq_nonneg _)); simp; positivity

theorem cubicBeta_analytic {c : ℂ} (hc : 0 < c.re) :
    AnalyticOnNhd ℝ (cubicBetaKernel c) (Ici 0) := by
  let L : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℂ ℂ) (2*c)⁻¹).restrictScalars ℝ |>.comp ofRealCLM
  have e : cubicBetaKernel c = avg ∘ L := funext fun x ↦ by simp [ray_eq,L,div_eq_mul_inv,mul_comm]
  rw [e]; intro u hu
  have hd : (u:ℂ)/(2*c) ∈ domain := lt_of_lt_of_le (by norm_num) (inv_re_nonneg hc hu)
  have eq : L u = (u:ℂ)/(2*c) := by simp [L,div_eq_mul_inv,mul_comm]
  exact ((avgAnalytic _ (eq ▸ hd)).restrictScalars (𝕜 := ℝ)).comp (L.analyticAt u)

theorem cubicBeta_zero (c : ℂ) : cubicBetaKernel c 0 = 1 := by
  rw [ray_eq]; simp only [ofReal_zero,zero_div,avg,zero_mul,add_zero,one_cpow,mul_one,mass]
  apply inv_mul_cancel₀
  exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num)) (Gamma_ne_zero_of_re_pos (by norm_num))

theorem cubicBeta_bound {c : ℂ} (hc : 0 < c.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖cubicBetaKernel c u‖ ≤ 1 := by
  rw [ray_eq,avg,norm_mul,norm_inv]
  have h : ‖∫ y, weight y*(1+((u:ℂ)/(2*c))*y)^(-(1/6:ℂ)) ∂μ‖ ≤ ‖Z‖ := by
    rw [← absMass]; apply norm_integral_le_of_norm_le wInt.norm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [norm_mul]; apply mul_le_of_le_one_right (norm_nonneg _)
    rw [show -(1/6:ℂ) = ((-(1/6:ℝ):ℝ):ℂ) by norm_num,Complex.norm_cpow_real]
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
    apply le_trans _ (Complex.re_le_norm _)
    simp [Complex.add_re,Complex.mul_re,mul_nonneg (inv_re_nonneg hc hu) hy.1.le]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))

end
end CubicTheta
end Helminen_PakStokes_CubicEulerKernel

section Helminen_PakStokes_LaplaceWaveJets
/-! Real-axis derivatives of a bounded-kernel Laplace wave. Each derivative
differentiates either the exponential, the real power, or the Laplace moment. -/
namespace CubicTheta
namespace LaplaceWave
open Set Complex MeasureTheory Filter
open scoped Topology
noncomputable section

def moment (F : ℝ → ℂ) (m : ℕ) (x : ℝ) :=
  ∫ u in Ioi (0:ℝ), weighted x (fun v ↦ v^m • F v) u

private theorem kernel_growth (F : ℝ → ℂ) (hb : ∀ u > 0, ‖F u‖ ≤ 1) (m : ℕ) :
    ∀ u > 0, ‖u^m • F u‖ ≤ m.factorial*Real.exp (1*u) := by
  intro u hu
  rw [one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hu.le _)]
  apply (mul_le_of_le_one_right (pow_nonneg hu.le _) (hb u hu)).trans
  simpa only [mul_comm] using
    (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp (Real.pow_div_factorial_le_exp u hu.le m)

theorem deriv_moment {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0)) (hb : ∀ u > 0, ‖F u‖ ≤ 1)
    (m : ℕ) {x : ℝ} (hx : 2<x) : HasDerivAt (moment F m) (-moment F (m+1) x) x := by
  have h := rawLaplace_deriv ((continuous_pow m).continuousOn.smul hc) (kernel_growth F hb m) (x := x) (by linarith)
  convert! h using 1
  unfold moment
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi; intro u _
  simp [weighted,pow_succ,mul_comm,mul_left_comm]

/-- A budget uniform in the mode only needs a common polynomial loss in x.
All x ≥ 1 share the same moment bounds. -/
theorem norm_moment {F : ℝ → ℂ} (hb : ∀ u > 0, ‖F u‖ ≤ 1) (m : ℕ) {x : ℝ} (hx : 1≤x) :
    ‖moment F m x‖ ≤ m.factorial := by
  have ev : (∫ u in Ioi (0:ℝ), u^m * Real.exp (-u)) = m.factorial := by
    simpa [Real.Gamma_nat_eq_factorial] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m:ℝ)+1) (by positivity) (by norm_num : (0:ℝ)<1)
  have hint : IntegrableOn (fun u : ℝ ↦ u^m * Real.exp (-u)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [ev]; positivity)
  rw [← ev]
  apply norm_integral_le_of_norm_le hint
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  change 0 < u at hu
  simp only [weighted,smul_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (le_of_lt hu) m)]
  have hr := Real.exp_le_exp.mpr (show -(x*u) ≤ -u by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (le_of_lt hu)])
  calc _ ≤ Real.exp (-(x*u))*u^m := mul_le_of_le_one_right (by positivity) (hb u hu)
       _ ≤ _ := by rw [mul_comm]; gcongr

/-- The amplitude after removing exp(-cx) from the jth ordinary derivative
of x^d exp(-cx) times the mth Laplace moment. -/
def amplitude (F : ℝ → ℂ) (c : ℂ) : ℕ → ℝ → ℕ → ℝ → ℂ
  | 0,d,m,x => x^d • moment F m x
  | j+1,d,m,x => (-c)*amplitude F c j d m x +
      (d:ℂ)*amplitude F c j (d-1) m x - amplitude F c j d (m+1) x

def wave (F : ℝ → ℂ) (c : ℂ) (j : ℕ) (d : ℝ) (m : ℕ) (x : ℝ) :=
  Complex.exp (-c*x)*amplitude F c j d m x

theorem deriv_wave {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0)) (hb : ∀ u > 0, ‖F u‖ ≤ 1)
    (c : ℂ) (j : ℕ) (d : ℝ) (m : ℕ) {x : ℝ} (hx : 2<x) :
    HasDerivAt (wave F c j d m) (wave F c (j+1) d m x) x := by
  induction j generalizing d m with
  | zero =>
    have he := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)).cexp
    have hd := (Real.hasDerivAt_rpow_const (p := d) (Or.inl (by linarith : x ≠ 0))).ofReal_comp
    have h := he.mul (hd.mul (deriv_moment hc hb m hx))
    convert! h using 1; simp [wave,amplitude,Complex.real_smul]; ring
  | succ j ih =>
    have next (l : ℕ) (y : ℝ) : wave F c (l+1) d m y =
        (-c)*wave F c l d m y + (d:ℂ)*wave F c l (d-1) m y - wave F c l d (m+1) y := by
      simp [wave,amplitude]; ring
    have h := (((ih d m).const_mul (-c)).add ((ih (d-1) m).const_mul (d:ℂ))).sub (ih d (m+1))
    simpa only [Pi.sub_apply,Pi.add_apply,show wave F c (j+1) d m = _ from funext (next j),next (j+1)] using! h

def boundConst : ℕ → ℝ → ℕ → ℝ
  | 0,_,m => m.factorial
  | j+1,d,m => boundConst j d m + |d| *boundConst j (d-1) m + boundConst j d (m+1)

private theorem bound_nonneg (j : ℕ) (d : ℝ) (m : ℕ) : 0 ≤ boundConst j d m := by
  induction j generalizing d m with
  | zero => simp [boundConst]
  | succ j ih => exact add_nonneg (add_nonneg (ih ..) (mul_nonneg (abs_nonneg _) (ih ..))) (ih ..)

theorem amplitude_bound {F : ℝ → ℂ} (hb : ∀ u > 0, ‖F u‖ ≤ 1)
    (c : ℂ) (j : ℕ) (d : ℝ) (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖amplitude F c j d m x‖ ≤ boundConst j d m * (1+‖c‖)^j * x^d := by
  have xp := zero_lt_one.trans_le hx
  induction j generalizing d m with
  | zero =>
    simp only [amplitude,boundConst,pow_zero,mul_one,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos xp d)]
    rw [mul_comm]; gcongr; exact norm_moment hb m hx
  | succ j ih =>
    let L := 1+‖c‖
    have le : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg c]
    have pow : L^j ≤ L^(j+1) := pow_le_pow_right₀ le (Nat.le_succ j)
    have cp : ‖c‖*L^j ≤ L^(j+1) := by rw [pow_succ']; gcongr; dsimp [L]; linarith
    have xp' : x^(d-1) ≤ x^d := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    unfold amplitude
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_add_le ..) (le_refl _)).trans
    rw [norm_mul,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih d m) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (d-1) m) (abs_nonneg _))) (ih d (m+1))).trans
    change ‖c‖*(boundConst j d m*L^j*x^d)+|d| *(boundConst j (d-1) m*L^j*x^(d-1))+
      boundConst j d (m+1)*L^j*x^d ≤ _ * L^(j+1)*x^d
    rw [show ‖c‖*(boundConst j d m*L^j*x^d) = boundConst j d m*(‖c‖*L^j)*x^d by ring]
    rw [show boundConst (j+1) d m = boundConst j d m + |d| * boundConst j (d-1) m + boundConst j d (m+1) by rfl,
      show |d| *(boundConst j (d-1) m*L^j*x^(d-1)) = (|d| *boundConst j (d-1) m)*L^j*x^(d-1) by ring]
    simp only [add_mul]
    have h0 := bound_nonneg j d m
    have h1 := bound_nonneg j (d-1) m
    have h2 := bound_nonneg j d (m+1)
    have hL : 0 ≤ L := zero_le_one.trans le
    gcongr

/-- The leading term of every jet follows from the same real moment
representation. Both terms where the derivative misses the exponential
gain a factor 1/x. -/
theorem amplitude_limit {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0))
    (hz : ContinuousAt F 0) (hb : ∀ u > 0, ‖F u‖ ≤ 1)
    (c : ℂ) (j : ℕ) (d : ℝ) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x^((m:ℝ)+1-d) • amplitude F c j d m x) atTop
      (𝓝 ((-c)^j * ((m.factorial:ℝ) • F 0))) := by
  induction j generalizing d m with
  | zero =>
    have h := raySum_leading ((continuous_pow m).continuousOn.smul hc) (by norm_num : (0:ℝ)≤1)
      (kernel_growth F hb m) hz (Eventually.of_forall fun _ ↦ rfl)
    simp only [pow_zero,one_mul]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [raySum_eq_weighted _ hx,amplitude,moment,smul_smul,smul_smul,← Real.rpow_add hx]
    congr 1; rw [sub_add_cancel,Real.rpow_add hx,Real.rpow_natCast,Real.rpow_one]
  | succ j ih =>
    let v := (m:ℝ)+1-d
    have down {f : ℝ → ℂ} {z : ℂ} (h : Tendsto (fun x : ℝ ↦ x^(v+1) • f x) atTop (𝓝 z)) :
        Tendsto (fun x : ℝ ↦ x^v • f x) atTop (𝓝 0) := by
      have inv := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)
      have q := inv.smul h
      rw [zero_smul] at q
      apply q.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [smul_smul,← Real.rpow_add hx,show -(1:ℝ)+(v+1)=v by ring]
    have h1 := down (f := amplitude F c j (d-1) m)
      (by simpa only [v,show (m:ℝ)+1-(d-1)=(m:ℝ)+1-d+1 by ring] using ih (d-1) m)
    have h2 := down (f := amplitude F c j d (m+1))
      (by simpa only [v,Nat.cast_add,Nat.cast_one,show (m:ℝ)+1+1-d=(m:ℝ)+1-d+1 by ring] using ih d (m+1))
    have h := (((ih d m).const_mul (-c)).add (h1.const_mul (d:ℂ))).sub h2
    rw [mul_zero,add_zero,sub_zero,← mul_assoc,← pow_succ'] at h
    apply h.congr
    intro x
    simp only [amplitude,smul_sub,smul_add,mul_smul_comm,v]
def cubicRate (a : ℂ) (n : ℕ+) : ℂ := ((n:ℝ)^(3/2:ℝ) : ℝ)*a

/-- Every fixed order of cubic-wave derivatives is an absolutely summable
expansion, with a single x² loss independent of the derivative order. A bounded
mode prefactor can absorb n^(-1/4) and its constant can be taken outside. -/
def cubicJet (a : ℂ) (ha : 0 < a.re) (F : ℕ+ → ℝ → ℂ)
    (hb : ∀ n u, 0<u → ‖F n u‖ ≤ 1) (pref : ℕ+ → ℂ) (hpre : ∀ n, ‖pref n‖ ≤ 1)
    (j : ℕ) : WaveExpansion ℕ+ where
  rate := cubicRate a
  amplitude := fun n x ↦ pref n * amplitude (F n) (cubicRate a n) j (3/2) 0 x
  loss := 2
  budget := fun n ↦ (boundConst j (3/2) 0*(1+‖a‖)^j)*
    ((n:ℝ)^(2*j)*Real.exp (-a.re*n))
  re_nonneg := fun n ↦ by simp [cubicRate]; positivity
  budget_nonneg := fun n ↦ by have := bound_nonneg j (3/2) 0; positivity
  summable_budget := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul (2*j) ha).subtype (fun n ↦ 0<n)
    exact h.mul_left _
  bound := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx n
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast n.property
    have hn0 : 0 ≤ (n:ℝ) := by positivity
    have nlo : (n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)≤3/2)
    have nhi : (n:ℝ)^(3/2:ℝ) ≤ (n:ℝ)^2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (3/2:ℝ)≤2)
    have xhi : x^(3/2:ℝ) ≤ x^2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3/2:ℝ)≤2)
    have normc : 1+‖cubicRate a n‖ ≤ (1+‖a‖)*(n:ℝ)^2 := by
      rw [cubicRate,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right nhi (norm_nonneg a),sq_nonneg ((n:ℝ)-1)]
    have damp : 1 ≤ Real.exp (-a.re*n)*Real.exp (cubicRate a n).re := by
      rw [← Real.exp_add,Real.one_le_exp_iff]; simp [cubicRate]
      nlinarith [mul_le_mul_of_nonneg_right nlo ha.le]
    let C := boundConst j (3/2) 0
    have hC : 0 ≤ C := bound_nonneg ..
    rw [norm_mul]
    calc _ ≤ ‖amplitude (F n) (cubicRate a n) j (3/2) 0 x‖ :=
           mul_le_of_le_one_left (norm_nonneg _) (hpre n)
         _ ≤ _ := amplitude_bound (hb n) _ _ _ _ hx
         _ ≤ C*((1+‖a‖)*(n:ℝ)^2)^j*x^2 := by
           dsimp [C]; gcongr
         _ ≤ (C*((1+‖a‖)*(n:ℝ)^2)^j*x^2) *
               (Real.exp (-a.re*n)*Real.exp (cubicRate a n).re) :=
           le_mul_of_one_le_right (by positivity) damp
         _ = _ := by simp only [mul_pow,← pow_mul]; dsimp [C]; ring

theorem cubicJet_derivatives (a : ℂ) (ha : 0 < a.re) (F : ℕ+ → ℝ → ℂ)
    (hc : ∀ n, ContinuousOn (F n) (Ioi 0)) (hb : ∀ n u, 0<u → ‖F n u‖ ≤ 1)
    (pref : ℕ+ → ℂ) (hpre : ∀ n, ‖pref n‖ ≤ 1) (j : ℕ) :
    iteratedDeriv j (cubicJet a ha F hb pref hpre 0).value =ᶠ[atTop]
      (cubicJet a ha F hb pref hpre j).value := by
  apply WaveExpansion.iteratedDeriv_value
  intro l
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx n
  have h := (deriv_wave (hc n) (hb n) (cubicRate a n) l (3/2) 0 hx).const_mul (pref n)
  simpa only [WaveExpansion.term,cubicJet,wave,mul_left_comm] using h

end
end LaplaceWave
end CubicTheta
end Helminen_PakStokes_LaplaceWaveJets

section Helminen_PakStokes_CubicKummerJets
/-! The positive-ray cubic Kummer waves form differentiable, absolutely
summable expansions at every order, for either complex action direction. -/
namespace CubicTheta.LaplaceWave
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def kummerFactor (c : ℂ) (p : ℝ) :=
  (Gamma (5/6))⁻¹ * ∫ y in Ioi (0:ℝ), (Real.exp (-y):ℂ)*(y:ℂ)^((5/6:ℂ)-1)*
    (1+(y:ℂ)/(2*c*p))^(-(1/6:ℂ))

private theorem rate_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ+) : 0 < (cubicRate a n).re := by
  simp [cubicRate]
  have hp : 0 < (n:ℝ) := by exact_mod_cast n.property
  positivity

def modeFactor (n : ℕ+) : ℂ := ((n:ℝ)^(-(1/4:ℝ)) : ℝ)

private theorem modeFactor_bound (n : ℕ+) : ‖modeFactor n‖ ≤ 1 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast n.property
  simp only [modeFactor,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

def kummerJet (a : ℂ) (ha : 0 < a.re) (j : ℕ) :=
  cubicJet a ha (fun n ↦ cubicBetaKernel (cubicRate a n))
    (fun n _ hu ↦ cubicBeta_bound (rate_pos ha n) hu.le) modeFactor modeFactor_bound j

def kummerTerm (a : ℂ) (x : ℝ) (n : ℕ+) : ℂ :=
  Complex.exp (-cubicRate a n*x) * (modeFactor n *
    ((x^(1/2:ℝ) : ℝ) * kummerFactor (cubicRate a n) x))

def kummerSum (a : ℂ) (x : ℝ) := ∑' n : ℕ+, kummerTerm a x n

theorem kummerJet_term {a : ℂ} (ha : 0<a.re) {x : ℝ} (hx : 0<x) (n : ℕ+) :
    (kummerJet a ha 0).term x n = kummerTerm a x n := by
  unfold kummerTerm
  have eqn := (cubicBeta_raySum (rate_pos ha n) hx).symm
  change kummerFactor (cubicRate a n) x = _ at eqn
  rw [eqn,raySum_eq_weighted _ hx]
  simp only [WaveExpansion.term,kummerJet,cubicJet,amplitude,moment,Complex.real_smul,
    pow_zero,one_smul]
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add hx,Real.rpow_one,Complex.ofReal_mul]
  ring

theorem kummerJet_value {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    (kummerJet a ha 0).value x = kummerSum a x := tsum_congr (kummerJet_term ha hx)

theorem kummerJet_term_deriv {a : ℂ} (ha : 0<a.re) (j : ℕ) {x : ℝ} (hx : 2<x) (n : ℕ+) :
    HasDerivAt (fun y ↦ (kummerJet a ha j).term y n) ((kummerJet a ha (j+1)).term x n) x := by
  have hc := rate_pos ha n
  have h := (deriv_wave ((cubicBeta_analytic hc).continuousOn.mono Ioi_subset_Ici_self)
    (fun _ hu ↦ cubicBeta_bound hc hu.le) (cubicRate a n) j (3/2) 0 hx).const_mul (modeFactor n)
  simpa only [WaveExpansion.term,kummerJet,cubicJet,wave,mul_left_comm] using! h

/-- All real derivatives of the actual Kummer-integral series are computed
by termwise differentiation. Only positivity of the real action is required. -/
theorem kummerSum_derivatives {a : ℂ} (ha : 0 < a.re) (j : ℕ) :
    iteratedDeriv j (kummerSum a) =ᶠ[atTop] (kummerJet a ha j).value := by
  have jets := cubicJet_derivatives a ha _ (fun n ↦
    (cubicBeta_analytic (rate_pos ha n)).continuousOn.mono Ioi_subset_Ici_self)
    (fun n _ hu ↦ cubicBeta_bound (rate_pos ha n) hu.le) modeFactor modeFactor_bound j
  filter_upwards [jets,eventually_gt_atTop (0:ℝ)] with x hj hx
  refine Eq.trans ?_ hj
  have near : kummerSum a =ᶠ[𝓝 x] (kummerJet a ha 0).value :=
    (lt_mem_nhds hx).mono fun _ hy ↦ (kummerJet_value ha hy).symm
  exact near.iteratedDeriv_eq j

/-- The D_p = -d/dp convention in the manuscript cancels the sign (-1)^j. -/
theorem kummer_mode_jet_ratio {c : ℂ} (hc : 0 < c.re) (j : ℕ) :
    Tendsto (fun x : ℝ ↦ amplitude (cubicBetaKernel c) c j (3/2) 0 x /
      amplitude (cubicBetaKernel c) c 0 (3/2) 0 x) atTop (𝓝 ((-c)^j)) := by
  have anal := cubicBeta_analytic hc
  have h (l : ℕ) := amplitude_limit (anal.continuousOn.mono Ioi_subset_Ici_self)
    ((anal 0 (mem_Ici.mpr le_rfl)).continuousAt) (fun u hu ↦ cubicBeta_bound hc hu.le) c l (3/2) 0
  simp only [Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,one_smul,cubicBeta_zero,mul_one] at h
  have q := (h j).div (h 0) (by simp)
  simp only [pow_zero,div_one] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Complex.real_smul,Pi.div_apply]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne')]

end
end CubicTheta.LaplaceWave
end Helminen_PakStokes_CubicKummerJets

section Helminen_PakStokes_PhysicalKummer
/-! Compare the positive-temperature Airy contour with the exact Kummer and
Euler integrals on X=hr. The normalization is fixed by the value at zero. -/
namespace CubicTheta.Physical
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section

private lemma cpow_mul_branch {a b r : ℂ}
    (h : Complex.arg a + Complex.arg b ∈ Set.Ioc (-Real.pi) Real.pi) :
    (a * b) ^ r = a ^ r * b ^ r := by
  by_cases ha : a = 0
  · subst a
    by_cases hr : r = 0 <;> simp [hr]
  by_cases hb : b = 0
  · subst b
    by_cases hr : r = 0 <;> simp [hr]
  simp only [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
    Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb]
  rw [Complex.log_mul ha hb h, add_mul, Complex.exp_add]

def radialAction : ℂ := ⟨Real.sqrt 2/3,-Real.sqrt 2/3⟩
private abbrev d := radialAction
private theorem dpos : 0 < d.re := by unfold d radialAction; simp
private theorem action_sq : 9*d^2=4*h^3 := by
  have s := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have t := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  apply Complex.ext <;> norm_num [d,radialAction,h,pow_succ,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [congrArg (fun y : ℝ ↦ y*Real.sqrt 3) s]

def radialFrequency (x : ℝ) := d*((x^(3/2:ℝ):ℝ):ℂ)
private abbrev Z := radialFrequency
private def D (x : ℝ) := (3/2:ℂ)*d*((x^(1/2:ℝ):ℝ):ℂ)
private def DD (x : ℝ) := (3/4:ℂ)*d*((x^(-(1/2:ℝ)):ℝ):ℂ)
private theorem dz {x : ℝ} (hx : 0<x) : HasDerivAt Z (D x) x := by
  have h := ((Real.hasDerivAt_rpow_const (p := 3/2) (Or.inl hx.ne')).ofReal_comp).const_mul d
  convert! h using 1; norm_num [D]; ring
private theorem ddz {x : ℝ} (hx : 0<x) : HasDerivAt D (DD x) x := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl hx.ne')).ofReal_comp).const_mul ((3/2:ℂ)*d)
  convert! h using 1; norm_num [DD]; ring
private theorem zpos {x : ℝ} (hx : 0<x) : 0 < (Z x).re := by
  simp only [Z,radialFrequency,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]; exact mul_pos dpos (Real.rpow_pos_of_pos hx _)

private theorem scales {x : ℝ} (hx : 0<x) :
    D x ^ 2 = h^3*x ∧ 3*Z x*DD x = D x ^ 2 := by
  have half : (x^(1/2:ℝ))^2 = x := by rw [sq,← Real.rpow_add hx]; norm_num
  have full : x^(3/2:ℝ)*x^(-(1/2:ℝ)) = x := by rw [← Real.rpow_add hx]; norm_num
  have h1 : ((x^(1/2:ℝ):ℝ):ℂ)^2 = x := by exact_mod_cast half
  have h2 : ((x^(3/2:ℝ):ℝ):ℂ)*((x^(-(1/2:ℝ)):ℝ):ℂ) = x := by exact_mod_cast full
  constructor
  · unfold D; rw [mul_pow,h1]; linear_combination (x:ℂ)/4 * action_sq
  · unfold D DD Z radialFrequency; rw [mul_pow,h1]; linear_combination (9/4:ℂ)*d^2 * h2

private def U (z : ℂ) := Complex.exp (-z)*kummerMoment 0 z
private def V (z : ℂ) := Complex.exp (-z)*(-kummerMoment 0 z-kummerMoment 1 z/3)
private def W (z : ℂ) := Complex.exp (-z)*(kummerMoment 0 z+2*kummerMoment 1 z/3+7*kummerMoment 2 z/9)

private theorem dU {z : ℂ} (hz : 0<z.re) : HasDerivAt U (V z) z := by
  have h := ((hasDerivAt_id z).neg.cexp).mul (kummerMoment_deriv hz 0)
  convert! h using 1; norm_num [V,exponent]; ring
private theorem dV {z : ℂ} (hz : 0<z.re) : HasDerivAt V (W z) z := by
  have h := ((hasDerivAt_id z).neg.cexp).mul
    ((kummerMoment_deriv hz 0).neg.sub ((kummerMoment_deriv hz 1).div_const 3))
  convert! h using 1; norm_num [W,exponent]; ring
private theorem zODE {z : ℂ} (hz : 0<z.re) : 3*z*(W z-U z)+V z=0 := by
  unfold U V W
  linear_combination Complex.exp (-z) * kummerMoment_equation hz

private def Y (x : ℝ) := U (Z x)
private def Y' (x : ℝ) := V (Z x)*D x

private theorem dY {x : ℝ} (hx : 0<x) : HasDerivAt Y (Y' x) x := by
  simpa only [Y,Y',Function.comp_def,mul_comm] using! (dU (zpos hx)).scomp x (dz hx)
private theorem ddY {x : ℝ} (hx : 0<x) : HasDerivAt Y' (h^3*x*Y x) x := by
  have h := ((dV (zpos hx)).scomp x (dz hx)).mul (ddz hx)
  convert! h using 1
  have e := zODE (zpos hx)
  have sc := scales hx
  simp only [Function.comp_apply,smul_eq_mul]
  unfold Y
  rw [← sc.1]
  linear_combination -DD x * e + (U (Z x)-W (Z x)) * (-sc.2)

private theorem decayExp (s : ℝ) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-Z x)*((x^s:ℝ):ℂ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x : ℝ ↦ x^s*Real.exp (-d.re*x))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hxp := zero_lt_one.trans_le hx
    have hpow : x ≤ x^(3/2:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)≤3/2)
    simp only [norm_mul,norm_exp,neg_re,Z,radialFrequency,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hxp _)]
    rw [mul_comm]; gcongr; nlinarith [mul_le_mul_of_nonneg_left hpow dpos.le]
  exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ dpos

private theorem boundedM (j : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ ‖kummerMoment j (Z x)‖) := by
  refine ⟨(∫ v in Ioi (0:ℝ), ‖base v‖)*d.re^exponent j,eventually_map.2 ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  apply moment_bound_on_halfplane dpos
  change d.re ≤ (d*↑(x^(3/2:ℝ))).re
  simp; exact le_mul_of_one_le_right dpos.le (Real.one_le_rpow hx (by norm_num))

private theorem decY : Tendsto Y atTop (𝓝 0) := by
  have q := (decayExp 0).zero_mul_isBoundedUnder_le (boundedM 0)
  change Tendsto (fun x ↦ Complex.exp (-Z x)*kummerMoment 0 (Z x)) _ _
  simpa using q

private theorem decY' : Tendsto Y' atTop (𝓝 0) := by
  have h0 := (decayExp (1/2)).zero_mul_isBoundedUnder_le (boundedM 0)
  have h1 := (decayExp (1/2)).zero_mul_isBoundedUnder_le (boundedM 1)
  have lim := (h0.neg.sub (h1.div_const 3)).const_mul ((3/2:ℂ)*d)
  simp only [neg_zero,zero_div,sub_zero,mul_zero] at lim
  apply lim.congr; intro x
  dsimp [Y',V,D]; ring

private theorem atOrigin : Tendsto Y (𝓝[>] 0) (𝓝 (Gamma (2/3))) := by
  have hz : Tendsto Z (𝓝[>] 0) (𝓝 0) := by
    have cp : Continuous Z := by unfold Z radialFrequency; fun_prop (disch := norm_num)
    have l := (cp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [show Z 0 = 0 by simp [Z,radialFrequency,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]] at l
  have h := (Complex.continuous_exp.tendsto (0:ℂ)).comp (by simpa using hz.neg : Tendsto (fun x ↦ -Z x) _ (𝓝 0))
  change Tendsto (fun x ↦ Complex.exp (-Z x)*kummerMoment 0 (Z x)) _ _
  simpa using h.mul (kummerMoment_origin hz (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ zpos hx))

/-- Equality of the actual Poisson Airy contour with a recessive Kummer
integral. The constant is expressed through their values at the origin. -/
theorem physical_contour_kummer {x : ℝ} (hx : 0<x) :
    airyContour (h*x) = airyContour 0 / Gamma (2/3) *
      (Complex.exp (-radialFrequency x)*kummerMoment 0 (radialFrequency x)) := by
  let C := airyContour 0 / Gamma (2/3)
  have gn : Gamma (2/3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have cn : C ≠ 0 := div_ne_zero origin_nonzero gn
  apply identify_physical_contour (fun y ↦ C*Y y) (fun y ↦ C*Y' y)
    (fun y hy ↦ (dY hy).const_mul C) _ _ _ _ _ x hx
  · intro y hy; convert! (ddY hy).const_mul C using 1; ring
  · simpa using decY.const_mul C
  · simpa using decY'.const_mul C
  · intro y hy; exact mul_ne_zero cn (mul_ne_zero (Complex.exp_ne_zero _) (kummerMoment_ne_zero (zpos hy)))
  · simpa [C,gn] using atOrigin.const_mul C

/-- The branch check needed to pass from the recessive integral to the same
Kummer factor that occurs in the differentiated series. Both factors in the
product have positive real part. -/
theorem kummerMoment_factor {c : ℂ} (hc : 0<c.re) {p : ℝ} (hp : 0<p) :
    kummerMoment 0 (c*p) = (2*c*p)^(-(1/6:ℂ))*Gamma (5/6)*LaplaceWave.kummerFactor c p := by
  have den : 0 < (2*c*p).re := by simp; positivity
  have dn : 2*c*p ≠ 0 := fun hh ↦ by simp [hh] at den
  have gn : Gamma (5/6) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  unfold LaplaceWave.kummerFactor
  rw [mul_assoc _ (Gamma _),← mul_assoc (Gamma _),mul_inv_cancel₀ gn,one_mul,← integral_const_mul]
  unfold kummerMoment
  apply setIntegral_congr_fun measurableSet_Ioi; intro v hv
  let f := 1+(v:ℂ)/(2*c*p)
  have fp : 0 < f.re := by
    dsimp [f]; rw [div_eq_mul_inv,Complex.mul_re,Complex.inv_re]
    simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt hv) (div_nonneg den.le (normSq_nonneg _)))
  have branch := cpow_mul_branch (a := 2*c*p) (b := f) (r := -(1/6:ℂ)) (by
    have h1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl den))
    have h2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl fp))
    constructor <;> linarith)
  have eqn : (2*c*p)*f = (v:ℂ)+2*(c*p) := by unfold f; rw [mul_add,mul_one,mul_div_cancel₀ _ dn]; ring
  rw [eqn] at branch
  change base v * ((v:ℂ)+2*(c*p))^((exponent 0:ℝ):ℂ) = _
  rw [show ((exponent 0:ℝ):ℂ) = -(1/6:ℂ) by norm_num [exponent],branch]
  dsimp [base,f]; norm_num; ring

def airyWaveConstant :=
  airyContour 0 / Gamma (2/3) * (2*radialAction)^(-(1/6:ℂ)) * Gamma (5/6)

/-- Normalize a single physical contour mode as x^(-1/4) times the exact
cubic Kummer wave. The constant is independent of x. -/
theorem physical_contour_factor {x : ℝ} (hx : 0<x) :
    airyContour (h*x) = airyWaveConstant * ((x^(-(1/4:ℝ)):ℝ):ℂ) *
      Complex.exp (-radialFrequency x) * LaplaceWave.kummerFactor radialAction (x^(3/2:ℝ)) := by
  rw [physical_contour_kummer hx]
  set p := x^(3/2:ℝ)
  have hp : 0<p := Real.rpow_pos_of_pos hx _
  rw [show radialFrequency x = radialAction*p from rfl,kummerMoment_factor dpos hp]
  have split : (2*radialAction*(p:ℂ))^(-(1/6:ℂ)) =
      (2*radialAction)^(-(1/6:ℂ))*((x^(-(1/4:ℝ)):ℝ):ℂ) := by
    rw [cpow_mul_branch (by simp [arg_ofReal_of_nonneg hp.le,neg_pi_lt_arg,arg_le_pi])]
    have realpow := Complex.ofReal_cpow hp.le (-(1/6:ℝ))
    push_cast at realpow
    rw [← realpow,show p^(-(1/6:ℝ))=x^(-(1/4:ℝ)) by unfold p; rw [← Real.rpow_mul hx.le]; norm_num]
  rw [split,airyWaveConstant]; ring

theorem airyWaveConstant_ne_zero : airyWaveConstant ≠ 0 :=
  mul_ne_zero (mul_ne_zero (div_ne_zero origin_nonzero (Gamma_ne_zero_of_re_pos (by norm_num)))
    (by apply Complex.cpow_ne_zero_iff.mpr; left; exact mul_ne_zero (by norm_num) (fun hh ↦ by have hp := dpos; change 0 < radialAction.re at hp; simp [hh] at hp)))
    (Gamma_ne_zero_of_re_pos (by norm_num))

end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalKummer

section Helminen_PakStokes_PhysicalSeries
/-! The Airy correction of the original physical series as a pair of
WaveExpansions. This permits differentiating, multiplying, and regrouping
the physical waves through the same entry points as the coefficient separator. -/
namespace CubicTheta
open Complex Filter Set
open scoped Topology
noncomputable section

namespace WaveExpansion
variable {ι : Type*}

def scale (a : WaveExpansion ι) (C : ℂ) : WaveExpansion ι where
  rate := a.rate
  amplitude := fun i x ↦ C*a.amplitude i x
  loss := a.loss
  budget := fun i ↦ ‖C‖*a.budget i
  re_nonneg := a.re_nonneg
  budget_nonneg := fun i ↦ mul_nonneg (norm_nonneg _) (a.budget_nonneg i)
  summable_budget := a.summable_budget.mul_left _
  bound := by
    filter_upwards [a.bound] with x h i
    simpa [norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left (h i) (norm_nonneg C)

def conjugate (a : WaveExpansion ι) : WaveExpansion ι where
  rate := fun i ↦ star (a.rate i)
  amplitude := fun i x ↦ star (a.amplitude i x)
  loss := a.loss
  budget := a.budget
  re_nonneg := a.re_nonneg
  budget_nonneg := a.budget_nonneg
  summable_budget := a.summable_budget
  bound := by simpa using a.bound

theorem term_scale (a : WaveExpansion ι) (C : ℂ) (x : ℝ) (i : ι) :
    (a.scale C).term x i = C*a.term x i := by simp [scale,term,mul_left_comm]

theorem term_conjugate (a : WaveExpansion ι) (x : ℝ) (i : ι) :
    a.conjugate.term x i = star (a.term x i) := by
  simp [conjugate,term,← Complex.exp_conj]

/-- A uniform positive decay gap gives flatness of the full sum at every
algebraic scale. The single reserved unit absorbs the summable index budget. -/
theorem flat_of_rate_gap (a : WaveExpansion ι) {d : ℝ} (hd : 0 < d)
    (gap : ∀ i, d ≤ (a.rate i).re) (v : ℝ) :
    Tendsto (fun x : ℝ ↦ x^v • a.value x) atTop (𝓝 0) := by
  let B := ∑' i, a.budget i
  have small := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (v+a.loss) d hd).const_mul
    (B*Real.exp d)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using small)
  filter_upwards [a.bound,eventually_gt_atTop (1:ℝ)] with x ha hx
  have xp : 0 < x := lt_trans zero_lt_one hx
  let M := Real.exp (d-d*x)*x^a.loss
  have major (i : ι) : ‖a.term x i‖ ≤ a.budget i*M := by
    simp only [term,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
      ofReal_re,ofReal_im,mul_zero,sub_zero]
    calc _ ≤ Real.exp (-(a.rate i).re*x)*(a.budget i*Real.exp (a.rate i).re*x^a.loss) :=
              mul_le_mul_of_nonneg_left (ha i) (Real.exp_pos _).le
         _ = (a.budget i*x^a.loss)*Real.exp ((a.rate i).re-(a.rate i).re*x) := by
              rw [sub_eq_add_neg,Real.exp_add]; simp only [neg_mul]; ring
         _ ≤ (a.budget i*x^a.loss)*Real.exp (d-d*x) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                (mul_nonneg (a.budget_nonneg i) (pow_nonneg xp.le _))
              nlinarith [mul_nonneg (sub_nonneg.mpr (gap i)) (sub_nonneg.mpr hx.le)]
         _ = _ := by dsimp [M]; ring
  have hs := a.summable_budget.mul_right M
  have hn := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) major hs
  have h := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum major hs)
  rw [a.summable_budget.tsum_mul_right] at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _)]
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg xp.le v)).trans_eq
  dsimp [B,M]
  rw [Real.rpow_add xp,Real.rpow_natCast,sub_eq_add_neg,Real.exp_add]
  ring

end WaveExpansion

namespace Physical
open LaplaceWave

def alphaConst : ℝ := (3:ℝ)^(1/3:ℝ)
def alphaAt (p : ℝ) := alphaConst/p^(2/3:ℝ)
def lengthScale := 2*Real.pi/alphaConst
def action : ℂ := radialAction*((lengthScale^(3/2:ℝ):ℝ):ℂ)
def coefficient : ℂ := 2*Real.pi*h/alphaConst * airyWaveConstant * ((lengthScale^(-(1/4:ℝ)):ℝ):ℂ)

private theorem alphaPos : 0<alphaConst := by unfold alphaConst; positivity
private theorem lengthPos : 0<lengthScale := div_pos (mul_pos two_pos Real.pi_pos) alphaPos
theorem action_pos : 0<action.re := by
  simp only [action,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_pos dpos (Real.rpow_pos_of_pos lengthPos _)

private theorem alpha_cube {p : ℝ} (hp : 0<p) : (alphaAt p)^3=3*(1/p^2) := by
  have cube (r s : ℝ) (hr : 0≤r) : (r^s)^3 = r^(s*3) := by
    exact (Real.rpow_mul_natCast hr s 3).symm
  unfold alphaAt alphaConst
  rw [div_pow,cube _ _ (by norm_num),cube _ _ hp.le]; norm_num; ring

theorem physical_mode_scaled {p : ℝ} (hp : 0<p) (n : ℕ+) :
    airyMode (alphaAt p) (2*Real.pi*n) =
      coefficient*kummerTerm action p n + star (coefficient*kummerTerm action p n) := by
  let r := lengthScale*(n:ℝ)*p^(2/3:ℝ)
  have hn : 0 < (n:ℝ) := by exact_mod_cast n.property
  have hr : 0<r := mul_pos (mul_pos lengthPos hn) (Real.rpow_pos_of_pos hp _)
  have rArg : h*(↑(2*Real.pi*(n:ℝ)):ℂ)/↑(alphaAt p) = h*r := by
    unfold r lengthScale alphaAt; push_cast; simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  have rp (s : ℝ) : r^s = lengthScale^s*(n:ℝ)^s*p^((2/3:ℝ)*s) := by
    unfold r
    rw [Real.mul_rpow (mul_nonneg lengthPos.le hn.le) (Real.rpow_nonneg hp.le _),
      Real.mul_rpow lengthPos.le hn.le,← Real.rpow_mul hp.le]
  have freq : radialAction*((r^(3/2:ℝ):ℝ):ℂ) = cubicRate action n*p := by
    rw [rp]; norm_num [cubicRate,action]; ring
  have fac : kummerFactor radialAction (r^(3/2:ℝ)) = kummerFactor (cubicRate action n) p := by
    unfold kummerFactor
    simp only [mul_assoc (2:ℂ),freq]
  have pref : (2*↑Real.pi*h/(alphaAt p:ℂ))*airyWaveConstant*((r^(-(1/4:ℝ)):ℝ):ℂ) =
      coefficient*modeFactor n*((p^(1/2:ℝ):ℝ):ℂ) := by
    have powers : p^(2/3:ℝ)*p^((2/3:ℝ)*(-(1/4:ℝ))) = p^(1/2:ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    rw [rp]
    unfold coefficient modeFactor alphaAt
    rw [← powers]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  have complexMode : (2*↑Real.pi*h/(alphaAt p:ℂ))*airyContour (h*r) = coefficient*kummerTerm action p n := by
    rw [physical_contour_factor hr,fac]
    unfold radialFrequency kummerTerm
    rw [freq,neg_mul,← neg_mul (cubicRate action n) p]
    linear_combination Complex.exp (-cubicRate action n*p)*kummerFactor (cubicRate action n) p * pref
  unfold airyMode
  rw [rArg,complexMode]
  apply Complex.ext <;> simp <;> ring

def physicalJet (j : ℕ) : WaveExpansion (ℕ+ ⊕ ℕ+) :=
  let a := (kummerJet action action_pos j).scale coefficient
  a.add a.conjugate

def physicalCorrection (p : ℝ) := ∑' m : ℕ+, airyMode (alphaAt p) (2*Real.pi*m)

theorem physicalCorrection_value :
    physicalCorrection =ᶠ[atTop] (physicalJet 0).value := by
  let a := (kummerJet action action_pos 0).scale coefficient
  filter_upwards [eventually_gt_atTop (0:ℝ),a.norm_summable,a.conjugate.norm_summable,a.value_add a.conjugate]
    with p hp hs hc hsum
  change _ = (a.add a.conjugate).value p
  rw [hsum,WaveExpansion.value,WaveExpansion.value,← hs.of_norm.tsum_add hc.of_norm]
  apply tsum_congr; intro n
  rw [physical_mode_scaled hp,WaveExpansion.term_conjugate]
  dsimp only [a]; rw [WaveExpansion.term_scale,kummerJet_term action_pos hp]

private theorem physicalJet_deriv (j : ℕ) {p : ℝ} (hp : 2<p) (i : ℕ+ ⊕ ℕ+) :
    HasDerivAt (fun y ↦ (physicalJet j).term y i) ((physicalJet (j+1)).term p i) p := by
  have h (n : ℕ+) := (kummerJet_term_deriv action_pos j hp n).const_mul coefficient
  cases i with
  | inl n =>
    simpa only [physicalJet,WaveExpansion.term,WaveExpansion.add,Sum.elim_inl,WaveExpansion.scale,
      mul_left_comm] using! h n
  | inr n =>
    change HasDerivAt (fun y ↦ ((kummerJet action action_pos j).scale coefficient).conjugate.term y n)
      (((kummerJet action action_pos (j+1)).scale coefficient).conjugate.term p n) p
    simp only [WaveExpansion.term_conjugate,WaveExpansion.term_scale]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p (h n)

theorem physicalCorrection_derivatives (j : ℕ) :
    iteratedDeriv j physicalCorrection =ᶠ[atTop] (physicalJet j).value := by
  have h := WaveExpansion.iteratedDeriv_value physicalJet (fun k ↦
    (eventually_gt_atTop (2:ℝ)).mono fun x hx i ↦ physicalJet_deriv k hx i) j
  obtain ⟨L,hL⟩ := eventually_atTop.1 physicalCorrection_value
  filter_upwards [h,eventually_gt_atTop L] with x hh hx
  have near : physicalCorrection =ᶠ[𝓝 x] (physicalJet 0).value :=
    (lt_mem_nhds hx).mono fun y hy ↦ hL y hy.le
  exact (near.iteratedDeriv_eq j).trans hh

theorem cubeSeries_physicalJet :
    ∀ᶠ p : ℝ in atTop,
      (∑' n : ℕ, (Real.exp (-(1/p^2)*(n:ℝ)^3):ℂ)) =
      1/2 + (((1/p^2)^(-(1:ℝ)/3)*Real.Gamma (4/3):ℝ):ℂ) +
      (∑' m : ℕ+, backgroundMode (1/p^2) (2*Real.pi*m)) + (physicalJet 0).value p := by
  filter_upwards [eventually_gt_atTop (0:ℝ),physicalCorrection_value] with p hp he
  rw [← he]
  exact cubeSeries_airy_split (by positivity) (div_pos alphaPos (Real.rpow_pos_of_pos hp _)) (alpha_cube hp)

/-- The residual is defined solely from the original series and the rotated
background. Its derivatives in inverse square-root temperature are the wave jets. -/
def cubeResidual (p : ℝ) : ℂ :=
  (∑' n : ℕ, (Real.exp (-(1/p^2)*(n:ℝ)^3):ℂ)) -
    (1/2 + (((1/p^2)^(-(1:ℝ)/3)*Real.Gamma (4/3):ℝ):ℂ) +
      ∑' m : ℕ+, backgroundMode (1/p^2) (2*Real.pi*m))

theorem cubeResidual_derivatives (j : ℕ) :
    iteratedDeriv j cubeResidual =ᶠ[atTop] (physicalJet j).value := by
  have he : cubeResidual =ᶠ[atTop] physicalCorrection := by
    filter_upwards [cubeSeries_physicalJet,physicalCorrection_value] with p hs hw
    unfold cubeResidual
    rw [hs, hw]; ring
  obtain ⟨L,hL⟩ := eventually_atTop.1 he
  filter_upwards [eventually_gt_atTop L,physicalCorrection_derivatives j] with x hx hd
  have near : cubeResidual =ᶠ[𝓝 x] physicalCorrection :=
    (lt_mem_nhds hx).mono fun y hy ↦ hL y hy.le
  exact (near.iteratedDeriv_eq j).trans hd

theorem cubeResidual_flat (j : ℕ) (v : ℝ) :
    Tendsto (fun p : ℝ ↦ p^v • iteratedDeriv j cubeResidual p) atTop (𝓝 0) := by
  have gap (n : ℕ+) : action.re ≤ (cubicRate action n).re := by
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast n.property
    have h := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 3/2)
    simpa [cubicRate] using mul_le_mul_of_nonneg_right h action_pos.le
  apply ((physicalJet j).flat_of_rate_gap action_pos (fun i ↦ ?_) v).congr'
  · filter_upwards [cubeResidual_derivatives j] with p hp; rw [hp]
  · rcases i with n|n <;> exact gap n

end Physical
end
end CubicTheta
end Helminen_PakStokes_PhysicalSeries

section Helminen_PakStokes_PhysicalExpression
/-! Polynomial expressions evaluated at ordinary derivatives of the physical
cube residual. A coefficient has action zero and an eventual polynomial bound.
The indices of a product retain the full tuple of original physical modes. -/
namespace CubicTheta.Physical
open Filter
noncomputable section

structure RayCoefficient where
  value : ℝ → ℂ
  budget : ℝ
  loss : ℕ
  nonneg : 0 ≤ budget
  bound : ∀ᶠ x : ℝ in atTop, ‖value x‖ ≤ budget*x^loss

def RayCoefficient.expansion (a : RayCoefficient) : WaveExpansion Unit where
  rate := fun _ ↦ 0
  amplitude := fun _ ↦ a.value
  budget := fun _ ↦ a.budget
  loss := a.loss
  re_nonneg := by simp
  budget_nonneg := fun _ ↦ a.nonneg
  summable_budget := hasSum_fintype _ |>.summable
  bound := by simpa using a.bound

inductive JetExpression where
  | coeff (a : RayCoefficient)
  | jet (j : ℕ)
  | add (left right : JetExpression)
  | mul (left right : JetExpression)

namespace JetExpression

def Index : JetExpression → Type
  | .coeff _ => Unit
  | .jet _ => ℕ+ ⊕ ℕ+
  | .add a b => a.Index ⊕ b.Index
  | .mul a b => a.Index × b.Index

def expansion : (e : JetExpression) → WaveExpansion e.Index
  | .coeff a => a.expansion
  | .jet j => physicalJet j
  | .add a b => a.expansion.add b.expansion
  | .mul a b => a.expansion.mul b.expansion

def eval : JetExpression → ℝ → ℂ
  | .coeff a => a.value
  | .jet j => iteratedDeriv j cubeResidual
  | .add a b => fun x ↦ a.eval x + b.eval x
  | .mul a b => fun x ↦ a.eval x * b.eval x

theorem expansion_value (e : JetExpression) : e.expansion.value =ᶠ[atTop] e.eval := by
  induction e with
  | coeff a =>
    apply Filter.Eventually.of_forall
    intro x
    change a.expansion.value x = a.value x
    simp [RayCoefficient.expansion,WaveExpansion.value,WaveExpansion.term]
  | jet j => exact (cubeResidual_derivatives j).symm
  | add a b ha hb =>
    filter_upwards [a.expansion.value_add b.expansion,ha,hb] with x he h₁ h₂
    exact he.trans (congrArg₂ (·+·) h₁ h₂)
  | mul a b ha hb =>
    filter_upwards [a.expansion.value_mul b.expansion,ha,hb] with x he h₁ h₂
    exact he.trans (congrArg₂ (·*·) h₁ h₂)

end JetExpression
end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalExpression

section Helminen_PakStokes_PhysicalSpectrum
/-! Enumeration of the actual complex actions of a polynomial in physical jets. -/
namespace CubicTheta.Physical
open Set LaplaceWave
noncomputable section

private theorem finiteModes (R : ℝ) : {n : ℕ+ | (cubicRate action n).re ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R/action.re)
  refine ((Set.finite_le_nat N).preimage PNat.coe_injective.injOn).subset ?_
  intro n hn
  change (n:ℕ) ≤ N
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast n.property
  have powle : (n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1:ℝ)≤3/2)
  change (cubicRate action n).re ≤ R at hn
  simp [cubicRate] at hn
  exact_mod_cast ((le_div_iff₀ action_pos).mpr ((mul_le_mul_of_nonneg_right powle action_pos.le).trans hn)).trans hN.le

private theorem finiteSumIndices {α β : Type*} (f : α → ℝ) (g : β → ℝ) (R : ℝ)
    (hf : {a | f a ≤ R}.Finite) (hg : {b | g b ≤ R}.Finite) :
    {i : α ⊕ β | Sum.elim f g i ≤ R}.Finite := by
  refine ((hf.image Sum.inl).union (hg.image Sum.inr)).subset ?_
  rintro (i|j) h
  · exact Or.inl ⟨i,h,rfl⟩
  · exact Or.inr ⟨j,h,rfl⟩

/-- Each bounded real-action window contains finitely many original tuples,
including their multiplicity before any grouping. -/
theorem JetExpression.finite_window (e : JetExpression) (R : ℝ) :
    {i | (e.expansion.rate i).re ≤ R}.Finite := by
  induction e with
  | coeff a => change Set.Finite {i : Unit | (0:ℝ) ≤ R}; exact Set.toFinite _
  | jet j =>
    apply (finiteSumIndices _ _ R (finiteModes R) (finiteModes R)).subset
    rintro (i|j) h <;> exact h
  | add a b ha hb =>
    apply (finiteSumIndices _ _ R ha hb).subset
    rintro (i|j) h <;> exact h
  | mul a b ha hb =>
    refine (ha.prod hb).subset ?_
    rintro ⟨i,j⟩ h
    change (a.expansion.rate i).re + (b.expansion.rate j).re ≤ R at h
    exact ⟨(le_add_of_nonneg_right (b.expansion.re_nonneg j)).trans h,
      (le_add_of_nonneg_left (a.expansion.re_nonneg i)).trans h⟩

/-- Pad a possibly finite spectrum with the nonnegative integers. Empty
frequency clusters at these auxiliary rates have no terms. -/
private def padded (e : JetExpression) :=
  range (fun i ↦ (e.expansion.rate i).re) ∪ range (Nat.cast : ℕ → ℝ)

private theorem padded_finite (e : JetExpression) (R : ℝ) :
    ((padded e) ∩ Iic R).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine (((e.finite_window R).image (fun i ↦ (e.expansion.rate i).re)).union
    ((Set.finite_le_nat N).image (Nat.cast : ℕ → ℝ))).subset ?_
  rintro x ⟨(⟨i,rfl⟩|⟨n,rfl⟩),hx⟩
  · exact Or.inl ⟨i,hx,rfl⟩
  · exact Or.inr ⟨n,by exact_mod_cast (show (n:ℝ) ≤ N from hx.trans hN.le),rfl⟩

private def enumerate (e : JetExpression) : ℕ ≃o padded e := by
  classical
  let S := padded e
  let rank (x : S) := (S ∩ Iic (x:ℝ)).ncard
  have inc : StrictMono rank := by
    intro x y h
    apply Set.ncard_lt_ncard _ (padded_finite e _)
    exact Set.ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_right _ (Iic_subset_Iic.mpr h.le),
      fun eqn ↦ (not_le.mpr h) ((eqn ▸ (show (y:ℝ) ∈ S ∩ Iic (y:ℝ) from ⟨y.property,mem_Iic.mpr le_rfl⟩) : (y:ℝ) ∈ S ∩ Iic (x:ℝ))).2⟩
  let iso : S ≃o range rank := inc.orderIso rank
  haveI : Infinite S := Infinite.of_injective
    (fun n : ℕ ↦ (⟨n, Or.inr ⟨n,rfl⟩⟩ : S)) (fun _ _ h ↦ Nat.cast_injective (congrArg Subtype.val h))
  letI : Infinite (range rank) := Infinite.of_injective _ iso.injective
  exact (Nat.Subtype.orderIsoOfNat _).trans iso.symm

namespace JetExpression

def decay (e : JetExpression) (n : ℕ) : ℝ := enumerate e n

theorem decay_strictMono (e : JetExpression) : StrictMono e.decay :=
  fun _ _ h ↦ (enumerate e).strictMono h

def clusterIndex (e : JetExpression) (i : e.Index) : ℕ :=
  (enumerate e).symm ⟨(e.expansion.rate i).re,Or.inl ⟨i,rfl⟩⟩

theorem decay_clusterIndex (e : JetExpression) (i : e.Index) :
    e.decay (e.clusterIndex i) = (e.expansion.rate i).re := by
  simp [decay,clusterIndex]

abbrev Frequency (e : JetExpression) (n : ℕ) :=
  {y : ℝ // ∃ i : e.Index, (e.expansion.rate i).re = e.decay n ∧ -(e.expansion.rate i).im = y}

noncomputable instance (e : JetExpression) (n : ℕ) : Fintype (e.Frequency n) := by
  change Fintype (↑({y : ℝ | ∃ i : e.Index, (e.expansion.rate i).re = e.decay n ∧ -(e.expansion.rate i).im = y} : Set ℝ))
  apply Set.Finite.fintype
  refine ((e.finite_window (e.decay n)).image (fun i ↦ -(e.expansion.rate i).im)).subset ?_
  rintro y ⟨i,hi,rfl⟩
  exact ⟨i,hi.le,rfl⟩

def group (e : JetExpression) (i : e.Index) : Σ n, e.Frequency n :=
  ⟨e.clusterIndex i,⟨-(e.expansion.rate i).im,i,(e.decay_clusterIndex i).symm,rfl⟩⟩

theorem group_rate (e : JetExpression) (i : e.Index) :
    e.expansion.rate i = ⟨e.decay (e.group i).1,-((e.group i).2:ℝ)⟩ := by
  apply Complex.ext
  · exact (e.decay_clusterIndex i).symm
  · simp [group]

end JetExpression
end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalSpectrum

section Helminen_PakStokes_RegularCube
/-! Feed a polynomial in the regularized *original* cube sum to the
separator by inserting the proven background derivatives at zero action. -/
namespace CubicTheta.Physical
open Set Filter MeasureTheory BackgroundInverse
open scoped Topology
noncomputable section

def regularCube (p : ℝ) : ℂ :=
  (∑' n : ℕ, (Real.exp (-(1/p^2)*(n:ℝ)^3):ℂ)) -
    (1/2 + (((1/p^2)^(-(1:ℝ)/3)*Real.Gamma (4/3):ℝ):ℂ))

private theorem regularCube_split (p : ℝ) : regularCube p = cubeResidual p + background p := by
  unfold regularCube cubeResidual background; ring

private theorem eventually_deriv_congr {f g : ℝ → ℂ} (he : f =ᶠ[atTop] g) :
    ∀ᶠ x in atTop, f =ᶠ[𝓝 x] g := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 he
  exact (eventually_gt_atTop L).mono fun x hx ↦ (lt_mem_nhds hx).mono fun y hy ↦ hL y hy.le

private theorem bg_diff (j : ℕ) : ∀ᶠ p in atTop, DifferentiableAt ℝ (iteratedDeriv j background) p := by
  cases j with
  | zero =>
    filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
    have he : background =ᶠ[𝓝 p] (fun u : ℝ ↦ (u:ℂ)*rawMoment 0 u) :=
      (lt_mem_nhds (show 0<p by linarith)).mono fun _ hu ↦ background_raw hu
    simpa using ((Complex.ofRealCLM.differentiableAt).mul (rawMoment_deriv 0 hp).differentiableAt).congr_of_eventuallyEq he
  | succ j =>
    filter_upwards [eventually_deriv_congr (background_derivatives j),eventually_gt_atTop (2:ℝ)] with p he hp
    exact (((Complex.ofRealCLM.differentiableAt).mul (rawMoment_deriv (j+1) hp).differentiableAt).add
      ((rawMoment_deriv j hp).differentiableAt.const_mul _)).congr_of_eventuallyEq he

private theorem residual_diff (j : ℕ) : ∀ᶠ p in atTop, DifferentiableAt ℝ (iteratedDeriv j cubeResidual) p := by
  have h := (physicalJet j).hasDerivAt_value (physicalJet (j+1))
    ((eventually_gt_atTop (2:ℝ)).mono fun _ hx i ↦ physicalJet_deriv j hx i)
  filter_upwards [h,eventually_deriv_congr (cubeResidual_derivatives j)] with p hd he
  exact hd.differentiableAt.congr_of_eventuallyEq he

theorem regularCube_derivatives (j : ℕ) :
    ∀ᶠ p in atTop, iteratedDeriv j regularCube p =
      iteratedDeriv j cubeResidual p + iteratedDeriv j background p := by
  induction j with
  | zero => simp [regularCube_split]
  | succ j ih =>
    filter_upwards [eventually_deriv_congr ih,residual_diff j,bg_diff j] with p he hr hb
    simp only [iteratedDeriv_succ]
    exact he.deriv_eq.trans (hr.hasDerivAt.add hb.hasDerivAt).deriv

private def cost (j : ℕ) := ∫ v in Ioi (0:ℝ), ‖weighted 2 (momentKernel j) v‖

private theorem cost_nonneg (j : ℕ) : 0 ≤ cost j := integral_nonneg (fun _ ↦ norm_nonneg _)

private theorem rawMoment_bound (j : ℕ) {p : ℝ} (hp : 2≤p) : ‖rawMoment j p‖ ≤ cost j := by
  obtain ⟨C,hC⟩ := momentKernel_growth j
  have hi := weighted_integrable ((momentKernel_analytic j).continuousOn.mono Ioi_subset_Ici_self)
    (D := 1) (by simpa using hC) (x := 2) (by norm_num)
  apply norm_integral_le_of_norm_le hi.norm
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  simp only [weighted,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right hp (le_of_lt hv))

private def bgCost : ℕ → ℝ
  | 0 => cost 0
  | j+1 => cost (j+1) + (j+1)*cost j

private theorem bgCost_nonneg (j : ℕ) : 0≤bgCost j := by
  cases j with
  | zero => exact cost_nonneg 0
  | succ j => exact add_nonneg (cost_nonneg _) (mul_nonneg (by positivity) (cost_nonneg _))

private theorem bgBound (j : ℕ) : ∀ᶠ p : ℝ in atTop, ‖iteratedDeriv j background p‖ ≤ bgCost j*p := by
  cases j with
  | zero =>
    filter_upwards [eventually_ge_atTop (2:ℝ)] with p hp
    have h := rawMoment_bound 0 hp
    simp only [iteratedDeriv_zero,background_raw (show 0<p by linarith),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤p by linarith),bgCost]
    linarith [mul_le_mul_of_nonneg_left h (show 0≤p by linarith)]
  | succ j =>
    filter_upwards [background_derivatives j,eventually_ge_atTop (2:ℝ)] with p h hp
    rw [h]; apply (norm_add_le ..).trans
    have hp' : 0≤p := by linarith
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp',bgCost]
    have a := mul_le_mul_of_nonneg_left (rawMoment_bound (j+1) hp) hp'
    have b := mul_le_mul_of_nonneg_left (rawMoment_bound j hp) (show (0:ℝ)≤(j+1:ℕ) by positivity)
    push_cast at *
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ j+1 by positivity) (cost_nonneg j)) (show 0≤p-1 by linarith)]

def backgroundCoefficient (j : ℕ) : RayCoefficient where
  value := iteratedDeriv j background
  budget := bgCost j
  loss := 1
  nonneg := bgCost_nonneg j
  bound := by simpa using bgBound j

namespace JetExpression

def withBackground : JetExpression → JetExpression
  | .coeff a => .coeff a
  | .jet j => .add (.jet j) (.coeff (backgroundCoefficient j))
  | .add a b => .add a.withBackground b.withBackground
  | .mul a b => .mul a.withBackground b.withBackground

def evalRegular : JetExpression → ℝ → ℂ
  | .coeff a => a.value
  | .jet j => iteratedDeriv j regularCube
  | .add a b => fun x ↦ a.evalRegular x + b.evalRegular x
  | .mul a b => fun x ↦ a.evalRegular x * b.evalRegular x

theorem withBackground_eval (e : JetExpression) :
    e.withBackground.eval =ᶠ[atTop] e.evalRegular := by
  induction e with
  | coeff a => rfl
  | jet j => exact (regularCube_derivatives j).mono fun _ h ↦ h.symm
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

end JetExpression
end
end CubicTheta.Physical
end Helminen_PakStokes_RegularCube

section Helminen_CubeLinear
/-! The unconditional linear case of Pak's conjecture, directly on coefficients. -/
namespace CubicTheta
open Finset Polynomial

/-- The coefficient of q^k in q^j P(q d/dq) H, where H = ∑ q^(m³). -/
noncomputable def cubeEulerCoeff (P : Polynomial ℂ) (j k : ℕ) : ℂ := by
  classical
  exact if ∃ t : ℕ, t^3 + j = k then P.eval ((k-j : ℕ) : ℂ) else 0

private theorem isolate_cube {m r i j t : ℕ} (hm : r < m) (hi : i ≤ r) (hj : j ≤ r)
    (h : t^3 + i = m^3 + j) : t = m ∧ i = j := by
  have ht : t = m := by
    rcases lt_trichotomy t m with hlt | heq | hgt
    · have hfar : t^3 + m ≤ m^3 := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ m by omega)
        rw [hd]; ring_nf; omega
      omega
    · exact heq
    · have hs : (m+1)^3 ≤ t^3 := Nat.pow_le_pow_left (by omega) 3
      have : m^3 + m < (m+1)^3 := by nlinarith
      omega
  exact ⟨ht, by simpa [ht] using h⟩

/-- Even eventual vanishing forces every Euler-polynomial coefficient to vanish.
Consequently a linear differential operator with polynomial coefficients cannot
map the cube series to a polynomial unless the operator itself is zero. -/
theorem no_eventual_linear_ode (r N : ℕ) (P : ℕ → Polynomial ℂ)
    (h : ∀ k ≥ N, ∑ i ∈ range (r+1), cubeEulerCoeff (P i) i k = 0) :
    ∀ j ≤ r, P j = 0 := by
  classical
  intro j hj
  let m (l : ℕ) := l + r + N + 1
  have roots (l : ℕ) : (P j).eval (((m l)^3 : ℕ) : ℂ) = 0 := by
    let k := (m l)^3 + j
    have hm : r < m l := by dsimp [m]; omega
    have hpos : 1 ≤ m l := by omega
    have hcube : m l ≤ (m l)^3 := by
      calc m l = (m l)^1 := by simp
           _ ≤ _ := Nat.pow_le_pow_right hpos (by decide : 1 ≤ 3)
    have hk : N ≤ k := by dsimp [m,k] at *; omega
    have hz := h k hk
    rw [sum_eq_single j] at hz
    · simpa [cubeEulerCoeff, k, show ∃ t, t^3 + j = (m l)^3 + j from ⟨m l,rfl⟩] using hz
    · intro i hi hne
      have hnot : ¬∃ t, t^3+i=k := by
        rintro ⟨t,ht⟩
        exact hne (isolate_cube hm (by simpa using hi) hj ht).2
      simp [cubeEulerCoeff, hnot]
    · simpa [mem_range] using (show ¬ j < r+1 → cubeEulerCoeff (P j) j k = 0 by omega)
  apply (P j).eq_zero_of_infinite_isRoot
  have inj : Function.Injective (fun l : ℕ ↦ (((m l)^3 : ℕ) : ℂ)) := by
    intro l l' heq
    change (((m l)^3 : ℕ) : ℂ) = (((m l')^3 : ℕ) : ℂ) at heq
    have hnat : (m l)^3 = (m l')^3 := by exact_mod_cast heq
    have hstrict : StrictMono (fun t : ℕ ↦ t^3) := fun _ _ hlt ↦ Nat.pow_lt_pow_left hlt (by decide)
    have hm := hstrict.injective hnat
    dsimp [m] at hm
    omega
  exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨l,rfl⟩; exact roots l)

end CubicTheta
end Helminen_CubeLinear

section Helminen_CubicJump
/-! The real kernel of the cubic jump after removing the inverse square-root.
At scaled action z, the mth moment below probes the kernel at u/z. -/
namespace CubicTheta
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section

def jumpKernel (v : ℝ) := cosh (arcosh (1+v)/3) / √(2+v)

theorem jumpKernel_bound {v : ℝ} (hv : 0 ≤ v) :
    0 < jumpKernel v ∧ jumpKernel v ≤ 1/√2 := by
  let t := arcosh (1+v)
  have ht : 0 ≤ t := arcosh_nonneg (by linarith)
  have hcmp : cosh (t/3) ≤ cosh (t/2) := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
  have heq := cosh_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at heq
  have hct : cosh t = 1+v := cosh_arcosh (by linarith)
  have hval : (cosh (t/2) * √2)^2 = (√(2+v))^2 := by
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by linarith)]
    nlinarith [cosh_sq_sub_sinh_sq (t/2)]
  have hupper : cosh (t/2) * √2 ≤ √(2+v) := by
    nlinarith [sqrt_nonneg (2+v), mul_nonneg (cosh_pos (t/2)).le (sqrt_nonneg 2)]
  constructor
  · exact div_pos (cosh_pos _) (sqrt_pos.mpr (by linarith))
  · apply (div_le_div_iff₀ (sqrt_pos.mpr (by linarith : 0 < 2+v)) (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hcmp (sqrt_nonneg 2)).trans hupper

private theorem jumpKernel_cont : ContinuousOn jumpKernel (Ici 0) := by
  have ha : ContinuousOn (fun v : ℝ ↦ arcosh (1+v)) (Ici 0) :=
    continuousOn_arcosh.comp (continuous_const.add continuous_id).continuousOn (fun v hv ↦ by
      change 0 ≤ v at hv; change 1 ≤ 1+v; linarith)
  exact (continuous_cosh.comp_continuousOn (ha.div_const 3)).div
    ((continuous_const.add continuous_id).sqrt.continuousOn) (fun v hv ↦ sqrt_ne_zero'.mpr (by
      change 0 ≤ v at hv; linarith))

/-- Any Gamma weight with shape h>0 is allowed, including all h=j+1/2 arising
when differentiating the cut integral. -/
theorem jump_moment_limit (h : ℝ) (hh : 0 < h) :
    Tendsto (fun z : ℝ ↦ ∫ u in Ioi (0:ℝ), exp (-u) * u^(h-1) * jumpKernel (u/z))
      atTop (𝓝 (Gamma h * (1/√2))) := by
  let weight (u : ℝ) := exp (-u) * u^(h-1)
  have hc : ContinuousOn weight (Ioi 0) := continuous_id.neg.rexp.continuousOn.mul
    (continuousOn_id.rpow_const (by intro u hu; exact Or.inl (ne_of_gt hu)))
  have hi : IntegrableOn weight (Ioi 0) := GammaIntegral_convergent hh
  have hm : ∀ᶠ z : ℝ in atTop, AEStronglyMeasurable
      (fun u ↦ weight u * jumpKernel (u/z)) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (hc.mul (jumpKernel_cont.comp (continuous_id.div_const z).continuousOn
      (fun _ hu ↦ (div_pos hu hz).le))).aestronglyMeasurable measurableSet_Ioi
  have hdom : ∀ᶠ z : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      ‖weight u * jumpKernel (u/z)‖ ≤ weight u * (1/√2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hw : 0 ≤ weight u := mul_nonneg (exp_pos _).le (rpow_pos_of_pos hu _).le
    obtain ⟨hl,hr⟩ := jumpKernel_bound (div_pos hu hz).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hl.le)]
    exact mul_le_mul_of_nonneg_left hr hw
  have hpoint (u : ℝ) (hu : 0 < u) :
      Tendsto (fun z : ℝ ↦ weight u * jumpKernel (u/z)) atTop (𝓝 (weight u * (1/√2))) := by
    have hz : Tendsto (fun z : ℝ ↦ u/z) atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_id, (eventually_gt_atTop (0:ℝ)).mono (fun z hz ↦ (div_pos hu hz).le)⟩
    have h0 := (jumpKernel_cont 0 (by simp)).tendsto.comp hz
    simpa [Function.comp_def, jumpKernel] using h0.const_mul (weight u)
  have hl := tendsto_integral_filter_of_dominated_convergence _ hm hdom
    (hi.mul_const (1/√2)) ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hpoint)
  simpa only [integral_mul_const, weight, ← Gamma_eq_integral hh] using hl
end
end CubicTheta
end Helminen_CubicJump

section Helminen_CubicLateral
/-! Absolute control before contour deformation. The Borel kernel obeys
(4-27z)K³=3K+1. The angles and constant scale are absorbed into its ray. -/
namespace CubicTheta
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem cubic_branch_bound {z k : ℂ} {d : ℝ} (hd : 0 < d) (gap : d ≤ ‖4-27*z‖)
    (alg : (4-27*z)*k^3 = 3*k+1) : ‖k‖ ≤ max 1 (4/d) := by
  by_cases hk : ‖k‖ ≤ 1
  · exact hk.trans (le_max_left ..)
  have hp : 1 < ‖k‖ := lt_of_not_ge hk
  have h : ‖4-27*z‖ * ‖k‖^3 ≤ 3*‖k‖+1 := by
    calc _ = ‖(4-27*z)*k^3‖ := by rw [norm_mul,norm_pow]
         _ ≤ _ := by rw [alg]; simpa using norm_add_le (3*k) (1:ℂ)
  have sq : ‖k‖^2 ≤ ‖k‖^3 := by nlinarith [mul_nonneg (sq_nonneg ‖k‖) (sub_nonneg.mpr hp.le)]
  have h' : d * ‖k‖^2 ≤ 4*‖k‖ := (mul_le_mul gap sq (sq_nonneg _) (norm_nonneg _)).trans
    (h.trans (by linarith))
  apply le_trans _ (le_max_right ..)
  apply (le_div_iff₀ hd).mpr
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < ‖k‖)).mp
  nlinarith

/-- Parametrize the cut by s=sinh(t), h=cosh(t), S=sinh(3t).
For J=±i√3 the two displayed numerators give genuine roots at
27z=4(1+S²). Branch assignment by analytic continuation is separate. -/
theorem cut_root {s h J : ℂ} (hc : h^2-s^2=1) (hJ : J^2 = -3)
    (hn : 4*s^3+3*s ≠ 0) :
    let S := 4*s^3+3*s
    let k := (s+J*h)/(2*S)
    (-4*S^2)*k^3 = 3*k+1 := by
  dsimp only
  have poly : (s+J*h)^3 + 3*(s+J*h) + 2*(4*s^3+3*s) = 0 := by
    linear_combination (3*s*h^2+J*h^3)*hJ - (9*s+3*J*h)*hc
  have cube : (s+J*h)^3 = -(3*(s+J*h)+2*(4*s^3+3*s)) := by
    linear_combination poly
  rw [div_pow, cube]
  generalize hS : 4*s^3+3*s = S at *
  field_simp [hn]
  ring

theorem cut_root_difference (s h J S : ℂ) (hn : S ≠ 0) :
    (s+J*h)/(2*S) - (s-J*h)/(2*S) = J*h/S := by
  field_simp
  ring

/-- The distance to the branch value is uniformly positive on every nonreal
straight ray. Multiplication by the conjugate of the ray direction exhibits
a constant imaginary part. -/
theorem nonreal_ray_gap {c : ℂ} (hc : c.im ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, d ≤ ‖4-27*(c*r)‖ := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ rfl)
  refine ⟨|4*c.im|/‖c‖, div_pos (abs_pos.mpr (mul_ne_zero (by norm_num) hc)) (norm_pos_iff.mpr hc0), ?_⟩
  intro r
  apply (div_le_iff₀ (norm_pos_iff.mpr hc0)).mpr
  have h := Complex.abs_im_le_norm ((4-27*(c*r))*star c)
  have him : ((4-27*(c*r))*star c).im = -(4*c.im) := by
    simp [Complex.mul_im, Complex.mul_re]; ring
  simpa only [him,abs_neg,norm_mul,norm_star] using h

/-- K(0)=1 gives a linear estimate for K(z)-1 near zero from its own cubic,
and the branch bound extends it to the entire noncritical ray. -/
theorem cubic_ray_linear (K : ℝ → ℂ) (c : ℂ) {d : ℝ} (hd : 0 < d)
    (gap : ∀ (r : ℝ), 0 < r → d ≤ ‖4-27*(c*r)‖)
    (alg : ∀ (r : ℝ), 0 < r → (4-27*(c*r))*K r^3 = 3*K r+1)
    (h0 : Tendsto K (𝓝[>] 0) (𝓝 1)) :
    ∃ C : ℝ, ∀ r > 0, ‖K r-1‖ ≤ C*r := by
  let M := max 1 (4/d)
  have hm r (hr : 0 < r) : ‖K r‖ ≤ M := cubic_branch_bound hd (gap r hr) (alg r hr)
  have hz : Tendsto (fun r ↦ ‖2*K r+1‖) (𝓝[>] 0) (𝓝 ‖(2:ℂ)*1+1‖) :=
    ((tendsto_const_nhds.mul h0).add tendsto_const_nhds).norm
  have hn := hz.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < ‖(2:ℂ)*1+1‖))
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn)
  refine ⟨max (27*‖c‖*M^3) ((M+1)/δ),fun r hr ↦ ?_⟩
  by_cases hrδ : r < δ
  · have hden := hnear (y := r) (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ) hr
    have he : (K r-1)*(2*K r+1)^2 = 27*(c*r)*K r^3 := by
      linear_combination alg r hr
    have hnorm := congrArg norm he
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hnorm
    norm_num at hnorm
    calc ‖K r-1‖ ≤ ‖K r-1‖ * ‖2*K r+1‖^2 :=
           le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hden.le)
         _ = _ := hnorm
         _ ≤ 27*(‖c‖*r)*M^3 := by gcongr; exact hm r hr
         _ ≤ _ := by
           calc _ = (27*‖c‖*M^3)*r := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hr.le
  · have hnear' : ‖K r-1‖ ≤ M+1 := (norm_sub_le ..).trans (by simpa using add_le_add_right (hm r hr) 1)
    apply hnear'.trans
    have hM : 0 ≤ M := le_trans zero_le_one (le_max_left ..)
    calc M+1 = ((M+1)/δ)*δ := by field_simp
         _ ≤ ((M+1)/δ)*r := mul_le_mul_of_nonneg_left (le_of_not_gt hrδ) (by positivity)
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hr.le

/-- On one lateral ray the difference of the two normalized branches is O(r).
The cubic rescaling r=u²/n³ and prefactor 1/n produce the summable n⁻⁴ bound.
A complex weight can contain a rotating phase as well as exponential damping. -/
theorem cubic_lateral_interchange (K weight : ℝ → ℂ) (C : ℝ)
    (hK : ContinuousOn K (Ioi 0)) (hw : Continuous weight)
    (hlin : ∀ r > 0, ‖K r‖ ≤ C*r) (hdamp : ∀ u > 0, ‖weight u‖ ≤ exp (-u)) :
    let t := fun (n : ℕ) (u : ℝ) ↦ weight u * (((n+1 : ℕ) : ℝ)⁻¹ • K (u^2 / ((n+1 : ℕ) : ℝ)^3))
    HasSum (fun n ↦ ∫ u in Ioi (0:ℝ), t n u) (∫ u in Ioi (0:ℝ), ∑' n, t n u) := by
  intro t
  let b (n : ℕ) := (((n+1:ℕ):ℝ)^4)⁻¹
  let M (u : ℝ) := C*(exp (-u)*u^2)
  have hb : Summable b := (summable_nat_add_iff 1).2 (summable_nat_pow_inv.mpr (by decide : 1 < 4))
  have hi : IntegrableOn M (Ioi 0) := by
    simpa only [M, IntegrableOn, show (3:ℝ)-1=2 by norm_num, rpow_two] using!
      (GammaIntegral_convergent (s := 3) (by norm_num)).const_mul C
  have hm (n : ℕ) : AEStronglyMeasurable (t n) (volume.restrict (Ioi 0)) := by
    let k : ℝ := (n+1:ℕ)
    have hk : 0 < k := by dsimp [k]; positivity
    have hc : ContinuousOn (fun u : ℝ ↦ K (u^2/k^3)) (Ioi 0) :=
      hK.comp ((continuous_id.pow 2).div_const (k^3)).continuousOn
        (fun _ hu ↦ div_pos (pow_pos hu 2) (pow_pos hk 3))
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact hw.continuousOn.mul (hc.const_smul k⁻¹)
  have hbound (n : ℕ) (u : ℝ) (hu : 0 < u) : ‖t n u‖ ≤ b n * M u := by
    let k : ℝ := (n+1 : ℕ)
    have hk : 0 < k := by dsimp [k]; positivity
    change ‖weight u * (k⁻¹ • K (u^2/k^3))‖ ≤ (k^4)⁻¹ * (C*(exp (-u)*u^2))
    rw [norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
    calc _ ≤ exp (-u) * (k⁻¹ * (C*(u^2/k^3))) := mul_le_mul (hdamp u hu)
           (mul_le_mul_of_nonneg_left (hlin _ (div_pos (pow_pos hu 2) (pow_pos hk 3))) (inv_pos.mpr hk).le)
           (mul_nonneg (inv_pos.mpr hk).le (norm_nonneg _)) (exp_pos _).le
         _ = _ := by field_simp
  have hInt n := ((hi.const_mul (b n)).mono' (hm n)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (hbound n)))
  apply hasSum_integral_of_summable_integral_norm hInt
  apply Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) _ (hb.mul_right (∫ u in Ioi (0:ℝ), M u))
  intro n
  rw [← integral_const_mul]
  exact integral_mono_ae (hInt n).norm (hi.const_mul (b n))
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (hbound n))

/-- Termwise lateral integration for the actual cubic algebraic equation.
The remaining inputs here describe branch continuations on a single nonreal
ray and its opposite. A contour-jump identity is a separate assertion. -/
theorem normalized_branches_interchange (P Q weight : ℝ → ℂ) (c : ℂ) (hc : c.im ≠ 0)
    (hP : ContinuousOn P (Ioi 0)) (hQ : ContinuousOn Q (Ioi 0))
    (p0 : Tendsto P (𝓝[>] 0) (𝓝 1)) (q0 : Tendsto Q (𝓝[>] 0) (𝓝 1))
    (ap : ∀ (r : ℝ), 0 < r → (4-27*(c*r))*P r^3 = 3*P r+1)
    (aq : ∀ (r : ℝ), 0 < r → (4-27*(-c*r))*Q r^3 = 3*Q r+1)
    (hw : Continuous weight) (hdamp : ∀ u > 0, ‖weight u‖ ≤ exp (-u)) :
    let t := fun (n : ℕ) (u : ℝ) ↦ weight u * (((n+1 : ℕ) : ℝ)⁻¹ •
      (P (u^2 / ((n+1 : ℕ) : ℝ)^3) - Q (u^2 / ((n+1 : ℕ) : ℝ)^3)))
    HasSum (fun n ↦ ∫ u in Ioi (0:ℝ), t n u) (∫ u in Ioi (0:ℝ), ∑' n, t n u) := by
  obtain ⟨d,hd,hgap⟩ := nonreal_ray_gap hc
  obtain ⟨e,he,hegap⟩ := nonreal_ray_gap (c := -c) (by simpa using hc)
  obtain ⟨A,hA⟩ := cubic_ray_linear P c hd (fun r _ ↦ hgap r) ap p0
  obtain ⟨B,hB⟩ := cubic_ray_linear Q (-c) he (fun r _ ↦ hegap r) aq q0
  apply cubic_lateral_interchange (fun r ↦ P r-Q r) weight (A+B) (hP.sub hQ) hw _ hdamp
  intro r hr
  calc ‖P r-Q r‖ = ‖(P r-1)-(Q r-1)‖ := by rw [sub_sub_sub_cancel_right]
       _ ≤ ‖P r-1‖ + ‖Q r-1‖ := norm_sub_le ..
       _ ≤ _ := by rw [add_mul]; exact add_le_add (hA r hr) (hB r hr)

end
end CubicTheta
end Helminen_CubicLateral

section Helminen_CutContour
/-! In the coordinate r = sin θ the branch denominator disappears from the
Laplace differential. The two determinations of the cut lie at π/2 ± iy. -/
namespace CubicTheta
open Complex Filter MeasureTheory
open scoped Topology
noncomputable section

def stripKernel (z ν : ℝ) (θ : ℂ) : ℂ :=
  exp (-(z : ℂ) * sin θ) * cos ((ν : ℂ) * θ)

theorem stripKernel_entire (z ν : ℝ) : Differentiable ℂ (stripKernel z ν) := by
  unfold stripKernel
  fun_prop

/-- The Jacobian from r=sin θ removes the apparent pole in the kernel. -/
theorem strip_pullback (z ν : ℝ) (θ : ℂ) (h : cos θ ≠ 0) :
    exp (-(z : ℂ) * sin θ) * (cos ((ν : ℂ) * θ) / cos θ) * cos θ =
    stripKernel z ν θ := by
  unfold stripKernel
  field_simp

/-- The exact upper-minus-lower integrand. The factor I comes from the
orientations of the two vertical sides in θ. -/
theorem cut_pair (z ν y : ℝ) :
    stripKernel z ν (↑(Real.pi/2) + y*I) +
    stripKernel z ν (↑(Real.pi/2) + ↑(-y)*I) =
    ↑(2 * Real.cos (ν*(Real.pi/2)) * Real.exp (-z*Real.cosh y) * Real.cosh (ν*y)) := by
  have hs (v : ℝ) : sin (↑(Real.pi/2) + v*I) = (Real.cosh v : ℂ) := by
    rw [sin_add, ← ofReal_sin, ← ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [cos_mul_I]
  unfold stripKernel
  rw [hs,hs,Real.cosh_neg, ← mul_add, cos_add_cos]
  have ha : ((ν : ℂ)*(↑(Real.pi/2) + y*I) + ν*(↑(Real.pi/2) + ↑(-y)*I))/2 =
      ↑(ν*(Real.pi/2)) := by push_cast; ring
  have hb : ((ν : ℂ)*(↑(Real.pi/2) + y*I) - ν*(↑(Real.pi/2) + ↑(-y)*I))/2 =
      ↑(ν*y)*I := by push_cast; ring
  rw [ha,hb,cos_mul_I]
  push_cast
  ring

def vertical (z ν a l h : ℝ) : ℂ :=
  I * ∫ y : ℝ in l..h, stripKernel z ν (a+y*I)

def connector (z ν a b y : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, stripKernel z ν (x+y*I)

/-- Finite contour deformation; the only errors are the two remote connectors. -/
theorem strip_rectangle (z ν a b Y : ℝ) :
    vertical z ν a (-Y) Y = vertical z ν b (-Y) Y +
      connector z ν a b (-Y) - connector z ν a b Y := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (stripKernel z ν)
    (⟨a,-Y⟩ : ℂ) (⟨b,Y⟩ : ℂ) (stripKernel_entire z ν).differentiableOn
  simp only [smul_eq_mul] at h
  unfold vertical connector
  linear_combination -h

theorem vertical_cut (z ν Y : ℝ) :
    vertical z ν (Real.pi/2) (-Y) Y =
    I * ∫ y : ℝ in 0..Y,
      (↑(2 * Real.cos (ν*(Real.pi/2)) * Real.exp (-z*Real.cosh y) * Real.cosh (ν*y)) : ℂ) := by
  let f := fun y : ℝ ↦ stripKernel z ν (↑(Real.pi/2) + y*I)
  have hf : Continuous f := (stripKernel_entire z ν).continuous.comp (by fun_prop)
  unfold vertical
  change I * (∫ y in -Y..Y, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Y) 0) (hf.intervalIntegrable 0 Y)]
  have hneg := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Y)
  rw [neg_zero] at hneg
  rw [← hneg, ← intervalIntegral.integral_add (show IntervalIntegrable (fun y ↦ f (-y)) volume 0 Y from (hf.comp continuous_neg).intervalIntegrable ..)
    (hf.intervalIntegrable ..)]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  exact (add_comm ..).trans (cut_pair z ν y)

private theorem cos_bound (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div]
  norm_num
  have h := norm_add_le (exp (w*I)) (exp (-w*I))
  simp [Complex.norm_exp] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self w.im),
    Real.exp_le_exp.mpr (neg_le_abs w.im)]

private theorem strip_bound (z ν x y : ℝ) :
    ‖stripKernel z ν (x+y*I)‖ ≤ Real.exp (-z*Real.sin x*Real.cosh y + |ν| * |y|) := by
  have h := cos_bound ((ν : ℂ)*(x+y*I))
  simp [abs_mul] at h
  unfold stripKernel
  rw [norm_mul,Complex.norm_exp,Real.exp_add]
  have hr : (-(z : ℂ)*sin (x+y*I)).re = -z*Real.sin x*Real.cosh y := by
    rw [sin_add,sin_mul_I,cos_mul_I,← ofReal_sin,← ofReal_cos,← ofReal_sinh,← ofReal_cosh]
    simp [Complex.mul_re, -ofReal_sin]; ring
  rw [hr]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- A uniform integrable exponential bound for the entire lifted integrand. -/
private theorem damping {c : ℝ} (hc : 0 < c) (b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    -c*Real.cosh v + b*v ≤ (b+1)^2/c-v := by
  have hq : v^2/4 ≤ Real.cosh v := by
    rw [Real.cosh_eq]
    linarith [Real.quadratic_le_exp_of_nonneg hv, Real.exp_pos (-v)]
  have hs := sq_nonneg (c*v-2*(b+1))
  have hp := mul_le_mul_of_nonneg_left hq hc.le
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hc).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp hc.le]

private theorem connector_estimate {z a lo b : ℝ} (hz : 0 < z) (ha : 0 < lo) (hla : lo ≤ a)
    (hab : a ≤ b) (hb : b ≤ Real.pi/2) (ν y : ℝ) :
    ‖connector z ν a b y‖ ≤
      (Real.exp ((|ν|+1)^2/(z*Real.sin lo)) * Real.exp (-|y|)) * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos] : lo < Real.pi)
  have hax := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (hx.2.trans hb) (hla.trans hx.1.le)
  apply (strip_bound z ν x y).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hd := damping (mul_pos hz hsa) |ν| (abs_nonneg y)
  rw [Real.cosh_abs] at hd
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax hz.le) (Real.cosh_pos y).le
  linarith

private theorem connector_vanish {z lo b : ℝ} (hz : 0 < z) (ha : 0 < lo)
    (hb : b ≤ Real.pi/2) (a : ℝ → ℝ) (hband : ∀ᶠ Y : ℝ in atTop, lo ≤ a Y ∧ a Y ≤ b)
    (ν : ℝ) (side : ℝ → ℝ) (hs : ∀ᶠ Y : ℝ in atTop, |side Y| = Y) :
    Tendsto (fun Y ↦ connector z ν (a Y) b (side Y)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun Y : ℝ ↦ (Real.exp ((|ν|+1)^2/(z*Real.sin lo)) * Real.exp (-Y)) * (b-lo))
  · filter_upwards [hs,hband] with Y h hy
    have he := connector_estimate hz ha hy.1 hy.2 hb ν (side Y)
    rw [h, abs_of_nonneg (sub_nonneg.mpr hy.2)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 b) (by positivity))
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (Real.exp ((|ν|+1)^2/(z*Real.sin lo)))).mul_const (b-lo)

/-- The full improper jump for contours lifting to Re θ = a. The integral
on the right is the defining integral of the modified Bessel K times the
Stokes multiplier. Here ν=1/3 gives the cube-series wave. -/
theorem strip_jump {z lo : ℝ} (hz : 0 < z) (ha : 0 < lo) (a : ℝ → ℝ)
    (hb : ∀ᶠ Y : ℝ in atTop, lo ≤ a Y ∧ a Y ≤ Real.pi/2) (ν : ℝ) :
    Tendsto (fun Y ↦ vertical z ν (a Y) (-Y) Y) atTop
      (𝓝 (I * ∫ y in Set.Ioi (0:ℝ),
        (↑(2 * Real.cos (ν*(Real.pi/2)) * Real.exp (-z*Real.cosh y) * Real.cosh (ν*y)) : ℂ))) := by
  let f := fun y : ℝ ↦ (↑(2 * Real.cos (ν*(Real.pi/2)) * Real.exp (-z*Real.cosh y) *
    Real.cosh (ν*y)) : ℂ)
  let C := Real.exp ((|ν|+1)^2/z)
  have hi : IntegrableOn f (Set.Ioi 0) := by
    have he := (integrableOn_exp_neg_Ioi 0).const_mul (2*C)
    have hf : Continuous f := by dsimp [f]; fun_prop
    apply he.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hpair := cut_pair z ν y
    change ‖f y‖ ≤ 2*C*Real.exp (-y)
    dsimp only [f]
    rw [← hpair]
    apply (norm_add_le ..).trans
    have h1 := strip_bound z ν (Real.pi/2) y
    have h2 := strip_bound z ν (Real.pi/2) (-y)
    have h3 := Real.exp_le_exp.mpr (damping hz |ν| (le_of_lt hy))
    simp only [Real.sin_pi_div_two, mul_one,Real.cosh_neg, abs_neg, abs_of_pos (Set.mem_Ioi.mp hy)] at h1 h2
    rw [sub_eq_add_neg, Real.exp_add ((|ν|+1)^2/z)] at h3
    dsimp [C]
    linarith
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul I
  have hup := connector_vanish hz ha le_rfl a hb ν id
    ((eventually_ge_atTop (0:ℝ)).mono fun Y h ↦ abs_of_nonneg h)
  have hdn := connector_vanish hz ha le_rfl a hb ν (fun Y ↦ -Y)
    ((eventually_ge_atTop (0:ℝ)).mono fun Y h ↦ (abs_neg Y).trans (abs_of_nonneg h))
  have ht := (hlim.add hdn).sub hup
  simp only [add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards with Y
  rw [strip_rectangle z ν (a Y) (Real.pi/2) Y, vertical_cut]
  rfl

theorem cubic_uniformization (θ : ℂ) (h : cos θ ≠ 0) :
    4*(1-sin θ^2)*(cos (θ/3)/cos θ)^3 = 3*(cos (θ/3)/cos θ)+1 := by
  have ht := Complex.cos_three_mul (θ/3)
  rw [show 3*(θ/3) = θ by ring] at ht
  rw [show 1-sin θ^2 = cos θ^2 by linear_combination -(Complex.sin_sq_add_cos_sq θ)]
  field_simp [h]
  linear_combination -ht

/-- Horizontal coordinate of the upper/lower endpoints of a straight ray of
slope ±k in the original r-plane, at height ±y in its sine lift. -/
def rayAngle (k y : ℝ) := Real.arctan (Real.tanh y / k)

theorem ray_slope {k : ℝ} (hk : 0 < k) (y : ℝ) :
    let r := sin (↑(rayAngle k y) + y*I)
    r.im = k*r.re := by
  dsimp only
  rw [sin_add, sin_mul_I, cos_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos]
  simp [Complex.mul_re, Complex.mul_im, -ofReal_sin, -ofReal_cos, -ofReal_sinh]
  have ht := Real.tan_arctan (Real.tanh y/k)
  change Real.tan (rayAngle k y) = Real.tanh y/k at ht
  rw [Real.tan_eq_sin_div_cos,Real.tanh_eq_sinh_div_cosh] at ht
  have hc := (Real.cos_arctan_pos (Real.tanh y/k)).ne'
  change Real.cos (rayAngle k y) ≠ 0 at hc
  field_simp [hc,(Real.cosh_pos y).ne',hk.ne'] at ht
  linarith

private theorem rayAngle_band {k : ℝ} (hk : 0 < k) :
    ∀ᶠ Y : ℝ in atTop, Real.arctan ((1/3)/k) ≤ rayAngle k Y ∧ rayAngle k Y ≤ Real.pi/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
  refine ⟨Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right ?_ hk.le),
    (Real.arctan_lt_pi_div_two _).le⟩
  rw [Real.tanh_eq, le_div_iff₀ (by positivity)]
  have hpos := Real.add_one_le_exp Y
  have hneg := Real.exp_le_one_iff.mpr (by linarith : -Y ≤ 0)
  linarith

private theorem primitive_path {G f : ℂ → ℂ} (hf : Continuous f)
    (hg : ∀ w, HasDerivAt G (f w) w)
    {γ γ' : ℝ → ℂ} (hγ : ∀ y, HasDerivAt γ (γ' y) y) (hc : Continuous γ') (l h : ℝ) :
    (∫ y in l..h, γ' y * f (γ y)) = G (γ h) - G (γ l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G ∘ γ)
  · intro y _
    exact (hg (γ y)).scomp y (hγ y)
  · exact (hc.mul (hf.comp
      (continuous_iff_continuousAt.mpr fun y ↦ (hγ y).continuousAt))).intervalIntegrable ..

def rayPath (k sign y : ℝ) : ℂ := ↑(rayAngle k y) + ↑y * (↑sign * I)

private theorem ray_smooth (k sign : ℝ) : ContDiff ℝ 1 (rayPath k sign) := by
  have ha : ContDiff ℝ 1 (rayAngle k) := by
    unfold rayAngle
    simp only [Real.tanh_eq_sinh_div_cosh]
    apply ContDiff.arctan
    exact (Real.contDiff_sinh.div Real.contDiff_cosh (fun y ↦ (Real.cosh_pos y).ne')).div_const k
  exact (Complex.ofRealCLM.contDiff.comp ha).add
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

def rayIntegral (z ν k sign Y : ℝ) : ℂ :=
  ∫ y in 0..Y, deriv (rayPath k sign) y * stripKernel z ν (rayPath k sign y)

/-- Improper lateral jump on the two lifted paths from the origin. The preceding
slope identity identifies their sine images. No cancellation assumption or
asymptotic representation is an input. -/
theorem ray_jump {z k : ℝ} (hz : 0 < z) (hk : 0 < k) (ν : ℝ) :
    Tendsto (fun Y ↦ rayIntegral z ν k 1 Y - rayIntegral z ν k (-1) Y) atTop
      (𝓝 (I * ∫ y in Set.Ioi (0:ℝ),
        (↑(2 * Real.cos (ν*(Real.pi/2)) * Real.exp (-z*Real.cosh y) * Real.cosh (ν*y)) : ℂ))) := by
  obtain ⟨G,hG⟩ := (stripKernel_entire z ν).isExactOn_univ
  have hg w := hG w (Set.mem_univ w)
  apply (strip_jump hz (Real.arctan_pos.mpr (div_pos (by norm_num) hk)) _
    (rayAngle_band hk) ν).congr'
  filter_upwards with Y
  have hr (s : ℝ) := primitive_path (stripKernel_entire z ν).continuous hg (fun y ↦ ((ray_smooth k s).differentiable
    (by norm_num)).differentiableAt.hasDerivAt (x := y))
    ((ray_smooth k s).continuous_deriv (by norm_num)) 0 Y
  have hv := primitive_path (stripKernel_entire z ν).continuous hg (γ := fun t : ℝ ↦ ↑(rayAngle k Y) + ↑t*I) (γ' := fun _ ↦ I)
    (fun t ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I |>.const_add (↑(rayAngle k Y) : ℂ))
    continuous_const (-Y) Y
  unfold vertical rayIntegral
  rw [← intervalIntegral.integral_const_mul, hv, hr 1, hr (-1)]
  simp [rayPath,rayAngle,sub_eq_add_neg]

/-- The cubic wave with the manuscript's sign and normalization. -/
theorem cubic_ray_wave {z k : ℝ} (hz : 0 < z) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun Y ↦ (-(z : ℂ)/(2*↑Real.pi*I*n)) *
      (rayIntegral z (1/3) k 1 Y - rayIntegral z (1/3) k (-1) Y)) atTop
      (𝓝 ((-(↑(Real.sqrt 3) : ℂ)*z/(2*↑Real.pi*n)) *
        ∫ y in Set.Ioi (0:ℝ), (↑(Real.exp (-z*Real.cosh y)*Real.cosh (y/3)) : ℂ))) := by
  have h := (ray_jump hz hk (1/3)).const_mul (-(z : ℂ)/(2*↑Real.pi*I*n))
  have hcos : 2*Real.cos ((1/3)*(Real.pi/2)) = Real.sqrt 3 := by
    rw [show (1/3)*(Real.pi/2) = Real.pi/6 by ring, Real.cos_pi_div_six]; ring
  simp_rw [hcos,show ∀ y : ℝ, (1/3)*y = y/3 by intro y; ring, mul_assoc (Real.sqrt 3),
    Complex.ofReal_mul, integral_const_mul] at h
  simp only [Complex.ofReal_mul]
  convert h using 2
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, Nat.ne_of_gt hn]

/-- The original differential, integrated along r(y)=sin(θ(y)), with the
branch evaluated by continuation along the same lift. -/
def originalRay (z ν k sign Y : ℝ) : ℂ :=
  let θ := rayPath k sign
  ∫ y in 0..Y, deriv (fun t ↦ sin (θ t)) y *
    (exp (-(z : ℂ)*sin (θ y)) * (cos ((ν : ℂ)*θ y) / cos (θ y)))

theorem originalRay_eq (z ν k sign Y : ℝ) : originalRay z ν k sign Y = rayIntegral z ν k sign Y := by
  apply intervalIntegral.integral_congr
  intro y _
  let θ := rayPath k sign
  have hn : cos (θ y) ≠ 0 := by
    have hp : 0 < (cos (θ y)).re := by
      change 0 < (cos (↑(rayAngle k y) + ↑y * (↑sign * I))).re
      rw [← mul_assoc, ← Complex.ofReal_mul, cos_add, cos_mul_I, sin_mul_I,
        ← ofReal_cos, ← ofReal_sin, ← ofReal_sinh, ← ofReal_cosh]
      simp [Complex.mul_re, -ofReal_cos, -ofReal_sin, -ofReal_cosh, -ofReal_sinh]
      exact mul_pos (Real.cos_arctan_pos _) (Real.cosh_pos _)
    intro h
    simp [h] at hp
  have hd := (Complex.hasDerivAt_sin (θ y)).scomp y
    (((ray_smooth k sign).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := y))
  change deriv (sin ∘ θ) y * _ = _
  rw [hd.deriv]
  change (deriv θ y * cos (θ y)) * _ = deriv θ y * stripKernel z ν (θ y)
  change (deriv θ y * cos (θ y)) *
    (exp (-(z : ℂ)*sin (θ y)) * (cos ((ν : ℂ)*θ y) / cos (θ y))) = _
  unfold stripKernel
  field_simp [hn]

/-- Negative-argument companion after r=sinh θ. -/
def hyperKernel (z ν : ℝ) (θ : ℂ) : ℂ := exp (-(z : ℂ)*sinh θ) * cosh ((ν : ℂ)*θ)

private theorem hyper_entire (z ν : ℝ) : Differentiable ℂ (hyperKernel z ν) := by
  unfold hyperKernel
  fun_prop

def hyperPath (k sign y : ℝ) : ℂ := ↑y + ↑(sign*Real.arctan (k*Real.tanh y))*I

private theorem hyper_smooth (k sign : ℝ) : ContDiff ℝ 1 (hyperPath k sign) := by
  have ha : ContDiff ℝ 1 (fun y ↦ sign*Real.arctan (k*Real.tanh y)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact contDiff_const.mul ((contDiff_const.mul (Real.contDiff_sinh.div
      Real.contDiff_cosh (fun y ↦ (Real.cosh_pos y).ne'))).arctan)
  exact Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)

private theorem hyper_edge_bound {z k : ℝ} (hz : 0 < z) (ν : ℝ) {Y v : ℝ}
    (hY : 0 ≤ Y) (hv : |v| ≤ Real.arctan k) :
    ‖hyperKernel z ν (Y+v*I)‖ ≤ Real.exp (z*Real.cos (Real.arctan k) +
      (|ν|+1)^2/(z*Real.cos (Real.arctan k))) * Real.exp (-Y) := by
  let c := z*Real.cos (Real.arctan k)
  have hc : 0 < c := mul_pos hz (Real.cos_arctan_pos _)
  have hcos : Real.cos (Real.arctan k) ≤ Real.cos v := by
    simpa using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v)
      (le_trans (Real.arctan_lt_pi_div_two k).le (by linarith [Real.pi_pos])) hv
  have hw := cos_bound (((ν : ℂ)*(Y+v*I))*I)
  rw [cos_mul_I] at hw
  simp [abs_mul, abs_of_nonneg hY] at hw
  unfold hyperKernel
  rw [norm_mul,Complex.norm_exp]
  have hr : (-(z : ℂ)*sinh (Y+v*I)).re = -z*Real.sinh Y*Real.cos v := by
    rw [sinh_add, sinh_mul_I,cosh_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    simp [Complex.mul_re, -ofReal_sinh, -ofReal_cos]; ring
  rw [hr]
  apply (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := damping hc |ν| hY
  have h2 : Real.cosh Y - Real.sinh Y ≤ 1 := by
    rw [Real.cosh_eq,Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hY)]
  have h3 := mul_le_mul_of_nonneg_left hcos (mul_nonneg hz.le (Real.sinh_nonneg_iff.mpr hY))
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  dsimp [c] at *
  linarith

def hyperRay (z ν k sign Y : ℝ) : ℂ :=
  ∫ y in 0..Y, deriv (hyperPath k sign) y * hyperKernel z ν (hyperPath k sign y)

/-- The entire negative-argument companion has zero lateral jump. -/
theorem hyper_jump {z k : ℝ} (hz : 0 < z) (hk : 0 < k) (ν : ℝ) :
    Tendsto (fun Y ↦ hyperRay z ν k 1 Y - hyperRay z ν k (-1) Y) atTop (𝓝 0) := by
  obtain ⟨G,hG⟩ := (hyper_entire z ν).isExactOn_univ
  let g := hyperKernel z ν
  have hg w := hG w (Set.mem_univ w)
  let b := fun Y ↦ Real.arctan (k*Real.tanh Y)
  have edge (Y : ℝ) : hyperRay z ν k 1 Y - hyperRay z ν k (-1) Y =
      I*(∫ v in -(b Y)..b Y, g (Y+v*I)) := by
    have hr (s : ℝ) := primitive_path (hyper_entire z ν).continuous hg (fun y ↦ ((hyper_smooth k s).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := y)) ((hyper_smooth k s).continuous_deriv (by norm_num)) 0 Y
    have hv := primitive_path (hyper_entire z ν).continuous hg (γ := fun v : ℝ ↦ ↑Y + ↑v*I) (γ' := fun _ ↦ I)
      (fun v ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const I |>.const_add (Y : ℂ))
      continuous_const (-(b Y)) (b Y)
    unfold hyperRay
    rw [← intervalIntegral.integral_const_mul,hv]
    change (∫ y in 0..Y, _ * g _) - (∫ y in 0..Y, _ * g _) = _
    rw [hr 1, hr (-1)]
    simp [hyperPath,b]
  let C := Real.exp (z*Real.cos (Real.arctan k)+(|ν|+1)^2/(z*Real.cos (Real.arctan k)))
  apply squeeze_zero_norm' (a := fun Y ↦ (C*Real.exp (-Y))*(2*Real.arctan k))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with Y hY
    have h0 : 0 ≤ b Y := Real.arctan_nonneg.mpr (mul_nonneg hk.le (by
      rw [Real.tanh_eq_sinh_div_cosh]; positivity))
    have h1 : b Y ≤ Real.arctan k := Real.arctan_le_arctan_iff.mpr
      (by simpa using mul_le_mul_of_nonneg_left (Real.tanh_lt_one Y).le hk.le)
    rw [edge,norm_mul,norm_I,one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v : ℝ ↦ g (Y+v*I))
      (a := -(b Y)) (b := b Y) (C := C*Real.exp (-Y)) (by
        intro v hv
        rw [Set.uIoc_of_le (by linarith)] at hv
        exact hyper_edge_bound hz ν hY ((abs_le.mpr ⟨hv.1.le,hv.2⟩).trans h1))
    rw [abs_of_nonneg (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by dsimp [C]; positivity))
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const (2*Real.arctan k)

theorem hyper_ray_slope (k y : ℝ) :
    let r := sinh (hyperPath k 1 y)
    r.im = k*r.re := by
  dsimp only [hyperPath]
  simp only [one_mul,sinh_add,sinh_mul_I,cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_cos, ← ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, -ofReal_sin, -ofReal_cos, -ofReal_sinh, -ofReal_cosh]
  have h := Real.tan_arctan (k*Real.tanh y)
  rw [Real.tan_eq_sin_div_cos,Real.tanh_eq_sinh_div_cosh] at h
  field_simp [(Real.cos_arctan_pos _).ne', (Real.cosh_pos y).ne'] at h
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
  linarith

/-- The actual single Borel summand: positive-argument jump minus the
negative-argument companion, with both lifted from the origin. -/
theorem cubic_single_jump {z k : ℝ} (hz : 0 < z) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun Y ↦ (-(z : ℂ)/(2*↑Real.pi*I*n)) *
      ((originalRay z (1/3) k 1 Y - originalRay z (1/3) k (-1) Y) -
       (hyperRay z (1/3) k 1 Y - hyperRay z (1/3) k (-1) Y))) atTop
      (𝓝 ((-(↑(Real.sqrt 3) : ℂ)*z/(2*↑Real.pi*n)) *
        ∫ y in Set.Ioi (0:ℝ), (↑(Real.exp (-z*Real.cosh y)*Real.cosh (y/3)) : ℂ))) := by
  have h0 := (hyper_jump hz hk (1/3)).const_mul (-(z : ℂ)/(2*↑Real.pi*I*n))
  simpa only [originalRay_eq,mul_sub _ (rayIntegral .. - rayIntegral ..),mul_zero,sub_zero]
    using (cubic_ray_wave hz hk n hn).sub h0

end
end CubicTheta
end Helminen_CutContour

section Helminen_KernelAnalytic
/-! Holomorphic closure of the primitive convolution on a common star-shaped
domain. Integrating on a fixed segment gives a compact parameter space. -/
namespace CubicTheta
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def complexConvolution (F G : ℂ → ℂ) (z : ℂ) :=
  z * ∫ t : ℝ in Ioc 0 1, F (t*z) * G ((1-t:ℝ)*z)

/-- An open common domain stable under contraction toward zero suffices. -/
theorem complexConvolution_analytic {U : Set ℂ} (hU : IsOpen U)
    (star : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ U)
    {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U) :
    AnalyticOnNhd ℂ (complexConvolution F G) U := by
  let f (z : ℂ) (t : ℝ) := F (t*z) * G ((1-t:ℝ)*z)
  let D (z : ℂ) (t : ℝ) := deriv F (t*z) * t * G ((1-t:ℝ)*z) +
      F (t*z) * (deriv G ((1-t:ℝ)*z) * (1-t:ℝ))
  let S := U ×ˢ Icc (0:ℝ) 1
  have refl (t : ℝ) (ht : t ∈ Icc 0 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have m1 : MapsTo (fun p : ℂ × ℝ ↦ (p.2:ℂ)*p.1) S U := fun _ hp ↦ star _ hp.1 _ hp.2
  have m2 : MapsTo (fun p : ℂ × ℝ ↦ ((1-p.2:ℝ):ℂ)*p.1) S U :=
    fun _ hp ↦ star _ hp.1 _ (refl _ hp.2)
  have c1 : Continuous (fun p : ℂ × ℝ ↦ (p.2:ℂ)*p.1) := by fun_prop
  have c2 : Continuous (fun p : ℂ × ℝ ↦ ((1-p.2:ℝ):ℂ)*p.1) := by fun_prop
  have cf : ContinuousOn f.uncurry S := (hF.continuousOn.comp c1.continuousOn m1).mul
    (hG.continuousOn.comp c2.continuousOn m2)
  have cd : ContinuousOn D.uncurry S := by
    exact (((hF.deriv.continuousOn.comp c1.continuousOn m1).mul
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul
      (hG.continuousOn.comp c2.continuousOn m2)).add
      ((hF.continuousOn.comp c1.continuousOn m1).mul
        ((hG.deriv.continuousOn.comp c2.continuousOn m2).mul
          (by fun_prop : Continuous (fun p : ℂ × ℝ ↦ ((1-p.2:ℝ):ℂ))).continuousOn))
  have derivAt (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (f · t) (D z t) z := by
    have h1 := (hF _ (star z hz t ht)).differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (t:ℂ))
    have h2 := (hG _ (star z hz _ (refl t ht))).differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ((1-t:ℝ):ℂ))
    simpa only [mul_one, Function.comp_def, id_eq, D, f] using! h1.mul h2
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  apply DifferentiableWithinAt.mul differentiableWithinAt_id
  apply DifferentiableAt.differentiableWithinAt
  apply HasFDerivAt.differentiableAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have half_pos : 0 < ε / 2 := by linarith
  have hclosed : Metric.closedBall z (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hsub : Metric.ball z (ε / 2) ⊆ U := Metric.ball_subset_closedBall.trans hclosed
  let D' (w : ℂ) (t : ℝ) : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ (D w t)
  have cD' : ContinuousOn D'.uncurry S := by
    apply ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn cd).congr
    intro p _
    apply ContinuousLinearMap.ext
    intro v
    exact mul_comm _ _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (x := z) (r := ε / 2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
      ((continuous_norm.comp_continuousOn cD').mono (Set.prod_mono hclosed Subset.rfl))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := D') (bound := fun _ ↦ C) (Metric.ball_mem_nhds z half_pos)
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact (cf.uncurry_left w hw).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  · exact (cf.uncurry_left z hz).integrableOn_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by simp)
  · exact (cD'.uncurry_left z hz).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht w hw
    exact hC ⟨(w, t), ⟨Metric.ball_subset_closedBall hw, Ioc_subset_Icc_self ht⟩, rfl⟩
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht w hw
    exact (derivAt w (hsub hw) t (Ioc_subset_Icc_self ht)).hasFDerivAt

theorem complexConvolution_real (F G : ℂ → ℂ) (v : ℝ) :
    complexConvolution F G v = borelProduct (fun t : ℝ ↦ F t) (fun t : ℝ ↦ G t) v := by
  unfold complexConvolution borelProduct
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun t : ℝ ↦ F t * G (v-t)) v
  rw [mul_zero,mul_one] at h
  simp only [Complex.ofReal_sub] at *
  rw [← h]
  change (v:ℂ) * _ = (v:ℂ) * _
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.ofReal_mul, Complex.ofReal_one]
  congr 2 <;> ring

/-- The real kernels passed to the Watson lemma inherit analyticity from the
complex convolution on the shared domain. -/
theorem borelProduct_analytic {U : Set ℂ} (hU : IsOpen U)
    (star : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ U)
    (ray : ∀ x : ℝ, 0 ≤ x → (x:ℂ) ∈ U)
    {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U) :
    AnalyticOnNhd ℝ (borelProduct (fun u : ℝ ↦ F u) (fun u : ℝ ↦ G u)) (Ici 0) := by
  have eqn : (fun v : ℝ ↦ complexConvolution F G v) =
      borelProduct (fun u : ℝ ↦ F u) (fun u : ℝ ↦ G u) := funext (complexConvolution_real F G)
  rw [← eqn]
  intro v hv
  exact ((complexConvolution_analytic hU star hF hG) _ (ray v hv)).restrictScalars.comp
    (Complex.ofRealCLM.analyticAt v)

end
end CubicTheta
end Helminen_KernelAnalytic

section Helminen_DirectionalLaplace
/-! Unnormalized complex-frequency Laplace transforms of exponential-type
densities. Keeping a constant separately gives ordinary convolution as the
product law, without differentiating the convolution. -/
namespace CubicTheta
open Complex Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def ExpType (F : ℝ → ℂ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u ≥ 0, ‖F u‖ ≤ C * Real.exp (D*u)

theorem ExpType.common {F G : ℝ → ℂ} (hf : ExpType F) (hg : ExpType G) :
    ∃ C E D : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ D ∧
      (∀ u ≥ 0, ‖F u‖ ≤ C * Real.exp (D*u)) ∧ (∀ u ≥ 0, ‖G u‖ ≤ E * Real.exp (D*u)) := by
  obtain ⟨C,D,hc,hd,hf⟩ := hf
  obtain ⟨E,T,he,ht,hg⟩ := hg
  refine ⟨C,E,max D T,hc,he,hd.trans (le_max_left ..),?_,?_⟩
  · intro u hu; exact (hf u hu).trans (by gcongr; exact le_max_left ..)
  · intro u hu; exact (hg u hu).trans (by gcongr; exact le_max_right ..)

theorem ExpType.add {F G : ℝ → ℂ} (hf : ExpType F) (hg : ExpType G) :
    ExpType (fun u ↦ F u + G u) := by
  obtain ⟨C,E,D,hc,he,hd,hf,hg⟩ := hf.common hg
  refine ⟨C+E,D,by positivity,hd,fun u hu ↦ ?_⟩
  rw [add_mul]; exact (norm_add_le ..).trans (add_le_add (hf u hu) (hg u hu))

theorem ExpType.scale {F : ℝ → ℂ} (hf : ExpType F) (a : ℂ) : ExpType (fun u ↦ a * F u) := by
  obtain ⟨C,D,hc,hd,hf⟩ := hf
  refine ⟨‖a‖*C,D,by positivity,hd,fun u hu ↦ ?_⟩
  rw [norm_mul,mul_assoc]; gcongr; exact hf u hu

theorem ExpType.times_u {F : ℝ → ℂ} (hf : ExpType F) : ExpType (fun u ↦ (u:ℂ)*F u) := by
  obtain ⟨C,D,hc,hd,hf⟩ := hf
  refine ⟨C,D+1,hc,by positivity,fun u hu ↦ ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,add_mul,one_mul,Real.exp_add]
  calc u * ‖F u‖ ≤ Real.exp u * (C*Real.exp (D*u)) :=
         mul_le_mul (by linarith [Real.add_one_le_exp u]) (hf u hu) (norm_nonneg _) (Real.exp_pos _).le
       _ = _ := by ring

theorem ExpType.convolution {F G : ℝ → ℂ} (hf : ExpType F) (hg : ExpType G) :
    ExpType (borelProduct F G) := by
  obtain ⟨C,E,D,hc,he,hd,hf,hg⟩ := hf.common hg
  exact ⟨C*E,D+1,by positivity,by positivity,fun _ hu ↦ borelProduct_bound hc he hf hg hu⟩

def damped (p : ℂ) (F : ℝ → ℂ) (u : ℝ) := Complex.exp (-p*u) * F u

def complexLaplace (F : ℝ → ℂ) (p : ℂ) := ∫ u in Ioi (0:ℝ), damped p F u

theorem damped_norm (p : ℂ) (F : ℝ → ℂ) (u : ℝ) :
    ‖damped p F u‖ = Real.exp (-p.re*u) * ‖F u‖ := by
  simp [damped, Complex.norm_exp]

theorem damped_integrable {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0)) {C D : ℝ}
    (hf : ∀ u ≥ 0, ‖F u‖ ≤ C*Real.exp (D*u)) {p : ℂ} (hp : D < p.re) :
    IntegrableOn (damped p F) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hp) 0).const_mul C).mono'
  · exact ((by fun_prop : Continuous (fun u : ℝ ↦ Complex.exp (-p*u))).continuousOn.mul hc
      ).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [damped_norm]
  calc _ ≤ Real.exp (-p.re*u) * (C*Real.exp (D*u)) :=
         mul_le_mul_of_nonneg_left (hf u hu.le) (Real.exp_pos _).le
       _ = C*(Real.exp (-p.re*u)*Real.exp (D*u)) := by ring
       _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem complexLaplace_product {F G : ℝ → ℂ} {p : ℂ}
    (hf : IntegrableOn (damped p F) (Ioi 0)) (hg : IntegrableOn (damped p G) (Ioi 0)) :
    complexLaplace (borelProduct F G) p = complexLaplace F p * complexLaplace G p := by
  have h := integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  have inside (v : ℝ) : (∫ t in 0..v, damped p F t * damped p G (v-t)) =
      damped p (borelProduct F G) v := by
    unfold damped borelProduct
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _
    have he : Complex.exp (-p*v) = Complex.exp (-p*t)*Complex.exp (-p*↑(v-t)) := by
      rw [← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring
    rw [he]; ring
  simpa only [inside,complexLaplace] using h

theorem complexLaplace_derivative {F : ℝ → ℂ} (hc : ContinuousOn F (Ioi 0)) {C D : ℝ}
    (hf : ∀ u ≥ 0, ‖F u‖ ≤ C*Real.exp (D*u)) {p : ℂ} (hp : D+1 < p.re) :
    HasDerivAt (complexLaplace F) (-complexLaplace (fun u ↦ (u:ℂ)*F u) p) p := by
  let G := fun u : ℝ ↦ -(u:ℂ)*F u
  have meas (q : ℂ) {H : ℝ → ℂ} (hH : ContinuousOn H (Ioi 0)) :
      AEStronglyMeasurable (damped q H) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous (fun u : ℝ ↦ Complex.exp (-q*u))).continuousOn.mul hH
      ).aestronglyMeasurable measurableSet_Ioi
  have hi : IntegrableOn (fun u : ℝ ↦ C*(Real.exp (-u)*u)) (Ioi 0) := by
    simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, IntegrableOn] using!
      (Real.GammaIntegral_convergent (s := 2) (by norm_num)).const_mul C
  have hd (q : ℂ) (u : ℝ) : HasDerivAt (fun w ↦ damped w F u) (damped q G u) q := by
    have hbase : HasDerivAt (fun w : ℂ ↦ -w * (u : ℂ)) (-(u : ℂ)) q := by
      simpa only [mul_neg, neg_mul] using (hasDerivAt_mul_const (x := q) (-(u : ℂ)))
    simpa only [damped, G, mul_assoc] using hbase.cexp.mul_const (F u)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun q u ↦ damped q F u)
    (F' := fun q u ↦ damped q G u) (bound := fun u : ℝ ↦ C*(Real.exp (-u)*u))
    (s := {q : ℂ | D+1 < q.re}) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp)
    (.of_forall fun q ↦ meas q hc) (damped_integrable hc hf (by linarith : D < p.re))
    (meas p (continuous_ofReal.neg.continuousOn.mul hc)) (bound_integrable := hi)
  have hb : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ∀ q : ℂ, D+1 < q.re →
      ‖damped q G u‖ ≤ C*(Real.exp (-u)*u) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    change 0 < u at hu
    intro q hq
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf u hu.le)) (Real.exp_pos _)
    rw [damped_norm]
    simp only [G,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    calc _ ≤ Real.exp (-q.re*u)*(u*(C*Real.exp (D*u))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf u hu.le) hu.le) (Real.exp_pos _).le
         _ = (C*u)*(Real.exp (-q.re*u)*Real.exp (D*u)) := by ring
         _ ≤ (C*u)*Real.exp (-u) := by
           rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hq) hu])) (mul_nonneg hC hu.le)
         _ = _ := by ring
  have res := (h hb (ae_of_all _ fun u q _ ↦ hd q u)).2
  have eqn (u : ℝ) : damped p G u = -damped p (fun v ↦ (v:ℂ)*F v) u := by simp [damped,G]
  unfold complexLaplace
  simpa only [eqn,integral_neg] using! res

end
end CubicTheta
end Helminen_DirectionalLaplace

section Helminen_BorelTransfer
/-! A differential polynomial in directional Laplace sums has a single Borel
residual on the common star domain. Flatness in one direction detects the
zero residual, hence gives an exact identity in other directions. -/
namespace CubicTheta
open Set Complex MeasureTheory Filter
open scoped Topology
noncomputable section

structure Minor where
  atom : ℂ
  density : ℂ → ℂ

namespace Minor

def pull (d : ℂ) (F : ℂ → ℂ) (v : ℝ) := d * F (d*v)
def value (a : Minor) (d p : ℂ) := a.atom + complexLaplace (pull d a.density) (p*d)
def plus (a b : Minor) : Minor := ⟨a.atom + b.atom, fun z ↦ a.density z + b.density z⟩
def times (a b : Minor) : Minor := ⟨a.atom*b.atom, fun z ↦ a.atom*b.density z +
    b.atom*a.density z + complexConvolution a.density b.density z⟩
def jet (a : Minor) : Minor := ⟨0,fun z ↦ z*a.density z⟩

structure Domain (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  star : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ U

def ContainsRay (U : Set ℂ) (d : ℂ) := ∀ v : ℝ, 0 ≤ v → d*v ∈ U
def Good (a : Minor) (U : Set ℂ) (d : ℂ) :=
  AnalyticOnNhd ℂ a.density U ∧ ExpType (pull d a.density)

private theorem pull_conv (d : ℂ) (F G : ℂ → ℂ) :
    pull d (complexConvolution F G) = borelProduct (pull d F) (pull d G) := by
  funext v
  unfold pull
  rw [← complexConvolution_real (fun z ↦ d * F (d*z)) (fun z ↦ d * G (d*z)) v]
  unfold complexConvolution
  have eqn (t : ℝ) : d*F (d*((t:ℂ)*v)) * (d*G (d*((1-t:ℝ)*v))) =
      (d*d)*(F ((t:ℂ)*(d*v))*G ((1-t:ℝ)*(d*v))) := by
    rw [mul_left_comm d (t:ℂ),mul_left_comm d ((1-t:ℝ):ℂ)]; ring
  simp only [eqn,integral_const_mul]; ring

private theorem pull_plus (a b : Minor) (d : ℂ) :
    pull d (plus a b).density = fun v ↦ pull d a.density v + pull d b.density v := by
  funext v; simp [pull,plus,mul_add]

private theorem pull_times (a b : Minor) (d : ℂ) :
    pull d (times a b).density = fun v ↦ a.atom * pull d b.density v +
      b.atom * pull d a.density v + borelProduct (pull d a.density) (pull d b.density) v := by
  rw [← pull_conv]; funext v; simp only [pull,times]; ring

private theorem pull_jet (a : Minor) (d : ℂ) :
    pull d a.jet.density = fun v : ℝ ↦ d*((v:ℂ)*pull d a.density v) := by
  funext v; simp only [pull,jet]; ring

theorem Good.plus {a b : Minor} {U d} (ha : a.Good U d) (hb : b.Good U d) :
    (a.plus b).Good U d := ⟨ha.1.add hb.1,by rw [pull_plus]; exact ha.2.add hb.2⟩

theorem Good.times {a b : Minor} {U d} (hU : Domain U) (ha : a.Good U d) (hb : b.Good U d) :
    (a.times b).Good U d := by
  refine ⟨((analyticOnNhd_const.mul hb.1).add (analyticOnNhd_const.mul ha.1)).add
    (complexConvolution_analytic hU.isOpen hU.star ha.1 hb.1),?_⟩
  rw [pull_times]; exact ((hb.2.scale _).add (ha.2.scale _)).add (ha.2.convolution hb.2)

theorem Good.jet {a : Minor} {U d} (ha : a.Good U d) : a.jet.Good U d :=
  ⟨analyticOnNhd_id.mul ha.1,by rw [pull_jet]; exact ha.2.times_u.scale d⟩

private theorem pull_cont {a : Minor} {U d} (ray : ContainsRay U d) (ha : a.Good U d) :
    ContinuousOn (pull d a.density) (Ioi 0) :=
  continuousOn_const.mul (ha.1.continuousOn.comp (by fun_prop : Continuous
    (fun v : ℝ ↦ d*v)).continuousOn (fun v hv ↦ ray v hv.le))

/-- The filter of right half-planes in the rotated frequency. -/
def far (d : ℂ) : Filter ℂ := comap (fun p : ℂ ↦ (p*d).re) atTop

private theorem eventually_bound (d : ℂ) (R : ℝ) : ∀ᶠ p in far d, R < (p*d).re :=
  tendsto_comap.eventually (eventually_gt_atTop R)

private theorem Good.integrable {a : Minor} {U d} (ray : ContainsRay U d) (ha : a.Good U d) :
    ∀ᶠ p in far d, IntegrableOn (damped (p*d) (pull d a.density)) (Ioi 0) := by
  obtain ⟨_,D,_,_,hg⟩ := ha.2
  filter_upwards [eventually_bound d D] with p hp
  exact damped_integrable (pull_cont ray ha) hg hp

private theorem lap_add {F G : ℝ → ℂ} {p : ℂ}
    (hf : IntegrableOn (damped p F) (Ioi 0)) (hg : IntegrableOn (damped p G) (Ioi 0)) :
    complexLaplace (fun u ↦ F u + G u) p = complexLaplace F p + complexLaplace G p := by
  simpa only [complexLaplace,damped,mul_add] using! integral_add hf hg

private theorem lap_scale (F : ℝ → ℂ) (p c : ℂ) :
    complexLaplace (fun u ↦ c * F u) p = c * complexLaplace F p := by
  simp only [complexLaplace,damped,mul_left_comm _ c,integral_const_mul]

private theorem good_plus_value {a b : Minor} {U d} (ray : ContainsRay U d)
    (ha : a.Good U d) (hb : b.Good U d) :
    ∀ᶠ p in far d, (a.plus b).value d p = a.value d p + b.value d p := by
  filter_upwards [ha.integrable ray,hb.integrable ray] with p hp hq
  unfold value
  rw [pull_plus,lap_add hp hq]; change a.atom+b.atom+_ = _; ring

private theorem good_times_value {a b : Minor} {U d} (ray : ContainsRay U d)
    (hU : Domain U) (ha : a.Good U d) (hb : b.Good U d) :
    ∀ᶠ p in far d, (a.times b).value d p = a.value d p * b.value d p := by
  let l : Minor := ⟨0,fun z ↦ a.atom*b.density z⟩
  let r : Minor := ⟨0,fun z ↦ b.atom*a.density z⟩
  let k : Minor := ⟨0,complexConvolution a.density b.density⟩
  have eqL : pull d l.density = fun v ↦ a.atom * pull d b.density v := by funext v; simp [l,pull]; ring
  have eqR : pull d r.density = fun v ↦ b.atom * pull d a.density v := by funext v; simp [r,pull]; ring
  have hl : l.Good U d := ⟨analyticOnNhd_const.mul hb.1,by rw [eqL]; exact hb.2.scale _⟩
  have hr : r.Good U d := ⟨analyticOnNhd_const.mul ha.1,by rw [eqR]; exact ha.2.scale _⟩
  have hk : k.Good U d := ⟨complexConvolution_analytic hU.isOpen hU.star ha.1 hb.1,by
    change ExpType (pull d (complexConvolution _ _)); rw [pull_conv]; exact ha.2.convolution hb.2⟩
  filter_upwards [good_plus_value ray (hl.plus hr) hk,good_plus_value ray hl hr,
      ha.integrable ray,hb.integrable ray] with p hsum hparts hi hj
  have e : (a.times b).value d p = a.atom*b.atom + ((l.plus r).plus k).value d p := by
    simp [value,times,plus,l,r,k]
  rw [e,hsum,hparts]
  simp only [value,eqL,eqR,lap_scale,k,pull_conv,complexLaplace_product hi hj,l,r]; ring

private theorem good_jet_derivative {a : Minor} {U d} (ray : ContainsRay U d) (ha : a.Good U d) :
    ∀ᶠ p in far d, HasDerivAt (a.value d) (-a.jet.value d p) p := by
  obtain ⟨C,D,_,_,hg⟩ := ha.2
  filter_upwards [eventually_bound d (D+1)] with p hp
  have h := ((complexLaplace_derivative (pull_cont ray ha) hg hp).comp p
    ((hasDerivAt_id p).mul_const d)).const_add a.atom
  unfold value
  rw [pull_jet,lap_scale]
  simpa only [jet,zero_add,mul_comm d,neg_mul,
    Function.comp_def,id_eq,one_mul] using! h

/-- Multiplication by the frequency converts the unnormalized integral back
to the Watson normalization. -/
private theorem real_value (a : Minor) {x : ℝ} (hx : 0 < x) :
    (x:ℂ) * (a.value 1 x - a.atom) = raySum (fun v : ℝ ↦ a.density v) x := by
  rw [raySum_eq_weighted _ hx]
  simp [value,complexLaplace,pull,damped,weighted,Complex.real_smul,Complex.ofReal_exp]

/-- A constant plus a Laplace integral of an analytic density cannot be flat
on the positive real ray unless both the constant and the full density vanish. -/
theorem zero_of_flat {a : Minor} {U} (conn : IsPreconnected U) (ray : ContainsRay U 1)
    (ha : a.Good U 1) (flat : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ (x:ℂ)^n * a.value 1 x)
      atTop (𝓝 0)) : a.atom = 0 ∧ EqOn a.density 0 U := by
  have origin : (0:ℂ) ∈ U := by simpa using ray 0 le_rfl
  let F := fun u : ℝ ↦ a.density u
  have cont : ContinuousOn F (Ioi 0) := by simpa [F,pull,Function.comp_def] using (show ContinuousOn (fun v : ℝ ↦ 1*a.density (1*v)) (Ioi 0) from pull_cont ray ha)
  obtain ⟨C,D,_,hD,hg⟩ := ha.2
  have growth (u : ℝ) (hu : 0 < u) : ‖F u‖ ≤ C*Real.exp (D*u) := by
    simpa [F,pull] using hg u hu.le
  have lead (n : ℕ) (g : ℂ → ℂ) (hc : ContinuousAt g 0)
      (fac : ∀ᶠ z in 𝓝 (0:ℂ), a.density z = z^n * g z) :
      Tendsto (fun x : ℝ ↦ (x:ℂ)^n * raySum F x) atTop (𝓝 ((n.factorial:ℂ)*g 0)) := by
    have inc : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
    have h := raySum_leading cont hD growth (g := fun v : ℝ ↦ g v) (n := n)
      (by exact hc.tendsto.comp inc) (by
        filter_upwards [inc.eventually fac] with u h; simpa [F,Complex.real_smul] using h)
    simpa [Complex.real_smul] using h
  have bounded := lead 0 a.density (ha.1 0 origin).continuousAt (.of_forall (by simp))
  have scale : Tendsto (fun x : ℝ ↦ ((x:ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have van : Tendsto (fun x : ℝ ↦ a.value 1 x - a.atom) atTop (𝓝 0) := by
    apply (show Tendsto (fun x : ℝ ↦ ((x:ℂ)⁻¹)*raySum F x) atTop (𝓝 0) from
      by simpa using scale.mul bounded).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [show raySum F x = _ from (real_value a hx).symm, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hx.ne'),one_mul]
  have atom : a.atom = 0 := by
    have h := tendsto_nhds_unique (by simpa using (flat 0).sub_const a.atom :
      Tendsto (fun x : ℝ ↦ a.value 1 x - a.atom) atTop (𝓝 (-a.atom))) van
    simpa using h
  refine ⟨atom,ha.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn origin ?_⟩
  by_contra hn
  obtain ⟨n,g,hg,hg0,hfac⟩ := (ha.1 0 origin).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have lim := lead n g hg.continuousAt (by simpa using hfac)
  have zeroLim : Tendsto (fun x : ℝ ↦ (x:ℂ)^n * raySum F x) atTop (𝓝 0) := by
    apply (flat (n+1)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [pow_succ,show raySum F x = _ from (real_value a hx).symm,atom,sub_zero,mul_assoc]
  exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n) hg0) (tendsto_nhds_unique lim zeroLim)

end Minor

/-- The operations of a differential polynomial, with convergent coefficients
and the unknown series supplied as leaves. A jet denotes minus d/dp. -/
inductive BorelExpr (ι : Type*) where
  | leaf (i : ι)
  | add (e f : BorelExpr ι)
  | mul (e f : BorelExpr ι)
  | jet (e : BorelExpr ι)

namespace BorelExpr
open Minor
variable {ι : Type*}

def residual (a : ι → Minor) : BorelExpr ι → Minor
  | leaf i => a i
  | add e f => (e.residual a).plus (f.residual a)
  | mul e f => (e.residual a).times (f.residual a)
  | jet e => (e.residual a).jet

def eval (a : ι → Minor) (d : ℂ) : BorelExpr ι → ℂ → ℂ
  | leaf i => (a i).value d
  | add e f => fun p ↦ e.eval a d p + f.eval a d p
  | mul e f => fun p ↦ e.eval a d p * f.eval a d p
  | jet e => fun p ↦ -deriv (e.eval a d) p

theorem represents (e : BorelExpr ι) {U d} (hU : Domain U) (ray : ContainsRay U d)
    {a : ι → Minor} (ha : ∀ i, (a i).Good U d) :
    (e.residual a).Good U d ∧ e.eval a d =ᶠ[far d] (e.residual a).value d := by
  induction e with
  | leaf i => exact ⟨ha i,.rfl⟩
  | add e f he hf =>
    refine ⟨he.1.plus hf.1,?_⟩
    filter_upwards [he.2,hf.2,good_plus_value ray he.1 hf.1] with p hp hq h
    simp only [residual,eval,h,hp,hq]
  | mul e f he hf =>
    refine ⟨he.1.times hU hf.1,?_⟩
    filter_upwards [he.2,hf.2,good_times_value ray hU he.1 hf.1] with p hp hq h
    simp only [residual,eval,h,hp,hq]
  | jet e he =>
    refine ⟨he.1.jet,?_⟩
    obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp he.2)
    filter_upwards [eventually_bound d R,good_jet_derivative ray he.1] with p hp h
    have loc : e.eval a d =ᶠ[𝓝 p] (e.residual a).value d := by
      filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_id.mul_const d))).mem_nhds hp] with q hq
      exact hR _ (le_of_lt hq) q rfl
    simp only [eval,residual,loc.deriv_eq,h.deriv,neg_neg]

/-- An identity flat in the physical direction holds exactly on a target
half-plane. Apply this twice to get both lateral identities at the same p. -/
theorem transfer (e : BorelExpr ι) {U d} (hU : Domain U) (conn : IsPreconnected U)
    (phys : ContainsRay U 1) (target : ContainsRay U d) {a : ι → Minor}
    (hphys : ∀ i, (a i).Good U 1) (htar : ∀ i, (a i).Good U d)
    (flat : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ (x:ℂ)^n * e.eval a 1 x) atTop (𝓝 0)) :
    ∀ᶠ p in far d, e.eval a d p = 0 := by
  obtain ⟨good,rep⟩ := e.represents hU phys hphys
  have inc : Tendsto ((↑) : ℝ → ℂ) atTop (far 1) := by
    apply tendsto_comap_iff.mpr
    change Tendsto (fun x : ℝ ↦ ((x:ℂ)*1).re) atTop atTop
    simp only [mul_one,Complex.ofReal_re]; exact tendsto_id
  obtain ⟨atom,density⟩ := zero_of_flat conn phys good (fun n ↦
    (flat n).congr' (by filter_upwards [inc.eventually rep] with x hx; rw [hx]))
  filter_upwards [(e.represents hU target htar).2] with p hp
  rw [hp,value,atom,zero_add]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  simp [damped,pull,show (e.residual a).density (d*v) = 0 from density (target v hv.le)]

/-- Sufficient positivity puts both lateral evaluations on the same
extraction ray with one common lower bound on its radius. -/
theorem transfer_both_on_ray (e : BorelExpr ι) {U} (hU : Domain U) (conn : IsPreconnected U)
    {a : ι → Minor} (phys : ContainsRay U 1) (hphys : ∀ i, (a i).Good U 1)
    (flat : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ (x:ℂ)^n * e.eval a 1 x) atTop (𝓝 0))
    (lo hi q : ℂ) (rlo : ContainsRay U lo) (rhi : ContainsRay U hi)
    (glo : ∀ i, (a i).Good U lo) (ghi : ∀ i, (a i).Good U hi)
    (plo : 0 < (q*lo).re) (phi : 0 < (q*hi).re) :
    ∀ᶠ x : ℝ in atTop, e.eval a lo (q*x) = 0 ∧ e.eval a hi (q*x) = 0 := by
  have go (d : ℂ) (hd : 0 < (q*d).re) : Tendsto (fun x : ℝ ↦ q*x) atTop (far d) := by
    apply tendsto_comap_iff.mpr
    change Tendsto (fun x : ℝ ↦ (q*x*d).re) atTop atTop
    simpa only [mul_right_comm q _ d,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using! (show Tendsto (fun x : ℝ ↦ (q*d).re*x) atTop atTop from
        tendsto_id.const_mul_atTop hd)
  exact ((go lo plo).eventually (transfer e hU conn phys rlo hphys glo flat)).and
    ((go hi phi).eventually (transfer e hU conn phys rhi hphys ghi flat))

end BorelExpr
end
end CubicTheta
end Helminen_BorelTransfer

section Helminen_CubicActions
/-! Exactly the squarefree indices give indecomposable cubic Stokes actions.
A normalized field trace kills every smaller action after twisting by √d. -/
namespace CubicTheta
open Polynomial Algebra
noncomputable section

def cubicAction (n : ℕ) : ℝ := n * Real.sqrt n

private abbrev AlgReal := algebraicClosure ℚ ℝ

local instance : Algebra.IsIntegral ℚ AlgReal :=
  Algebra.isAlgebraic_iff_isIntegral.mp (algebraicClosure.isAlgebraic ℚ ℝ)

private def sqrtAlg (n : ℕ) : AlgReal :=
  ⟨Real.sqrt n, mem_algebraicClosure_iff'.mpr ⟨X^2 - C (n:ℚ),monic_X_pow_sub_C _ (by decide),
    by simp [Real.sq_sqrt (Nat.cast_nonneg n)]⟩⟩

private theorem trace_sqrt_zero (n : ℕ) (hn : ¬IsSquare n) :
    normalizedTrace ℚ AlgReal (sqrtAlg n) = 0 := by
  have irr : Irreducible (X^2 - C (n:ℚ)) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    exact hn (Rat.isSquare_natCast_iff.mp ⟨b,by rw [← sq,hb]⟩)
  have root : aeval (sqrtAlg n) (X^2 - C (n:ℚ)) = 0 := by
    apply Subtype.ext
    simp [sqrtAlg,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [normalizedTrace_minpoly,← minpoly.eq_of_irreducible_of_monic irr root
    (monic_X_pow_sub_C _ (by decide))]
  simp only [nextCoeff,natDegree_X_pow_sub_C]
  norm_num [coeff_sub,coeff_X_pow,coeff_C]

private theorem nonsquare_below {d m : ℕ} (hd : Squarefree d) (hm : 0 < m) (hlt : m < d) :
    ¬IsSquare (d*m) := by
  rintro ⟨b,hb⟩
  have hdiv : d ∣ b^2 := by rw [sq,← hb]; exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
  have heq : d*m = d*(d*(k*k)) := by rw [hb,hk]; ring
  have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) heq
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hm ⟨_,he⟩)

/-- Rational linear combinations of smaller positive actions cannot give the
squarefree target. Indices and coefficients may repeat and have either sign. -/
theorem squarefree_action_separation {ι : Type*} (s : Finset ι) (n : ι → ℕ) (c : ι → ℚ)
    {d : ℕ} (hd : Squarefree d) (hd0 : 0 < d) (hsmall : ∀ i ∈ s, 0 < n i ∧ n i < d) :
    ∑ i ∈ s, (c i:ℝ)*cubicAction (n i) ≠ cubicAction d := by
  intro eqn
  let b (i : ι) : ℚ := c i * (n i : ℚ)
  have eqR : ∑ i ∈ s, ((b i:ℚ):ℝ)*Real.sqrt (d*n i : ℕ) = (d:ℝ)^2 := by
    have h := congrArg (fun x : ℝ ↦ x*Real.sqrt d) eqn
    simp only [Finset.sum_mul,cubicAction] at h
    calc _ = ∑ i ∈ s, (c i:ℝ)*((n i:ℝ)*Real.sqrt (n i))*Real.sqrt d := by
           apply Finset.sum_congr rfl
           intro i _
           rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg d)]
           simp only [b,Rat.cast_mul,Rat.cast_natCast]; ring
         _ = _ := h.trans (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)])
  have eqA : ∑ i ∈ s, (b i) • sqrtAlg (d*n i) = algebraMap ℚ AlgReal ((d:ℚ)^2) := by
    apply Subtype.ext
    simpa [Algebra.smul_def,sqrtAlg] using! eqR
  have h := congrArg (normalizedTrace ℚ AlgReal) eqA
  simp only [map_sum,map_smul,normalizedTrace_algebraMap_apply_eq_self] at h
  rw [Finset.sum_eq_zero (fun i hi ↦ by
    rw [trace_sqrt_zero _ (nonsquare_below hd (hsmall i hi).1 (hsmall i hi).2),smul_zero])] at h
  exact (pow_ne_zero 2 (by exact_mod_cast hd0.ne' : (d:ℚ) ≠ 0)) h.symm

/-- Consequently a grouped action has unique coordinates along the
squarefree directions. This permits exact integer keys for nonlinear products. -/
theorem squarefree_actions_independent :
    LinearIndependent ℚ (fun d : {n : ℕ // Squarefree n} ↦ cubicAction d.val) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert d s smaller ih =>
    intro c eqn
    have hd : d ∉ s := fun h ↦ (lt_irrefl d) (smaller d h)
    rw [Finset.sum_insert hd] at eqn
    have cz : c d = 0 := by
      by_contra hn
      apply squarefree_action_separation s Subtype.val (fun i ↦ -(c d)⁻¹*c i)
        d.property (Nat.pos_of_ne_zero d.property.ne_zero)
        (fun i hi ↦ ⟨Nat.pos_of_ne_zero i.property.ne_zero,smaller i hi⟩)
      have hs : ∑ i ∈ s, c i • cubicAction i.val = -(c d • cubicAction d.val) :=
        eq_neg_of_add_eq_zero_right eqn
      calc _ = ((-(c d)⁻¹) • ∑ i ∈ s, c i • cubicAction i.val : ℝ) := by
             rw [Finset.smul_sum]
             apply Finset.sum_congr rfl
             intro i _
             simp [Algebra.smul_def,mul_assoc]
           _ = _ := by rw [hs,smul_neg,smul_smul]; simp [hn]
    rw [cz,zero_smul,zero_add] at eqn
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact cz
    · exact ih c eqn i hi

/-- Every positive index with a nontrivial square factor has an explicit
representation by copies of one strictly smaller action. -/
theorem nonsquarefree_action_repeats {d : ℕ} (hd : 0 < d) (hs : ¬Squarefree d) :
    ∃ m k : ℕ, 0 < m ∧ m < d ∧ 1 < k ∧ cubicAction d = (k:ℝ)^3*cubicAction m := by
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨k,⟨m,he⟩,hk⟩ := hs
  have hk0 : k ≠ 0 := by rintro rfl; simp_all
  have hk2 : 1 < k := by
    have h : k ≠ 1 := by simpa [Nat.isUnit_iff] using hk
    omega
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp_all
  refine ⟨m,k,hm,?_,hk2,?_⟩
  · rw [he]; nlinarith [Nat.mul_le_mul_right m (show 2 ≤ k*k by nlinarith)]
  · rw [he]; simp only [cubicAction,Nat.cast_mul]
    rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k)),Real.sqrt_mul_self (Nat.cast_nonneg k)]
    ring

end
end CubicTheta
end Helminen_CubicActions

section Helminen_MixedActions
/-! Algebraic tests of the highest-degree mixed coefficients of a jet relation. -/
namespace CubicTheta
open Matrix
noncomputable section

/-- Each slot can use its own Vandermonde basis of wave jets. If the slots
are assigned disjoint labels, only coefficients of distinct waves are tested. -/
theorem mixed_jet_grid {K : Type*} [Field K] {slots : Type*} [Finite slots] {n : ℕ}
    (nodes : slots → Fin n → K) (distinct : ∀ i, Function.Injective (nodes i))
    (L : MultilinearMap K (fun _ : slots ↦ Fin n → K) K)
    (zero : ∀ choice : slots → Fin n,
      L (fun i j ↦ nodes i (choice i) ^ j.val) = 0) : L = 0 := by
  classical
  have independent (i : slots) : LinearIndependent K (vandermonde (nodes i)).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (det_vandermonde_ne_zero_iff.mpr (distinct i))
  let basis (i : slots) := basisOfLinearIndependentOfCardEqFinrank' _ (independent i)
    (Module.finrank_fintype_fun_eq_card K).symm
  have row (i : slots) (k : Fin n) : basis i k = fun j : Fin n ↦ nodes i k ^ j.val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ (independent i)
      (Module.finrank_fintype_fun_eq_card K).symm) k
  apply Module.Basis.ext_multilinear basis
  intro choice
  change (L fun i ↦ basis i (choice i)) = 0
  simp_rw [row]
  exact zero choice

/-- The polynomial with roots at the unused nodes gives a diagonal test on
equicardinal subsets. At the intended subset its product of values is nonzero. -/
theorem mixed_subset_diagonal {K ι : Type*} [Field K] [DecidableEq ι] (z : ι → K)
    (hz : Function.Injective z) (pool s t : Finset ι) (ht : t ⊆ pool)
    (card : s.card = t.card) :
    (∏ i ∈ t, ∏ j ∈ pool \ s, (z i - z j)) ≠ 0 ↔ t = s := by
  classical
  simp only [Finset.prod_ne_zero_iff,sub_ne_zero,hz.ne_iff]
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le _ card.le
    intro i hi
    by_contra hn
    exact h i hi i (Finset.mem_sdiff.mpr ⟨ht hi,hn⟩) rfl
  · rintro rfl i hi j hj rfl
    exact (Finset.mem_sdiff.mp hj).2 hi

end
end CubicTheta
end Helminen_MixedActions

section Helminen_PakStokes_CubeNome
/-! Evaluation in the original nome. Formal polynomial identities in the
cube power series and its ordinary formal derivatives hold on the open
unit disk, with the same derivatives as the analytic function. -/
namespace CubicTheta.Nome
open Set Filter Complex Metric PowerSeries
open scoped Topology
noncomputable section

def H : PowerSeries ℂ := by classical exact PowerSeries.mk fun k ↦ if ∃ n : ℕ, n^3=k then 1 else 0
def jet (j : ℕ) := (PowerSeries.derivative (R := ℂ))^[j] H
def term (S : PowerSeries ℂ) (q : ℂ) (n : ℕ) := PowerSeries.coeff n S * q^n
def value (S : PowerSeries ℂ) (q : ℂ) := ∑' n, term S q n
def AbsAt (S : PowerSeries ℂ) (q : ℂ) := Summable (fun n ↦ ‖term S q n‖)

private theorem coeff_bound (j n : ℕ) : ‖PowerSeries.coeff n (jet j)‖ ≤ j.factorial*(n+1:ℝ)^j := by
  rw [jet,PowerSeries.coeff_iterate_derivative,H,PowerSeries.coeff_mk]
  split_ifs
  · simpa using (show (↑((n+1).ascFactorial j):ℝ) ≤ j.factorial*(n+1:ℝ)^j by
      exact_mod_cast Nat.ascFactorial_le_factorial_mul_pow (n+1) j)
  · simp; positivity

private theorem shifted_geom (j : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Summable (fun n : ℕ ↦ (n+1:ℝ)^j*r^n) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one j (show ‖r‖<1 by simpa [abs_of_pos hr] using h1))
  have h := (hs.comp_injective (show Function.Injective (fun n : ℕ ↦ n+1) by intro i k hh; exact Nat.add_right_cancel hh)).mul_right r⁻¹
  simpa [Function.comp_def,pow_succ,mul_assoc,hr.ne'] using h

private theorem bound_on (j : ℕ) {q : ℂ} {r : ℝ} (h : ‖q‖ ≤ r) (n : ℕ) :
    ‖term (jet j) q n‖ ≤ j.factorial*((n+1:ℝ)^j*r^n) := by
  rw [term,norm_mul,norm_pow,← mul_assoc]
  exact mul_le_mul (coeff_bound j n) (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by positivity)

theorem jet_abs (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : AbsAt (jet j) q := by
  obtain ⟨r,hr,h1⟩ := exists_between hq
  exact ((shifted_geom j ((norm_nonneg _).trans_lt hr) h1).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (bound_on j hr.le)

theorem jet_deriv (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (value (jet j)) (value (jet (j+1)) q) q := by
  obtain ⟨r,hr,h1⟩ := exists_between hq
  have rp := (norm_nonneg _).trans_lt hr
  let f (n : ℕ) (z : ℂ) := term (jet j) z (n+1)
  let g (n : ℕ) (z : ℂ) := term (jet (j+1)) z n
  have hd (n : ℕ) (z : ℂ) : HasDerivAt (f n) (g n z) z := by
    have he : PowerSeries.coeff n (jet (j+1)) = PowerSeries.coeff (n+1) (jet j) * (n+1) := by
      rw [jet,Function.iterate_succ_apply',PowerSeries.coeff_derivative]; rfl
    simpa [f,g,term,he,mul_assoc] using ((hasDerivAt_pow (n+1) z).const_mul (PowerSeries.coeff (n+1) (jet j)))
  have hs := hasDerivAt_tsum_of_isPreconnected ((shifted_geom (j+1) rp h1).mul_left (↑(j+1).factorial))
    (t := ball (0:ℂ) r) isOpen_ball ((convex_ball (0:ℂ) _).isPreconnected)
    (fun n z _ ↦ hd n z) (fun n z hz ↦ bound_on _ (by simpa using (mem_ball.mp hz).le) n)
    (y₀ := q) (by simpa using hr)
    ((jet_abs j hq).of_norm.comp_injective (show Function.Injective (fun n : ℕ ↦ n+1) by intro i k hh; exact Nat.add_right_cancel hh)) (by simpa using hr)
  have near : value (jet j) =ᶠ[𝓝 q] fun z ↦ PowerSeries.coeff 0 (jet j) + ∑' n, f n z := by
    filter_upwards [isOpen_ball.mem_nhds (show q ∈ ball (0:ℂ) 1 by simpa using hq)] with z hz
    have h := (jet_abs j (by simpa using hz : ‖z‖<1)).of_norm.sum_add_tsum_nat_add 1
    simpa [value,f,term] using h.symm
  exact (hs.const_add _).congr_of_eventuallyEq near

theorem jet_analytic (j : ℕ) : AnalyticOnNhd ℂ (value (jet j)) (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro q hq; exact (jet_deriv j (by simpa using hq)).differentiableAt.differentiableWithinAt

theorem physical_series (q : ℂ) : value H q = ∑' n : ℕ, q^(n^3) := by
  classical
  let f (n : ℕ) := n^3
  have inj : Function.Injective f := Nat.pow_left_injective (by decide : 3≠0)
  have eqn := inj.tsum_eq (f := term H q) (fun k hk ↦ by
    by_contra no
    change ¬ ∃ n : ℕ, n^3=k at no
    exact hk (by simp [term,H,no]))
  simpa [value,term,H,f] using eqn.symm

private theorem conv_term (S T : PowerSeries ℂ) (q : ℂ) (n : ℕ) :
    term (S*T) q n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, term S q kl.1 * term T q kl.2 := by
  rw [term,PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro kl h
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp h,pow_add]; unfold term; ring

private theorem eval_add {S T : PowerSeries ℂ} {q : ℂ} (h : AbsAt S q) (k : AbsAt T q) :
    AbsAt (S+T) q ∧ value (S+T) q = value S q+value T q := by
  have he : term (S+T) q = fun n ↦ term S q n+term T q n := by funext n; simp [term,add_mul]
  exact ⟨by unfold AbsAt; rw [he]; exact (h.add k).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le ..),
    by simp only [value,he,h.of_norm.tsum_add k.of_norm]⟩

private theorem eval_mul {S T : PowerSeries ℂ} {q : ℂ} (h : AbsAt S q) (k : AbsAt T q) :
    AbsAt (S*T) q ∧ value (S*T) q = value S q*value T q := by
  constructor
  · simpa only [AbsAt,conv_term] using summable_norm_sum_mul_antidiagonal_of_summable_norm h k
  · simpa only [value,conv_term] using (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h k).symm

private theorem eval_const (c q : ℂ) : AbsAt (PowerSeries.C c) q ∧ value (PowerSeries.C c) q = c := by
  classical
  have he : term (PowerSeries.C c) q = Pi.single 0 c := by
    funext n; by_cases hn : n=0 <;> simp [term,PowerSeries.coeff_C,hn]
  simp [AbsAt,value,he,Pi.single_apply,apply_ite (fun z : ℂ ↦ ‖z‖)]
  exact summable_of_ne_finset_zero (s := {0}) (by simp_all)

theorem polynomial_value {ι : Type*} (P : MvPolynomial ι ℂ) {S : ι → PowerSeries ℂ}
    {q : ℂ} (hs : ∀ i, AbsAt (S i) q) :
    AbsAt (MvPolynomial.aeval S P) q ∧ value (MvPolynomial.aeval S P) q =
      MvPolynomial.eval (fun i ↦ value (S i) q) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [PowerSeries.algebraMap_apply] using eval_const c q
  | add p t hp ht =>
    simpa [hp.2,ht.2] using eval_add hp.1 ht.1
  | mul_X p i hp => simpa [hp.2] using eval_mul hp.1 (hs i)

theorem nome_abs (q : ℂ) : AbsAt PowerSeries.X q ∧ value PowerSeries.X q = q := by
  classical
  have he : term PowerSeries.X q = Pi.single 1 q := by
    funext n; by_cases hn : n=1 <;> simp [term,PowerSeries.coeff_X,hn]
  simp [AbsAt,value,he,Pi.single_apply,apply_ite (fun z : ℂ ↦ ‖z‖)]
  exact summable_of_ne_finset_zero (s := {1}) (by simp_all)

/-- The original formal series with ordinary derivatives and the independent
variable itself. Clearing denominators permits polynomial coefficients in q. -/
def coordinates : ℕ → PowerSeries ℂ
  | 0 => PowerSeries.X
  | j+1 => jet j

def analyticCoordinates (q : ℂ) : ℕ → ℂ
  | 0 => q
  | j+1 => value (jet j) q

theorem formal_identity_on_disk (P : MvPolynomial ℕ ℂ)
    (zero : MvPolynomial.aeval coordinates P = 0) {q : ℂ} (hq : ‖q‖ < 1) :
    MvPolynomial.eval (analyticCoordinates q) P = 0 := by
  have ha (j) : AbsAt (coordinates j) q := by cases j with
    | zero => exact (nome_abs q).1
    | succ j => exact jet_abs j hq
  have he : (fun i ↦ value (coordinates i) q) = analyticCoordinates q := by
    funext i; cases i with
    | zero => exact (nome_abs q).2
    | succ j => rfl
  have hh := (polynomial_value P ha).2; rw [zero,he] at hh; simpa [value,term] using hh.symm

end
end CubicTheta.Nome
end Helminen_PakStokes_CubeNome

section Helminen_PakStokes_PolynomialFlow
/-! A scalar polynomial readout of a finite polynomial differential system
satisfies a nonzero autonomous equation. Only a neighborhood of one ordinary
point is needed; all elimination takes place in a polynomial ring. -/
namespace CubicTheta.Flow
open Filter MvPolynomial
open scoped Topology
noncomputable section

theorem polynomial_chain {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ)
    (u v : ι → ℝ → ℂ) (x : ℝ) (hu : ∀ i, HasDerivAt (u i) (v i x) x) :
    HasDerivAt (fun p ↦ eval (fun i ↦ u i p) P)
      (∑ i, eval (fun j ↦ u j x) (pderiv i P)*v i x) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using (hasDerivAt_const x a)
  | add P Q hP hQ => simpa only [map_add,add_mul,Finset.sum_add_distrib] using! hP.add hQ
  | mul_X P k hP =>
    have h := hP.mul (hu k)
    simp only [map_mul,eval_X,pderiv_mul,map_add,pderiv_X,Pi.single_apply,add_mul,Finset.sum_add_distrib]
    simpa [Finset.mul_sum,mul_comm,mul_left_comm,Pi.mul_def] using! h

/-- Membership in the algebra of local polynomial functions of a finite state. -/
def Generated {ι : Type} (u : ι → ℝ → ℂ) (x : ℝ) (f : ℝ → ℂ) :=
  ∃ A : MvPolynomial ι ℂ, f =ᶠ[𝓝 x] fun p ↦ eval (fun i ↦ u i p) A

namespace Generated
variable {ι : Type} {u : ι → ℝ → ℂ} {x : ℝ} {f g : ℝ → ℂ}
theorem coord (i : ι) : Generated u x (u i) := ⟨X i,by simp⟩
theorem const (c : ℂ) : Generated u x (fun _ ↦ c) := ⟨C c,by simp⟩
theorem congr (h : Generated u x f) (e : f =ᶠ[𝓝 x] g) : Generated u x g := by
  obtain ⟨P,h⟩ := h; exact ⟨P,e.symm.trans h⟩
theorem add (h : Generated u x f) (k : Generated u x g) : Generated u x (f+g) := by
  obtain ⟨A,h⟩ := h; obtain ⟨B,k⟩ := k; exact ⟨A+B,by simpa using! h.add k⟩
theorem sub (h : Generated u x f) (k : Generated u x g) : Generated u x (f-g) := by
  obtain ⟨A,h⟩ := h; obtain ⟨B,k⟩ := k; exact ⟨A-B,by simpa using! h.sub k⟩
theorem mul (h : Generated u x f) (k : Generated u x g) : Generated u x (f*g) := by
  obtain ⟨A,h⟩ := h; obtain ⟨B,k⟩ := k; exact ⟨A*B,by simpa using! h.mul k⟩
theorem pow (h : Generated u x f) (n : ℕ) : Generated u x (f^n) := by
  obtain ⟨A,h⟩ := h; exact ⟨A^n,by filter_upwards [h] with p hp; simp [hp]⟩
theorem finsetSum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℂ) (h : ∀ i ∈ s, Generated u x (f i)) :
    Generated u x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (const (u := u) (x := x) 0)
  | insert i s hi ih => simpa [hi] using (h i (by simp)).add (ih (fun j hj ↦ h j (by simp [hj])))

theorem evalPoly {κ : Type} (v : κ → ℝ → ℂ) (hv : ∀ i, Generated u x (v i))
    (P : MvPolynomial κ ℂ) : Generated u x (fun p ↦ eval (fun i ↦ v i p) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const (u := u) (x := x) a
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using! hp.mul (hv i)

theorem deriv [Fintype ι] (h : Generated u x f)
    (smooth : ∀ᶠ p in 𝓝 x, ∀ i, DifferentiableAt ℝ (u i) p)
    (closed : ∀ i, Generated u x (_root_.deriv (u i))) :
    Generated u x (_root_.deriv f) := by
  classical
  obtain ⟨A,ha⟩ := h
  have g (i : ι) : Generated u x (fun p ↦ eval (fun j ↦ u j p) (pderiv i A)) := ⟨_,.rfl⟩
  apply (finsetSum Finset.univ _ (fun i _ ↦ (g i).mul (closed i))).congr
  filter_upwards [ha.eventuallyEq_nhds,smooth] with p hp hd
  simpa only [Finset.sum_apply,Pi.mul_apply] using
    ((polynomial_chain A u (fun i ↦ _root_.deriv (u i)) p (fun i ↦ (hd i).hasDerivAt)).deriv.symm.trans hp.deriv_eq.symm)
end Generated

theorem autonomous_readout {ι : Type} [Fintype ι] (u : ι → ℝ → ℂ) (x : ℝ) (f : ℝ → ℂ)
    (readout : Generated u x f)
    (smooth : ∀ᶠ p in 𝓝 x, ∀ i, DifferentiableAt ℝ (u i) p)
    (closed : ∀ i, Generated u x (deriv (u i))) :
    ∃ P : MvPolynomial (Fin (Fintype.card ι+1)) ℂ, P ≠ 0 ∧
      ∀ᶠ p in 𝓝 x, eval (fun i : Fin (Fintype.card ι+1) ↦ iteratedDeriv i.val f p) P = 0 := by
  classical
  have all (j : ℕ) : Generated u x (iteratedDeriv j f) := by
    induction j with
    | zero => simpa using readout
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv smooth closed
  choose jet hj using fun j : Fin (Fintype.card ι+1) ↦ all j.val
  have dep : ¬ AlgebraicIndependent ℂ jet := by
    intro hi
    have := hi.cardinalMk_le_trdeg
    simp [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype] at this
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,hz,hp⟩ := dep
  refine ⟨P,hp,?_⟩
  filter_upwards [Filter.eventually_all.mpr hj] with p he
  have hh := congrArg (eval (fun i ↦ u i p)) hz
  change (aeval (fun i ↦ u i p)) (bind₁ jet P) = 0 at hh
  rw [aeval_bind₁] at hh
  simpa only [he] using! hh
end
end CubicTheta.Flow
end Helminen_PakStokes_PolynomialFlow

section Helminen_PakStokes_NomeChart
/-! The physical coordinate chart and analytic continuation of a local
autonomous equation along the connected positive ray. -/
namespace CubicTheta.Nome
open Filter Set Complex MvPolynomial
open scoped Topology
noncomputable section

def qRay (p : ℝ) : ℂ := (Real.exp (-(1/p^2)):ℝ)
def recip (p : ℝ) : ℂ := (p:ℂ)⁻¹
def pole (p : ℝ) : ℂ := ((p^(2/3:ℝ):ℝ):ℂ)
def speed (p : ℝ) := 2*(recip p)^3*qRay p
def source (i : ℕ) (p : ℝ) := analyticCoordinates (qRay p) i

theorem qRay_disk {p : ℝ} (hp : 0<p) : ‖qRay p‖ < 1 := by
  rw [qRay,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; exact neg_lt_zero.mpr (by positivity)

theorem qRay_deriv {p : ℝ} (hp : 0<p) : HasDerivAt qRay (speed p) p := by
  have h := (((hasDerivAt_const p (1:ℝ)).div (hasDerivAt_pow 2 p) (by positivity)).neg.exp).ofReal_comp
  convert h using 1
  · rfl
  · simp [speed,recip,qRay,Pi.div_apply]; field_simp [hp.ne']

theorem qRay_analytic {p : ℝ} (hp : 0<p) : AnalyticAt ℝ qRay p := by
  apply (Complex.ofRealCLM.analyticAt _).comp
  exact ((analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero _ hp.ne')).neg).rexp

theorem recip_deriv {p : ℝ} (hp : 0<p) : HasDerivAt recip (-recip p^2) p := by
  simpa [recip,div_eq_mul_inv] using! Complex.ofRealCLM.hasDerivAt.inv (show (p:ℂ)≠0 by exact_mod_cast hp.ne')

theorem pole_deriv {p : ℝ} (hp : 0<p) : HasDerivAt pole ((2/3:ℂ)*recip p*pole p) p := by
  have h := (Real.hasDerivAt_rpow_const (x := p) (p := 2/3) (Or.inl hp.ne')).ofReal_comp
  convert h using 1
  · rfl
  · rw [Real.rpow_sub hp,Real.rpow_one]; unfold pole recip; push_cast; ring

theorem pole_analytic {p : ℝ} (hp : 0<p) : AnalyticAt ℝ pole p := by
  have he : pole =ᶠ[𝓝 p] fun x : ℝ ↦ (Real.exp (Real.log x*(2/3:ℝ)):ℂ) :=
    (lt_mem_nhds hp).mono fun x hx ↦ by simp [pole,Real.rpow_def_of_pos hx]
  apply AnalyticAt.congr _ he.symm
  exact (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_log hp).mul analyticAt_const).rexp

theorem source_deriv {p : ℝ} (hp : 0<p) (j : ℕ) :
    HasDerivAt (source (j+1)) (speed p*source (j+2) p) p := by
  simpa [source,analyticCoordinates,Function.comp_def,mul_comm] using!
    ((jet_deriv j (qRay_disk hp)).scomp p (qRay_deriv hp))

theorem source_analytic {p : ℝ} (hp : 0<p) (j : ℕ) : AnalyticAt ℝ (source j) p := by
  cases j with
  | zero => exact qRay_analytic hp
  | succ j =>
    exact (((jet_analytic j) _ (by simpa using qRay_disk hp)).restrictScalars (𝕜 := ℝ)).comp (qRay_analytic hp)

theorem regular_at {p : ℝ} (hp : 0<p) :
    Physical.regularCube p = source 1 p - (1/2 + (Real.Gamma (4/3):ℂ)*pole p) := by
  change _ = value H (qRay p) - _
  rw [physical_series]
  unfold Physical.regularCube
  congr 1
  · apply tsum_congr; intro n
    simp only [qRay,← Complex.ofReal_pow,← Real.exp_nat_mul,Nat.cast_pow]
    congr 2; ring
  · have h : (1/p^2)^(-(1:ℝ)/3) = p^(2/3:ℝ) := by
      rw [one_div,Real.inv_rpow (sq_nonneg _),← Real.rpow_natCast_mul hp.le]
      rw [← Real.rpow_neg hp.le]; congr 1; norm_num
    rw [h]; simp [pole,mul_comm]

theorem regular_analytic {p : ℝ} (hp : 0<p) : AnalyticAt ℝ Physical.regularCube p := by
  apply ((source_analytic hp 1).sub (analyticAt_const.add (analyticAt_const.mul (pole_analytic hp)))).congr
  exact (lt_mem_nhds hp).mono fun _ h ↦ (regular_at h).symm

theorem local_to_tail {J : ℕ} (P : MvPolynomial (Fin J) ℂ) {x : ℝ} (hx : 0<x)
    (h : ∀ᶠ p in 𝓝 x, eval (fun i : Fin J ↦ iteratedDeriv i.val Physical.regularCube p) P=0) :
    ∀ᶠ p : ℝ in atTop, eval (fun i : Fin J ↦ iteratedDeriv i.val Physical.regularCube p) P=0 := by
  have an (p : ℝ) (hp : 0<p) (k : ℕ) : AnalyticAt ℝ (iteratedDeriv k Physical.regularCube) p := by
    induction k with
    | zero => simpa using regular_analytic hp
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have all : AnalyticOnNhd ℝ (fun p ↦ eval (fun i : Fin J ↦ iteratedDeriv i.val Physical.regularCube p) P) (Ioi 0) := by
    clear h; intro p hp; induction P using MvPolynomial.induction_on with
    | C => simpa using analyticAt_const
    | add a b ha hb => simpa only [map_add] using! ha.add hb
    | mul_X a i ha => simpa only [map_mul,eval_X] using! ha.mul (an p hp i.val)
  exact (eventually_gt_atTop (0:ℝ)).mono fun p hp ↦
    all.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi _).isPreconnected hx h hp
end
end CubicTheta.Nome
end Helminen_PakStokes_NomeChart

section Helminen_PakStokes_MarkedJacobian
/-! A marked family of jets is algebraically independent whenever its
linear coefficient matrix has a unit determinant. The coefficient ring
may have zero divisors, as happens for germs of arbitrary functions. -/
namespace CubicTheta
open MvPolynomial Matrix
noncomputable section

private theorem lower_degree {ι : Type*} (i : ι) (P : MvPolynomial ι ℂ)
    (h : 0 < P.totalDegree) : (pderiv i P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree_eq]
  apply lt_of_le_of_lt (Finset.sup_le fun m hm ↦ ?_) (Nat.pred_lt h.ne')
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have hs := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hn))
  change ((m + Finsupp.single i 1).sum fun _ ↦ id) ≤ _ at hs
  rw [← Finsupp.card_toMultiset,Finsupp.toMultiset_add,Finsupp.toMultiset_single] at hs
  simp at hs
  rw [Finsupp.card_toMultiset,Nat.pred_eq_sub_one]
  omega

private theorem all_partials_zero {ι : Type*} (P : MvPolynomial ι ℂ)
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  apply MvPolynomial.coe_injective (σ := ι) (R := ℂ)
  apply MvPowerSeries.pderiv.ext
  · intro i; simp [MvPowerSeries.pderiv_coe,h]
  · simp; rfl

theorem independent_of_marked_jacobian {R σ ι : Type*} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (marks : ι → σ) (f : ι → MvPowerSeries σ R)
    (unit : IsUnit (Matrix.of (fun i j ↦ MvPowerSeries.coeff (Finsupp.single (marks i) 1) (f j))).det) :
    AlgebraicIndependent ℂ f := by
  classical
  let A : Matrix ι ι (MvPowerSeries σ R) := Matrix.of fun i j ↦ MvPowerSeries.pderiv R (marks i) (f j)
  have hu : IsUnit A.det := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have he : A.map MvPowerSeries.constantCoeff =
        Matrix.of (fun i j ↦ MvPowerSeries.coeff (Finsupp.single (marks i) 1) (f j)) := by
      ext i j
      simp only [A, Matrix.map_apply, Matrix.of_apply,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
        zero_add, Finsupp.zero_apply, Nat.cast_zero, mul_one]
    change IsUnit (A.map MvPowerSeries.constantCoeff).det
    rwa [he]
  let ev := MvPolynomial.aeval (R := ℂ) f
  have chain (P : MvPolynomial ι ℂ) (i : ι) :
      MvPowerSeries.pderiv R (marks i) (ev P) = ∑ j, A i j * ev (pderiv j P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [ev,MvPowerSeries.algebraMap_apply]
    | add p q hp hq => simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
    | mul_X p k hp =>
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,hp,ev,aeval_X, map_add,
        pderiv_X,Pi.single_apply]
      simp only [mul_add,Finset.sum_add_distrib,← mul_assoc]
      simp [A,mul_comm,mul_left_comm,Finset.mul_sum]
  have stable {P : MvPolynomial ι ℂ} (hp : ev P=0) (j : ι) : ev (pderiv j P) = 0 := by
    have hz : A *ᵥ (fun k ↦ ev (pderiv k P)) = 0 := by
      funext i; simpa [hp,Matrix.mulVec,dotProduct] using (chain P i).symm
    exact congrFun (A.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero hu.mem_nonZeroDivisors hz) j
  apply algebraicIndependent_iff.mpr
  intro P
  induction P using (measure fun P : MvPolynomial ι ℂ ↦ P.totalDegree).wf.induction with
  | h P ih =>
    intro hp
    have fromConst (hc : P = C (P.coeff 0)) : P = 0 := by
      have hh : algebraMap ℂ (MvPowerSeries σ R) (P.coeff 0) = 0 := by
        rw [← MvPolynomial.aeval_C f,← hc]; exact hp
      exact hc.trans (by rw [(algebraMap ℂ (MvPowerSeries σ R)).injective (hh.trans (map_zero _).symm),C_0])
    rcases Nat.eq_zero_or_pos P.totalDegree with he|he
    · exact fromConst (totalDegree_eq_zero_iff_eq_C.mp he)
    exact fromConst (all_partials_zero P fun i ↦ ih _ (lower_degree i P he) (stable hp i))
end
end CubicTheta
end Helminen_PakStokes_MarkedJacobian

section Helminen_PakStokes_OrdinaryPoint
/-! Select an ordinary point of an implicit equation on the actual curve.
No separant is evaluated on an asymptotic background. -/
namespace CubicTheta.Flow
open MvPolynomial
noncomputable section

private theorem partial_ne {P : MvPolynomial ℕ ℂ} {i : ℕ} (hi : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp hi
  have h := Finsupp.mem_support_iff.mp hi
  intro hz
  have he := congrArg (fun f : MvPolynomial ℕ ℂ ↦ f.coeff (m-Finsupp.single i 1)) hz
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel h] at he
  change _ = (0:ℂ) at he
  refine (mul_ne_zero (mem_support_iff.mp hm) ?_) he
  exact_mod_cast (Nat.succ_ne_zero (((m-Finsupp.single i 1 : ℕ →₀ ℕ)) i))

/-- For arbitrary observations y_i on a nonempty set, a nontrivial
polynomial relation has one with a top variable of nonzero sensitivity at
some observation. The index zero is allowed and handled by the caller. -/
theorem ordinary_relation {α : Type} (U : Set α) (ne : U.Nonempty) (y : ℕ → α → ℂ)
    (ex : ∃ P : MvPolynomial ℕ ℂ, P ≠ 0 ∧ ∀ x ∈ U, eval (fun i ↦ y i x) P=0) :
    ∃ (n : ℕ) (Q : MvPolynomial (Fin (n+1)) ℂ) (x : α), x ∈ U ∧
      eval (fun i : Fin (n+1) ↦ y i.val x) (pderiv (Fin.last n) Q) ≠ 0 ∧
      ∀ z ∈ U, eval (fun i : Fin (n+1) ↦ y i.val z) Q = 0 := by
  classical
  let rel (P : MvPolynomial ℕ ℂ) := P ≠ 0 ∧ ∀ x ∈ U, eval (fun i ↦ y i x) P = 0
  have hex : ∃ d : ℕ, ∃ P : MvPolynomial ℕ ℂ, P.totalDegree=d ∧ rel P := by
    obtain ⟨P,hp⟩ := ex; exact ⟨_,P,rfl,hp⟩
  obtain ⟨P,hd,hp⟩ := Nat.find_spec hex
  have vars : P.vars.Nonempty := by
    by_contra! hv
    have hc := vars_eq_empty_iff_eq_C.mp hv
    obtain ⟨x,hx⟩ := ne
    have hh := hp.2 x hx; rw [hc,eval_C] at hh
    exact hp.1 (hc.trans (by rw [hh,C_0]))
  let n := P.vars.max' vars
  have hn : n ∈ P.vars := Finset.max'_mem _ _
  obtain ⟨Q,hQ⟩ := exists_rename_eq_of_vars_subset_range P (Fin.val : Fin (n+1) → ℕ) Fin.val_injective
    (fun i hi ↦ ⟨⟨i,Nat.lt_succ_of_le (Finset.le_max' _ i hi)⟩,rfl⟩)
  have hpd : 0 < P.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [hc,vars_C] at hn
    exact Finset.notMem_empty _ hn
  have low := CubicTheta.lower_degree n P hpd
  have notRel : ¬ rel (pderiv n P) := fun h ↦
    Nat.find_min hex (hd ▸ low) ⟨_,rfl,h⟩
  obtain ⟨x,hx,hS⟩ : ∃ x ∈ U, eval (fun i ↦ y i x) (pderiv n P) ≠ 0 := by
    by_contra! hz; exact notRel ⟨partial_ne hn,hz⟩
  refine ⟨n,Q,x,hx,?_,?_⟩
  · rw [← hQ] at hS
    have d := pderiv_rename (f := (Fin.val : Fin (n+1) → ℕ)) Fin.val_injective (Fin.last n) Q
    have hh := congrArg (eval (fun i ↦ y i x)) d
    rw [eval_rename] at hh
    exact fun he ↦ hS (hh.trans he)
  · intro z hz; have h := hp.2 z hz; rw [← hQ,eval_rename] at h; exact h
end
end CubicTheta.Flow
end Helminen_PakStokes_OrdinaryPoint

section Helminen_PakStokes_PakTransfer
/-! Transfer an equation in the literal formal cube power series, with
polynomial coefficients in the nome, to the autonomous physical theorem. -/
namespace CubicTheta.Nome
open Filter Set _root_.CubicTheta.Flow MvPolynomial
open scoped Topology
noncomputable section

private theorem transfer_at_ordinary {n : ℕ} (Q : MvPolynomial (Fin (n+1)) ℂ)
    (x : ℝ) (hx : 0<x)
    (ordinary : eval (fun i : Fin (n+1) ↦ source i.val x) (pderiv (Fin.last n) Q) ≠ 0)
    (ident : ∀ p > 0, eval (fun i : Fin (n+1) ↦ source i.val p) Q=0) :
    ∃ (J : ℕ) (P : MvPolynomial (Fin J) ℂ), P ≠ 0 ∧
      ∀ᶠ p : ℝ in atTop, eval (fun j : Fin J ↦ iteratedDeriv j.val Physical.regularCube p) P=0 := by
  classical
  let v (i : Fin (n+1)) := source i.val
  let g (i : Fin (n+1)) (p : ℝ) := eval (fun j ↦ v j p) (pderiv i Q)
  let top := Fin.last n
  let S := g top
  have hd {p : ℝ} (hp : 0<p) (i : Fin (n+1)) : DifferentiableAt ℝ (v i) p :=
    (source_analytic hp i.val).differentiableAt
  have chain (A : MvPolynomial (Fin (n+1)) ℂ) {p : ℝ} (hp : 0<p) :=
    polynomial_chain A v (fun i ↦ deriv (v i)) p (fun i ↦ (hd hp i).hasDerivAt)
  have vanish {p : ℝ} (hp : 0<p) : ∑ i, g i p * deriv (v i) p = 0 := by
    have near : (fun z ↦ eval (fun i ↦ v i z) Q) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
      (lt_mem_nhds hp).mono fun z hz ↦ ident z hz
    exact (chain Q hp).deriv.symm.trans (near.deriv_eq.trans (deriv_const ..))
  have hn : n ≠ 0 := by
    rintro rfl; have he := vanish hx
    change ∑ i : Fin 1, g i x * deriv (v i) x = 0 at he
    rw [Fin.sum_univ_one] at he
    have ds : deriv (v 0) x = speed x := (qRay_deriv hx).deriv
    rw [ds] at he
    have hs : speed x ≠ 0 := by unfold speed recip qRay; norm_cast; positivity
    exact (mul_ne_zero ordinary hs) he
  -- Localize the state at the separant on the solution curve.
  let invS (p : ℝ) := (S p)⁻¹
  let u : Fin (n+1) ⊕ Fin 3 → ℝ → ℂ := Sum.elim v ![recip,pole,invS]
  let G := Generated u x
  have gv (i : Fin (n+1)) : G (v i) := Generated.coord (u := u) (.inl i)
  have gr : G recip := Generated.coord (u := u) (.inr 0)
  have gp : G pole := Generated.coord (u := u) (.inr 1)
  have gw : G invS := Generated.coord (u := u) (.inr 2)
  have gc (c : ℂ) : G (fun _ ↦ c) := Generated.const _
  have gs : G speed := ((gc 2).mul (gr.pow 3)).mul (gv 0)
  have gg (i : Fin (n+1)) : G (g i) := Generated.evalPoly v gv _
  have pos : ∀ᶠ p in 𝓝 x, 0<p := lt_mem_nhds hx
  have Snz : ∀ᶠ p in 𝓝 x, S p ≠ 0 := (chain (pderiv top Q) hx).continuousAt.eventually_ne ordinary
  have low (i : Fin (n+1)) (hi : i ≠ top) : G (deriv (v i)) := by
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => exact gs.congr (pos.mono fun p hp ↦ (qRay_deriv hp).deriv.symm)
    | succ k =>
      have lt : k+2 < n+1 := by
        have h : k+1≠n := fun eqn ↦ hi (Fin.ext eqn); omega
      apply (gs.mul (gv ⟨k+2,lt⟩)).congr
      exact pos.mono fun p hp ↦ (source_deriv hp k).deriv.symm
  -- Solve the differentiated scalar equation for its highest coordinate.
  let lowSum := ∑ i ∈ Finset.univ.erase top, g i * deriv (v i)
  have gl : G lowSum := Generated.finsetSum _ _ (fun i hi ↦ (gg i).mul (low i (Finset.mem_erase.mp hi).1))
  have dv (i : Fin (n+1)) : G (deriv (v i)) := by
    by_cases hi : i=top
    · subst i
      apply (((gc (-1)).mul gl).mul gw).congr
      filter_upwards [pos,Snz] with p hp nz
      have he := vanish hp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top)] at he
      change (-1)*lowSum p*(S p)⁻¹ = deriv (v top) p
      have hh : S p*deriv (v top) p+lowSum p=0 := by simpa [S,lowSum,Finset.sum_apply] using he
      field_simp [nz]; linear_combination -hh
    · exact low i hi
  have dS : G (deriv S) := by
    let D (i : Fin (n+1)) (p : ℝ) := eval (fun k ↦ v k p) (pderiv i (pderiv top Q))
    have gen (i) : G (D i) := Generated.evalPoly v gv _
    apply (Generated.finsetSum Finset.univ _ (fun i _ ↦ (gen i).mul (dv i))).congr
    filter_upwards [pos] with p hp
    simpa [D,Finset.sum_apply] using (chain (pderiv top Q) hp).deriv.symm
  have smooth : ∀ᶠ p in 𝓝 x, ∀ i, DifferentiableAt ℝ (u i) p := by
    filter_upwards [pos,Snz] with p hp nz i
    rcases i with i|i
    · exact hd hp i
    · fin_cases i
      · exact (recip_deriv hp).differentiableAt
      · exact (pole_deriv hp).differentiableAt
      · exact (chain (pderiv top Q) hp).differentiableAt.inv nz
  have closed (i) : G (deriv (u i)) := by
    rcases i with i|i
    · exact dv i
    · fin_cases i
      · change G (deriv recip)
        exact ((gc (-1)).mul (gr.pow 2)).congr (pos.mono fun p hp ↦ by simpa using (recip_deriv hp).deriv.symm)
      · exact (((gc (2/3)).mul gr).mul gp).congr (pos.mono fun p hp ↦ (pole_deriv hp).deriv.symm)
      · apply (((gc (-1)).mul dS).mul (gw.pow 2)).congr
        filter_upwards [pos,Snz] with p hp nz
        have hi := ((chain (pderiv top Q) hp).differentiableAt.hasDerivAt.inv nz).deriv
        change (-1)*deriv S p*((S p)⁻¹)^2 = deriv invS p
        change deriv invS p = -deriv S p / (S p)^2 at hi
        rw [hi]; simp [inv_pow,div_eq_mul_inv]
  -- The elementary terms removed in the physical theorem are state polynomials.
  have readout : G Physical.regularCube := by
    apply ((gv ⟨1,by omega⟩).sub ((gc (1/2)).add ((gc (Real.Gamma (4/3))).mul gp))).congr
    exact pos.mono fun p hp ↦ (regular_at hp).symm
  obtain ⟨P,hp,hz⟩ := autonomous_readout u x _ readout smooth closed
  exact ⟨_,P,hp,local_to_tail P hx hz⟩

theorem pak_formal_transfer (Q : MvPolynomial ℕ ℂ) (hQ : Q ≠ 0)
    (zero : MvPolynomial.aeval coordinates Q=0) :
    ∃ (J : ℕ) (P : MvPolynomial (Fin J) ℂ), P ≠ 0 ∧
      ∀ᶠ p : ℝ in atTop, eval (fun j : Fin J ↦ iteratedDeriv j.val Physical.regularCube p) P=0 := by
  have relation (p : ℝ) (hp : 0<p) : eval (fun i ↦ source i p) Q=0 :=
    formal_identity_on_disk Q zero (qRay_disk hp)
  obtain ⟨n,A,x,hx,ordinary,ident⟩ := ordinary_relation (Ioi (0:ℝ)) ⟨1,mem_Ioi.mpr zero_lt_one⟩ source ⟨Q,hQ,relation⟩
  exact transfer_at_ordinary A x hx ordinary ident
end
end CubicTheta.Nome
end Helminen_PakStokes_PakTransfer

section Helminen_PakStokes_ActionCoordinates
/-! Exact arithmetic of full complex physical actions. Each sign has its own
nonnegative integral coordinates on the squarefree indices. -/
namespace CubicTheta.Physical
open Complex LaplaceWave
noncomputable section

abbrev Core := {d : ℕ // Squarefree d}
abbrev ActionKey := Core →₀ ℕ

private theorem factor (n : ℕ+) : ∃ d : Core, ∃ k : ℕ, 0 < k ∧ k^2*d.val = n.val := by
  obtain ⟨d,k,_,hk,he,hd⟩ := Nat.sq_mul_squarefree_of_pos n.property
  exact ⟨⟨d,hd⟩,k,hk,he⟩

def core (n : ℕ+) : Core := (factor n).choose
def root (n : ℕ+) : ℕ := (factor n).choose_spec.choose
theorem root_pos (n : ℕ+) : 0 < root n := (factor n).choose_spec.choose_spec.1
theorem root_sq_core (n : ℕ+) : (root n)^2*(core n).val = n.val := (factor n).choose_spec.choose_spec.2

def modeKey (n : ℕ+) : ActionKey := Finsupp.single (core n) ((root n)^3)

def readKey : ActionKey →+ ℝ :=
  Finsupp.liftAddHom (fun d : Core ↦ multiplesHom ℝ (cubicAction d.val))

theorem readKey_injective : Function.Injective readKey := by
  let rat (k : ActionKey) : Core →₀ ℚ := k.mapRange Nat.cast (by simp)
  let L := Finsupp.linearCombination ℚ (fun d : Core ↦ cubicAction d.val)
  have repr (k : ActionKey) : L (rat k) = readKey k := by
    induction k using Finsupp.induction with
    | zero => simp [rat,L]
    | single_add d v f _ _ ih =>
      have ha : rat (Finsupp.single d v+f) = Finsupp.single d (v:ℚ)+rat f := by
        classical
        ext i; by_cases hi : d=i <;> simp [rat,hi]
      rw [ha,map_add,ih,map_add]; congr 1
      simp [L,readKey,Algebra.smul_def]
  intro a b he
  have eqn := squarefree_actions_independent.finsuppLinearCombination_injective ((repr a).trans (he.trans (repr b).symm))
  ext i; exact_mod_cast (show (a i:ℚ) = (b i:ℚ) from DFunLike.congr_fun eqn i)

theorem read_mode (n : ℕ+) : readKey (modeKey n) = cubicAction n.val := by
  simp only [readKey,modeKey,Finsupp.liftAddHom_apply_single]
  change ((root n)^3) • cubicAction (core n).val = _
  rw [← root_sq_core n,cubicAction,cubicAction]
  push_cast
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  simp [nsmul_eq_mul]; ring

theorem rate_key (n : ℕ+) : cubicRate action n = (readKey (modeKey n):ℂ)*action := by
  rw [read_mode]
  unfold cubicRate cubicAction
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by exact_mod_cast n.property),Real.rpow_one,← Real.sqrt_eq_rpow]

def fullRate (k : ActionKey × ActionKey) : ℂ :=
  (readKey k.1:ℂ)*action + (readKey k.2:ℂ)*star action

/-- Coincidence of the full physical rates is exactly equality of both
squarefree coordinate vectors. This applies to repeated as well as distinct targets. -/
theorem fullRate_injective : Function.Injective fullRate := by
  have im : action.im = -action.re := by simp [action,radialAction,Complex.mul_re,Complex.mul_im]; ring
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [fullRate,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.star_def,im,
    zero_mul,sub_zero,add_zero] at hr hi
  apply Prod.ext <;> apply readKey_injective <;> apply mul_right_cancel₀ action_pos.ne' <;> linarith

theorem fullRate_add (a b : ActionKey × ActionKey) : fullRate (a+b) = fullRate a + fullRate b := by
  simp [fullRate,add_mul]; ring

/-- A unit coordinate can be supplied only by its fundamental wave. -/
theorem modeKey_le_squarefree {n : ℕ+} (T : Finset Core)
    (h : modeKey n ≤ ∑ d ∈ T, Finsupp.single d 1) : root n = 1 ∧ core n ∈ T := by
  classical
  have he := h (core n)
  simp only [modeKey,Finsupp.single_eq_same,Finsupp.finsetSum_apply,Finsupp.single_apply] at he
  by_cases hc : core n ∈ T
  · simp [hc] at he
    exact ⟨by nlinarith [root_pos n],hc⟩
  · simp [hc] at he; have := root_pos n; omega
end
end CubicTheta.Physical
end Helminen_PakStokes_ActionCoordinates

section Helminen_PakStokes_MarkedSeries
/-! Mark every squarefree direction and each of its two signs. Coefficients
are germs on the physical ray. Each monomial coefficient is a finite sum. -/
namespace CubicTheta.Physical
open Filter Set LaplaceWave
noncomputable section
abbrev Mark := Core ⊕ Core
abbrev Key := Mark →₀ ℕ
abbrev RayGerm := Germ (atTop : Filter ℝ) ℂ
abbrev Marked := MvPowerSeries Mark RayGerm

def keyRate (k : Key) : ℂ := fullRate
  (k.comapDomain Sum.inl Sum.inl_injective.injOn,k.comapDomain Sum.inr Sum.inr_injective.injOn)

theorem keyRate_inj : Function.Injective keyRate := by
  intro a b he
  have h := fullRate_injective he
  have := congrArg (fun p : ActionKey × ActionKey ↦ p.1.sumElim p.2) h
  simpa [Finsupp.comapDomain_sumElim_comapDomain] using this

theorem keyRate_add (a b : Key) : keyRate (a+b) = keyRate a + keyRate b := by
  unfold keyRate; rw [← fullRate_add]
  simp [Finsupp.comapDomain_add_of_injective,Sum.inl_injective,Sum.inr_injective]

namespace JetExpression
def key : (e : JetExpression) → e.Index → Key
  | .coeff _,_ => 0
  | .jet _,.inl n => (modeKey n).sumElim 0
  | .jet _,.inr n => (0 : ActionKey).sumElim (modeKey n)
  | .add a b,i => Sum.elim a.key b.key i
  | .mul a b,i => a.key i.1+b.key i.2

theorem rate_eq_key (e : JetExpression) (i : e.Index) : e.expansion.rate i = keyRate (e.key i) := by
  induction e with
  | coeff => simp [key,keyRate,fullRate,expansion,RayCoefficient.expansion]
  | jet j =>
    cases i with
    | inl n => simpa [key,keyRate,fullRate,Finsupp.comapDomain_inl_sumElim,Finsupp.comapDomain_inr_sumElim,
        expansion,physicalJet,WaveExpansion.add,WaveExpansion.scale,kummerJet,cubicJet] using rate_key n
    | inr n =>
      simpa [key,keyRate,fullRate,Finsupp.comapDomain_inl_sumElim,Finsupp.comapDomain_inr_sumElim,
        expansion,physicalJet,WaveExpansion.add,WaveExpansion.scale,WaveExpansion.conjugate,kummerJet,cubicJet,
        mul_comm] using congrArg star (rate_key n)
  | add a b ha hb => cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  | mul a b ha hb => exact (congrArg₂ (·+·) (ha i.1) (hb i.2)).trans (keyRate_add ..).symm

private theorem sameGroup (e : JetExpression) (i j : e.Index) : e.group i = e.group j ↔ e.key i = e.key j := by
  constructor
  · intro h; apply keyRate_inj; rw [← e.rate_eq_key,← e.rate_eq_key,e.group_rate i,e.group_rate j,h]
  intro h
  have rates := (e.rate_eq_key i).trans ((congrArg keyRate h).trans (e.rate_eq_key j).symm)
  have idx : e.clusterIndex i = e.clusterIndex j := e.decay_strictMono.injective
    (by rw [e.decay_clusterIndex,e.decay_clusterIndex,rates])
  apply Sigma.ext idx
  exact Subtype.heq_iff_coe_eq (by change ∀ x, (∃ u, (e.expansion.rate u).re=e.decay (e.clusterIndex i) ∧ -(e.expansion.rate u).im=x) ↔ _; intro; rw [idx]; rfl) |>.mpr (congrArg (fun c : ℂ ↦ -c.im) rates)

private abbrev Fiber (e : JetExpression) (k : Key) := {i : e.Index // e.key i = k}
private noncomputable instance fiberType (e : JetExpression) (k : Key) : Fintype (Fiber e k) := by
  apply Set.Finite.fintype (s := {i : e.Index | e.key i=k})
  apply (e.finite_window (keyRate k).re).subset
  intro i hi; change (e.expansion.rate i).re ≤ _; rw [e.rate_eq_key i,show e.key i=k from hi]

def marked (e : JetExpression) : Marked := fun k ↦
  ∑ i : Fiber e k, Germ.ofFun (e.expansion.amplitude i)

theorem marked_zero (e : JetExpression)
    (h : ∀ n (j : e.Frequency n), ∀ᶠ x : ℝ in atTop, e.expansion.groupAmplitude e.group ⟨n,j⟩ x=0) :
    e.marked = 0 := by
  classical
  apply MvPowerSeries.ext; intro k
  change (∑ i : Fiber e k, Germ.ofFun (e.expansion.amplitude i)) = 0
  by_cases ex : Nonempty (Fiber e k)
  · obtain ⟨i⟩ := ex
    have sets : {j : e.Index | e.key j=k} = e.group ⁻¹' {e.group i.val} := by
      ext j; exact (i.property ▸ e.sameGroup j i.val).symm
    have hz := h (e.group i.val).1 (e.group i.val).2
    change ∀ᶠ x : ℝ in atTop, (∑' j : e.group ⁻¹' {e.group i.val}, e.expansion.amplitude j x) = 0 at hz
    rw [← sets] at hz
    change ∀ᶠ x : ℝ in atTop, (∑' j : Fiber e k, e.expansion.amplitude j x)=0 at hz
    simp only [tsum_fintype] at hz
    let H := Germ.coeRingHom (atTop : Filter ℝ) (R := ℂ)
    change (∑ j : Fiber e k, H (e.expansion.amplitude j)) = 0
    rw [← map_sum]; apply Germ.coe_eq.mpr
    filter_upwards [hz] with x hx; simpa only [Finset.sum_apply] using hx
  · let _ : IsEmpty (Fiber e k) := not_nonempty_iff.mp ex; simp

private def splitSum (a b : JetExpression) (k : Key) :
    Fiber (.add a b) k ≃ Fiber a k ⊕ Fiber b k where
  toFun i := match i with
    | ⟨.inl j,h⟩ => .inl ⟨j,h⟩
    | ⟨.inr j,h⟩ => .inr ⟨j,h⟩
  invFun i := match i with
    | .inl j => ⟨.inl j.val,j.property⟩
    | .inr j => ⟨.inr j.val,j.property⟩
  left_inv := by rintro ⟨i,hi⟩; cases i <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem marked_add (a b : JetExpression) : (a.add b).marked = a.marked+b.marked := by
  classical
  apply MvPowerSeries.ext; intro k
  rw [map_add]
  change (∑ i : Fiber (.add a b) k, _) = MvPowerSeries.coeff k a.marked + MvPowerSeries.coeff k b.marked
  let f : Fiber a k ⊕ Fiber b k → RayGerm := Sum.elim (fun i : Fiber a k ↦ Germ.ofFun (a.expansion.amplitude i))
    (fun i : Fiber b k ↦ Germ.ofFun (b.expansion.amplitude i))
  rw [Fintype.sum_equiv (splitSum a b k) _ f (by rintro ⟨(i|i),h⟩ <;> rfl),Fintype.sum_sum_type]
  rfl

private def splitProduct (a b : JetExpression) (k : Key) [DecidableEq Mark] :
    Fiber (.mul a b) k ≃ (Σ d : ↥(Finset.HasAntidiagonal.antidiagonal k), Fiber a d.val.1 × Fiber b d.val.2) where
  toFun i := ⟨⟨(a.key i.val.1,b.key i.val.2),Finset.HasAntidiagonal.mem_antidiagonal.mpr i.property⟩,
    ⟨i.val.1,rfl⟩,⟨i.val.2,rfl⟩⟩
  invFun := fun ⟨d,i,j⟩ ↦ ⟨(i.val,j.val),by
    change a.key i.val+b.key j.val=k
    rw [i.property,j.property]; exact Finset.HasAntidiagonal.mem_antidiagonal.mp d.property⟩
  left_inv := fun _ ↦ rfl
  right_inv := by
    rintro ⟨⟨⟨s,t⟩,hd⟩,⟨i,hi⟩,⟨j,hj⟩⟩
    change a.key i = s at hi; change b.key j=t at hj; subst s; subst t; rfl

theorem marked_mul (a b : JetExpression) : (a.mul b).marked = a.marked*b.marked := by
  classical
  apply MvPowerSeries.ext; intro k
  rw [MvPowerSeries.coeff_mul,← Finset.sum_coe_sort]
  let f (i : Σ d : ↥(Finset.HasAntidiagonal.antidiagonal k), Fiber a d.val.1 × Fiber b d.val.2) :=
    (Germ.ofFun (a.expansion.amplitude i.2.1) : RayGerm) * Germ.ofFun (b.expansion.amplitude i.2.2)
  change (∑ i : Fiber (.mul a b) k, _) = _
  rw [Fintype.sum_equiv (splitProduct a b k) _ f (by intro i; rfl),Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro d _
  rw [Fintype.sum_prod_type]
  simp [f,marked,MvPowerSeries.coeff_apply,Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_comm

theorem marked_coeff (a : RayCoefficient) :
    (JetExpression.coeff a).marked = MvPowerSeries.C (Germ.ofFun a.value) := by
  classical
  apply MvPowerSeries.ext; intro k
  rw [MvPowerSeries.coeff_C]
  by_cases hk : k=0
  · subst k; let E : Fiber (.coeff a) 0 ≃ Unit := ⟨fun i ↦ i.val,fun i ↦ ⟨i,rfl⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
    change (∑ i : Fiber (.coeff a) 0, _) = _
    rw [Fintype.sum_equiv E _ (fun _ ↦ (Germ.ofFun a.value : RayGerm)) (by intro _; rfl)]; simp
  · let _ : IsEmpty (Fiber (.coeff a) k) := ⟨fun i ↦ hk i.property.symm⟩
    simp [marked,MvPowerSeries.coeff_apply,hk]
end JetExpression
end
end CubicTheta.Physical
end Helminen_PakStokes_MarkedSeries

section Helminen_PakStokes_PhysicalJacobian
/-! The linear coefficients of the marked jets are the single fundamental
Airy waves. Their eventual Vandermonde determinant is a unit of the germ ring. -/
namespace CubicTheta.Physical
open Filter Matrix Complex LaplaceWave JetExpression
open scoped Topology
noncomputable section

instance germComplexAlgebra : Algebra ℂ RayGerm :=
  ((Germ.coeRingHom (atTop : Filter ℝ)).comp (Pi.constRingHom ℝ ℂ)).toAlgebra

def markedJet (j : ℕ) := (JetExpression.jet j).withBackground.marked

private def positiveCore (d : Core) : ℕ+ := ⟨d.val,Nat.pos_of_ne_zero d.property.ne_zero⟩

private theorem key_core (d : Core) : modeKey (positiveCore d) = Finsupp.single d 1 := by
  let n := positiveCore d
  have he := root_sq_core n
  have sq : root n * root n ∣ d.val := ⟨_,by simpa [sq,n,positiveCore] using he.symm⟩
  have r := Nat.isUnit_iff.mp (d.property _ sq)
  rw [r,one_pow,one_mul] at he
  have eqc : core n = d := Subtype.ext he
  change modeKey n = _
  simp [modeKey,r,eqc]

private theorem mode_unique (n : ℕ+) {d : Core} (hk : modeKey n = Finsupp.single d 1) :
    n = positiveCore d := by
  have hle : modeKey n ≤ ∑ c ∈ ({d} : Finset Core), Finsupp.single c 1 := by classical simp [hk]
  obtain ⟨r,hc⟩ := modeKey_le_squarefree _ hle
  have hval : core n = d := by simpa using hc
  apply Subtype.ext
  change n.val=d.val
  simpa only [r,one_pow,one_mul,hval] using (root_sq_core n).symm

private theorem first_jet (j : ℕ) (d : Core) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl d) 1) (markedJet j) =
      Germ.ofFun ((physicalJet j).amplitude (.inl (positiveCore d))) := by
  classical
  let k : Key := Finsupp.single (Sum.inl d) 1
  let e := JetExpression.jet j
  have hne : k ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  change MvPowerSeries.coeff k ((e.add (.coeff (backgroundCoefficient j))).marked) = _
  rw [marked_add,marked_coeff,map_add,MvPowerSeries.coeff_C]; simp only [hne,ite_false,add_zero]
  let I : Fiber e k := ⟨Sum.inl (positiveCore d),by change (modeKey _).sumElim 0 = k; simp [key_core,k]⟩
  have only (x : Fiber e k) : x=I := by
    apply Subtype.ext; obtain ⟨i,hi⟩ := x
    change e.key i=k at hi
    rcases i with n|n
    · change (modeKey n).sumElim 0=k at hi
      have eqn : modeKey n = Finsupp.single d 1 := by
        apply DFunLike.ext; intro c
        simpa [k,Finsupp.single_apply] using DFunLike.congr_fun hi (.inl c)
      exact congrArg Sum.inl (mode_unique n eqn)
    · change (0 : ActionKey).sumElim (modeKey n)=k at hi
      simpa [k] using DFunLike.congr_fun hi (.inl d)
  change (∑ x : Fiber e k, _) = _
  rw [Finset.sum_eq_single I (fun x _ hn ↦ (hn (only x)).elim) (by simp)]
  rfl

private theorem pref_ne (n : ℕ+) : coefficient * modeFactor n ≠ 0 := by
  have hh : h ≠ 0 := fun he ↦ by have := congrArg Complex.im he; norm_num [h] at this
  have ha : (alphaConst:ℂ) ≠ 0 := by exact_mod_cast alphaPos.ne'
  have hp := Real.rpow_pos_of_pos lengthPos (-(1/4:ℝ))
  have np : 0 < (n:ℝ) := by exact_mod_cast n.property
  unfold coefficient modeFactor
  apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos np _).ne')
  apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
  apply mul_ne_zero _ airyWaveConstant_ne_zero
  apply div_ne_zero _ ha
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hh

private theorem scaled_jet (n : ℕ+) (j : ℕ) :
    Tendsto (fun p : ℝ ↦ ((p^(-(1/2:ℝ)):ℝ):ℂ)*(physicalJet j).amplitude (.inl n) p)
      atTop (𝓝 ((coefficient*modeFactor n)*(-cubicRate action n)^j)) := by
  let c := cubicRate action n
  have hc : 0<c.re := rate_pos action_pos n
  have a := cubicBeta_analytic hc
  have lim := amplitude_limit (a.continuousOn.mono Set.Ioi_subset_Ici_self) (a 0 (Set.mem_Ici.mpr le_rfl)).continuousAt
    (fun u hu ↦ cubicBeta_bound hc hu.le) c j (3/2) 0
  have normed : Tendsto (fun x : ℝ ↦ ((x^(-(1/2:ℝ)):ℝ):ℂ)*amplitude (cubicBetaKernel c) c j (3/2) 0 x)
      atTop (𝓝 ((-c)^j)) := by
    norm_num [cubicBeta_zero,Complex.real_smul] at lim ⊢
    exact lim
  simpa only [physicalJet,WaveExpansion.add,Sum.elim_inl,WaveExpansion.scale,kummerJet,cubicJet,
    c,mul_assoc,mul_left_comm,mul_comm] using normed.const_mul (coefficient*modeFactor n)

private theorem matrix_unit {J : ℕ} (node : Fin J → Core) (inj : Function.Injective node) :
    IsUnit (Matrix.of fun i (j : Fin J) ↦
      MvPowerSeries.coeff (Finsupp.single (Sum.inl (node i)) 1) (markedJet j.val)).det := by
  classical
  let n (i : Fin J) := positiveCore (node i)
  let rate (i : Fin J) := -cubicRate action (n i)
  have hn : Function.Injective rate := by
    intro i j he; apply inj
    have hr : cubicRate action (n i) = cubicRate action (n j) := neg_injective he
    rw [rate_key,rate_key] at hr
    have hz : action ≠ 0 := fun h ↦ by have := action_pos; simp [h] at this
    have hh := readKey_injective (Complex.ofReal_injective (mul_right_cancel₀ hz hr))
    simp only [n,key_core] at hh
    by_contra hij
    have := DFunLike.congr_fun hh (node i); simp [hij] at this
  let V := Matrix.vandermonde rate
  let L := Matrix.of fun i j ↦ (coefficient*modeFactor (n i))*V i j
  have hnz : L.det ≠ 0 := by
    unfold L; rw [det_mul_column]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pref_ne _)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hn)
  let M (p : ℝ) := Matrix.of fun i (j : Fin J) ↦ (physicalJet j.val).amplitude (.inl (n i)) p
  let scale (p : ℝ) := ((p^(-(1/2:ℝ)):ℝ):ℂ)
  have lim : Tendsto (fun p ↦ scale p • M p) atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    exact scaled_jet (n i) j.val
  have nonzero := ((continuous_id.matrix_det.tendsto L).comp lim).eventually (isOpen_ne.mem_nhds hnz)
  have detNZ : ∀ᶠ p in atTop, (M p).det ≠ 0 := by
    filter_upwards [nonzero] with p hp
    change (scale p • M p).det ≠ 0 at hp
    rw [Matrix.det_smul] at hp; exact right_ne_zero_of_mul hp
  let H := Germ.coeRingHom (atTop : Filter ℝ) (R := ℂ)
  let N : Matrix (Fin J) (Fin J) (ℝ → ℂ) := Matrix.of fun i j p ↦ M p i j
  have point (p : ℝ) : N.det p = (M p).det := (Pi.evalRingHom _ p).map_det N
  have hu : IsUnit (H N.det) := by
    apply isUnit_iff_exists_inv.mpr; refine ⟨H (fun p ↦ (N.det p)⁻¹),?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards [detNZ] with p hp; change N.det p * (N.det p)⁻¹=1; simp [point,hp]
  rw [H.map_det] at hu
  simp_rw [first_jet]
  have eqm : (Matrix.of fun i (j : Fin J) ↦ (Germ.ofFun ((physicalJet j.val).amplitude (.inl (positiveCore (node i)))) : RayGerm)) = H.mapMatrix N := by ext i j; rfl
  rwa [eqm]

theorem independent_marked_jets (J : ℕ) :
    AlgebraicIndependent ℂ (fun i : Fin J ↦ markedJet i.val) := by
  let node (i : Fin J) : Core := ⟨Nat.nth Nat.Prime i.val,(Nat.prime_nth_prime _).squarefree⟩
  have inj : Function.Injective node := fun i j h ↦ Fin.ext
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h))
  exact independent_of_marked_jacobian (fun i ↦ Sum.inl (node i)) _ (matrix_unit node inj)
end
end CubicTheta.Physical
end Helminen_PakStokes_PhysicalJacobian

section Helminen_PakStokes_RealRayExtension
/-! Real-analytic complex-valued kernels on the positive ray admit compatible
holomorphic extensions on an open neighborhood stable under radial contraction.
This supplies the domain needed by the existing convolution theorem. -/
namespace CubicTheta
open Complex Set Filter Metric
open scoped Topology
noncomputable section

private theorem disk_extension {F : ℝ → ℂ} {x : ℝ} (hf : AnalyticAt ℝ F x) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧ AnalyticOnNhd ℂ g (ball (x:ℂ) r) ∧
      ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) r → g y = F y := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨s,hs,hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hs)
  let f (n : ℕ) (z : ℂ) := (z-x)^n*p.coeff n
  have budget := p.summable_norm_mul_pow (hsR.trans_le hp.r_le)
  have bound (n : ℕ) (z : ℂ) (hz : z ∈ ball (x:ℂ) s) :
      ‖f n z‖ ≤ ‖p n‖*(s:ℝ)^n := by
    change ‖(z-(x:ℂ))^n*p.coeff n‖ ≤ _
    rw [norm_mul,norm_pow,FormalMultilinearSeries.norm_apply_eq_norm_coef,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using (mem_ball.mp hz).le) n) (norm_nonneg _)
  refine ⟨s,fun z ↦ ∑' n, f n z,hs',(Complex.differentiableOn_tsum_of_summable_norm budget
    (fun n ↦ by unfold f; fun_prop) isOpen_ball bound).analyticOnNhd isOpen_ball,?_⟩
  intro y hy
  have hr : ‖y-x‖₊ < s := by exact_mod_cast (show ‖y-x‖ < (s:ℝ) by simpa [dist_eq_norm,← Complex.ofReal_sub] using mem_ball.mp hy)
  have hmem : y-x ∈ eball (0:ℝ) R := by
    rw [mem_eball,edist_zero_right]; exact (ENNReal.coe_lt_coe.mpr hr).trans hsR
  simpa [f,FormalMultilinearSeries.apply_eq_pow_smul_coeff,Complex.real_smul] using! (hp.hasSum hmem).tsum_eq

private theorem disk_agree {F : ℝ → ℂ} {a b : ℝ} {r s : ℝ} {g h : ℂ → ℂ}
    (ga : AnalyticOnNhd ℂ g (ball (a:ℂ) r)) (ha : AnalyticOnNhd ℂ h (ball (b:ℂ) s))
    (gr : ∀ u : ℝ, (u:ℂ) ∈ ball (a:ℂ) r → g u = F u)
    (hr : ∀ u : ℝ, (u:ℂ) ∈ ball (b:ℂ) s → h u = F u) :
    EqOn g h (ball (a:ℂ) r ∩ ball (b:ℂ) s) := by
  intro z hz
  let U := ball (a:ℂ) r ∩ ball (b:ℂ) s
  have proj (c : ℝ) : dist (z.re:ℂ) (c:ℂ) ≤ dist z (c:ℂ) := by
    simpa [dist_eq_norm,← Complex.ofReal_sub,Real.norm_eq_abs] using Complex.abs_re_le_norm (z-c)
  have center : (z.re:ℂ) ∈ U := ⟨(proj a).trans_lt hz.1,(proj b).trans_lt hz.2⟩
  have nb := Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
    ((isOpen_ball.inter isOpen_ball).mem_nhds center)
  have eqreal : ∀ᶠ u : ℝ in 𝓝[≠] z.re, g (u:ℂ) = h u :=
    Filter.mem_of_superset (nhdsWithin_le_nhds nb) <| fun u hu ↦ (gr u hu.1).trans (hr u hu.2).symm
  have transport : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun _ hu ↦ fun he ↦ hu (Complex.ofReal_injective he)⟩
  exact (ga.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq (ha.mono inter_subset_right)
    (((convex_ball (a:ℂ) r).inter (convex_ball (b:ℂ) s)).isPreconnected) center
    (transport.frequently eqreal.frequently) hz

/-- The extension agrees on the entire real line. Off its open domain its
complex values are immaterial. -/
theorem real_ray_extension {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ici 0)) :
    ∃ (G : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ AnalyticOnNhd ℂ G U ∧
      (∀ t : ℝ, 0≤t → (t:ℂ) ∈ U) ∧
      (∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ U) ∧ ∀ t : ℝ, G t = F t := by
  classical
  choose r g pos anal eqn using fun x : Ici (0:ℝ) ↦ disk_extension (hF x x.property)
  let B (x : Ici (0:ℝ)) := ball ((x:ℝ):ℂ) (r x)
  let V := ⋃ x, B x
  let G (z : ℂ) := if h : ∃ x, z ∈ B x then g h.choose z else F z.re
  have agree (x : Ici (0:ℝ)) : EqOn G (g x) (B x) := by
    intro z hz
    have he : ∃ i, z ∈ B i := ⟨x,hz⟩
    simp only [G,dif_pos he]
    exact disk_agree (anal _) (anal _) (eqn _) (eqn _) ⟨he.choose_spec,hz⟩
  have vopen : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_ball
  have holo : AnalyticOnNhd ℂ G V := by
    intro z hz; obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    exact (anal x z hx).congr (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun _ h ↦ (agree x h).symm)
  have realV (t : ℝ) (ht : 0≤t) : (t:ℂ) ∈ V := mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (pos _)⟩
  let U := {z : ℂ | ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ V}
  have uopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    let W := (fun a : ℝ × ℂ ↦ (a.1:ℂ)*a.2) ⁻¹' V
    have wo : IsOpen W := vopen.preimage (by fun_prop)
    have hsub : (Icc (0:ℝ) 1) ×ˢ ({z} : Set ℂ) ⊆ W := by
      rintro ⟨t,u⟩ ⟨ht,hu⟩; rcases Set.mem_singleton_iff.mp hu with rfl; exact hz t ht
    obtain ⟨A,C,_,co,ha,hc,hac⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton wo hsub
    exact Filter.mem_of_superset (co.mem_nhds (hc (mem_singleton _))) fun u hu t ht ↦ hac (show (t,u) ∈ A ×ˢ C from ⟨ha ht,hu⟩)
  refine ⟨G,U,uopen,holo.mono (fun z hz ↦ by simpa using hz 1 (by simp)),?_,?_,?_⟩
  · intro t ht a ha; simpa only [← ofReal_mul] using realV (a*t) (mul_nonneg ha.1 ht)
  · intro z hz t ht a ha; rw [← mul_assoc,← ofReal_mul]; exact hz _ ⟨mul_nonneg ha.1 ht.1,
        (mul_le_mul_of_nonneg_left ht.2 ha.1).trans (by simpa using ha.2)⟩
  · intro t; dsimp only [G]; split
    next h => exact eqn _ _ h.choose_spec
    next => simp

theorem positive_convolution_analytic {F G : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Ici 0)) (hG : AnalyticOnNhd ℝ G (Ici 0)) :
    AnalyticOnNhd ℝ (borelProduct F G) (Ici 0) := by
  obtain ⟨f,U,ho,ha,hr,hs,hf⟩ := real_ray_extension hF
  obtain ⟨g,V,jo,ja,jr,js,hg⟩ := real_ray_extension hG
  simpa only [hf,hg] using borelProduct_analytic (U := U ∩ V) (ho.inter jo)
    (fun z hz t ht ↦ ⟨hs _ hz.1 _ ht,js _ hz.2 _ ht⟩)
    (fun x hx ↦ ⟨hr x hx,jr x hx⟩) (ha.mono inter_subset_left) (ja.mono inter_subset_right)

end
end CubicTheta
end Helminen_PakStokes_RealRayExtension

section Helminen_PakStokes_RayAlgebra
/-! Exact arithmetic of Laplace amplitudes on the physical ray. Integer shifts
are aligned by primitive convolution. Hence cancellation within a parity
takes place inside a single analytic kernel. -/
namespace CubicTheta
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def RayDensity (F : ℝ → ℂ) := AnalyticOnNhd ℝ F (Ici 0) ∧ ExpType F

namespace RayDensity
theorem const (c : ℂ) : RayDensity (fun _ ↦ c) :=
  ⟨analyticOnNhd_const,‖c‖,0,norm_nonneg _,le_rfl,by simp⟩

theorem add {F G} (hf : RayDensity F) (hg : RayDensity G) : RayDensity (fun u ↦ F u + G u) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem conv {F G} (hf : RayDensity F) (hg : RayDensity G) : RayDensity (borelProduct F G) :=
  ⟨positive_convolution_analytic hf.1 hg.1,hf.2.convolution hg.2⟩

theorem integrable {F} (hf : RayDensity F) :
    ∀ᶠ x in atTop, IntegrableOn (weighted x F) (Ioi 0) := by
  obtain ⟨C,D,_,_,h⟩ := hf.2
  exact (eventually_gt_atTop D).mono fun _ hx ↦ weighted_integrable
    (hf.1.continuousOn.mono Ioi_subset_Ici_self) (fun u hu ↦ h u hu.le) hx

theorem conjugate {F} (hf : RayDensity F) : RayDensity (fun u ↦ star (F u)) := by
  obtain ⟨C,D,hC,hD,h⟩ := hf.2
  exact ⟨fun x hx ↦ (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hf.1 x hx),
    C,D,hC,hD,by simpa using h⟩
end RayDensity

private theorem sum_const (c : ℂ) (x : ℝ) : raySum (fun _ ↦ c) x = c := by
  simp only [raySum,integral_smul_const,integral_exp_neg_Ioi_zero,one_smul]

/-- A normalized Laplace representation with a specified outside power. -/
def AtPower (s : ℝ) (f : ℝ → ℂ) := ∃ F, RayDensity F ∧
  ∀ᶠ x : ℝ in atTop, f x = x^s • raySum F x

namespace AtPower
theorem congr {s f g} (h : AtPower s f) (eqn : f =ᶠ[atTop] g) : AtPower s g := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,hF,eqn.symm.trans he⟩

theorem add {s f g} (h : AtPower s f) (k : AtPower s g) : AtPower s (fun x ↦ f x+g x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨G,hG,ge⟩ := k
  refine ⟨_,hF.add hG,?_⟩
  filter_upwards [he,ge,hF.integrable,hG.integrable,eventually_gt_atTop (0:ℝ)] with x hf hg fi gi hx
  rw [hf,hg,raySum_eq_weighted _ hx,raySum_eq_weighted _ hx,raySum_eq_weighted _ hx]
  rw [show weighted x (fun u ↦ F u + G u) = (fun u ↦ weighted x F u + weighted x G u) by funext u; simp only [weighted,smul_add],integral_add fi gi,smul_add,smul_add]

theorem mul {s t f g} (h : AtPower s f) (k : AtPower t g) : AtPower (s+t+1) (fun x ↦ f x*g x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨G,hG,ge⟩ := k
  refine ⟨_,hF.conv hG,?_⟩
  filter_upwards [he,ge,hF.integrable,hG.integrable,eventually_gt_atTop (0:ℝ)] with x hf hg fi gi hx
  rw [hf,hg,smul_mul_assoc,mul_smul_comm,raySum_product _ _ hx fi gi,
    smul_smul,smul_smul,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]

theorem const (c : ℂ) : AtPower 0 (fun _ ↦ c) :=
  ⟨_,RayDensity.const c,.of_forall fun x ↦ by simp [sum_const]⟩

theorem raise {s f} (h : AtPower s f) (n : ℕ) : AtPower (s+n) f := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [Nat.cast_add,add_assoc] using (ih.mul (const 1))

theorem shift {s f} (h : AtPower s f) (t : ℝ) : AtPower (t+s) (fun x : ℝ ↦ x^t • f x) := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,hF,by filter_upwards [he,eventually_gt_atTop (0:ℝ)] with x he hx; rw [he,smul_smul,Real.rpow_add hx]⟩

theorem conjugate {s f} (h : AtPower s f) : AtPower s (fun x ↦ star (f x)) := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨_,hF.conjugate,?_⟩
  filter_upwards [he] with x hx
  rw [hx,star_smul]; simp only [star_trivial]
  congr 1
  change (starRingEnd ℂ) (∫ u in Ioi (0:ℝ), Real.exp (-u) • F (u/x)) = _
  rw [← integral_conj]; unfold raySum; congr 1; funext u; exact star_smul _ _
end AtPower

/-- A coset of the integer powers. -/
def PowerClass (t : ℝ) (f : ℝ → ℂ) := ∃ k : ℤ, AtPower (t+k) f

namespace PowerClass
theorem congr {s f g} (h : PowerClass s f) (eqn : f =ᶠ[atTop] g) : PowerClass s g := by
  obtain ⟨k,h⟩ := h; exact ⟨k,h.congr eqn⟩

theorem add {s f g} (h : PowerClass s f) (j : PowerClass s g) : PowerClass s (fun x ↦ f x+g x) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,j⟩ := j
  let m := max k l
  have lift' {a : ℤ} {f} (ha : a ≤ m) (h : AtPower (s+a) f) : AtPower (s+m) f := by
    have eqn : a + ((m-a).toNat:ℤ) = m := by omega
    have eqr : (s+(a:ℝ))+((m-a).toNat:ℝ) = s+(m:ℝ) := by
      rw [add_assoc]; congr 1; exact_mod_cast eqn
    exact eqr ▸ h.raise (m-a).toNat
  exact ⟨m,(lift' (le_max_left ..) h).add (lift' (le_max_right ..) j)⟩

theorem mul {s t f g} (h : PowerClass s f) (j : PowerClass t g) :
    PowerClass (s+t) (fun x ↦ f x*g x) := by
  obtain ⟨k,h⟩ := h; obtain ⟨l,j⟩ := j
  refine ⟨k+l+1,?_⟩; convert h.mul j using 1; push_cast; ring

theorem reindex {s t f} (h : PowerClass s f) (k : ℤ) (eqn : s=t+k) : PowerClass t f := by
  obtain ⟨l,h⟩ := h; refine ⟨k+l,?_⟩; simpa [eqn,add_assoc] using h

theorem const (c : ℂ) : PowerClass 0 (fun _ ↦ c) := ⟨0,by simpa using AtPower.const c⟩

theorem zero (s : ℝ) : PowerClass s (fun _ ↦ 0) :=
  ⟨0,_,RayDensity.const 0,.of_forall fun x ↦ by simp [sum_const]⟩

theorem conjugate {s f} (h : PowerClass s f) : PowerClass s (fun x ↦ star (f x)) := by
  obtain ⟨k,h⟩ := h; exact ⟨k,h.conjugate⟩
end PowerClass
end
end CubicTheta
end Helminen_PakStokes_RayAlgebra

section Helminen_PakStokes_PhysicalParity
/-! The two parity classes of the differentiated physical cube series,
including every finite full-action fiber of a polynomial expression. -/
namespace CubicTheta
open Set Filter MeasureTheory LaplaceWave
open scoped Topology
noncomputable section

def TwoParities (f : ℝ → ℂ) := ∃ a b : ℝ → ℂ, PowerClass 0 a ∧ PowerClass (1/2) b ∧
    f =ᶠ[atTop] fun x ↦ a x+b x

namespace TwoParities
theorem of_integer {f} (h : PowerClass 0 f) : TwoParities f :=
  ⟨_,_,h,PowerClass.zero _,by simp⟩
theorem of_half {f} (h : PowerClass (1/2) f) : TwoParities f :=
  ⟨_,_,PowerClass.zero _,h,by simp⟩
theorem add {f g} (hf : TwoParities f) (hg : TwoParities g) : TwoParities (fun x ↦ f x + g x) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf; obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_,_,ha.add hc,hb.add hd,?_⟩
  filter_upwards [he,hg] with x he hg; rw [he,hg]; ring

theorem mul {f g} (hf : TwoParities f) (hg : TwoParities g) : TwoParities (fun x ↦ f x * g x) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf; obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_,_,((ha.mul hc).reindex 0 (by norm_num)).add ((hb.mul hd).reindex 1 (by norm_num)),
    ((ha.mul hd).reindex 0 (by norm_num)).add ((hb.mul hc).reindex 0 (by norm_num)),?_⟩
  filter_upwards [he,hg] with x he hg; rw [he,hg]; ring

theorem finsetSum {ι} (S : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, TwoParities (f i)) :
    TwoParities (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using of_integer (PowerClass.const 0)
  | insert i S hi ih => simpa [Finset.sum_insert hi] using
      (hf i (by simp)).add (ih (fun j hj ↦ hf j (by simp [hj])))

/-- Different integer shifts of the two parities give disjoint Watson orders. -/
theorem kernels {f} (hf : TwoParities f) : ∃ F G s t, RayDensity F ∧ RayDensity G ∧
    (∀ n m : ℕ, (n:ℝ)-s ≠ (m:ℝ)-t) ∧
    ∀ᶠ x : ℝ in atTop, f x = x^s • raySum F x + x^t • raySum G x := by
  obtain ⟨a,b,⟨k,F,hF,ha⟩,⟨l,G,hG,hb⟩,he⟩ := hf
  refine ⟨F,G,0+k,1/2+l,hF,hG,?_,?_⟩
  · intro n m eqn
    have hh : 2*((n:ℤ)-k) = 2*((m:ℤ)-l)-1 := by
      exact_mod_cast (show (2:ℝ)*(n-k) = 2*(m-l)-1 by linarith)
    omega
  filter_upwards [ha,hb,he] with x ha hb he; rw [he,ha,hb]
end TwoParities

private theorem class_scale {s f} (c : ℂ) (h : PowerClass s f) :
    PowerClass s (fun x ↦ c*f x) := by simpa using (PowerClass.const c).mul h

private theorem moment_density {F : ℝ → ℂ} (hF : RayDensity F) (m : ℕ) :
    RayDensity (fun u : ℝ ↦ u^m • F u) := by
  refine ⟨fun x hx ↦ (analyticAt_id.pow m).smul (hF.1 x hx),?_⟩
  induction m with
  | zero => simpa using hF.2
  | succ m ih =>
    simpa only [pow_succ',mul_smul,Complex.real_smul] using ih.times_u

private theorem wave_class {F : ℝ → ℂ} (hF : RayDensity F) (c : ℂ) (j : ℕ) (d : ℝ) (m : ℕ) :
    PowerClass d (amplitude F c j d m) := by
  induction j generalizing d m with
  | zero =>
    refine ⟨-1,_,moment_density hF m,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [raySum_eq_weighted _ hx,smul_smul]
    have scale : x^(d+((-1:ℤ):ℝ))*x = x^d := by
      calc _ = x^(d-1)*x^(1:ℝ) := by simp [sub_eq_add_neg]
           _ = _ := by rw [← Real.rpow_add hx]; norm_num
    rw [scale]; rfl
  | succ j ih =>
    have a := class_scale (-c) (ih d m)
    have b := class_scale (d:ℂ) ((ih (d-1) m).reindex (t := d) (-1) (by norm_num [sub_eq_add_neg]))
    have e := class_scale (-1) (ih d (m+1))
    simpa [amplitude,sub_eq_add_neg] using (a.add b).add e

namespace Physical
private theorem jet_half (j : ℕ) (i : ℕ+ ⊕ ℕ+) : PowerClass (1/2) ((physicalJet j).amplitude i) := by
  have h (n : ℕ+) := by
    let c := cubicRate action n
    have hc : 0 < c.re := rate_pos action_pos n
    have hd : RayDensity (cubicBetaKernel c) := ⟨cubicBeta_analytic hc,1,0,by norm_num,le_rfl,
      fun u hu ↦ by simpa using cubicBeta_bound hc hu⟩
    exact class_scale coefficient (class_scale (modeFactor n)
      ((wave_class hd c j (3/2) 0).reindex 1 (show (3/2:ℝ)=1/2+(1:ℤ) by norm_num)))
  cases i with
  | inl n => exact h n
  | inr n => exact (h n).conjugate

private theorem background_integer (j : ℕ) : PowerClass 0 (backgroundCoefficient j).value := by
  open BackgroundInverse in
  have hd (k : ℕ) : RayDensity (momentKernel k) := by
    obtain ⟨C,h⟩ := momentKernel_growth k
    refine ⟨momentKernel_analytic k,max C ‖momentKernel k 0‖,1,(norm_nonneg _).trans (le_max_right ..),
      zero_le_one,fun u hu ↦ ?_⟩
    rcases hu.eq_or_lt with rfl|hu
    · simp
    · simpa using (h u hu).trans (mul_le_mul_of_nonneg_right (le_max_left C _) (Real.exp_pos u).le)
  open BackgroundInverse in
  have hzero (k : ℕ) : PowerClass 0 (fun p : ℝ ↦ (p:ℂ)*rawMoment k p) :=
    ⟨0,_,hd k,by filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp; simp [rawMoment_normalized k hp]⟩
  open BackgroundInverse in
  have hm (k : ℕ) : PowerClass 0 (rawMoment k) := by
    refine ⟨-1,_,hd k,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    rw [← rawMoment_normalized k hp]; simp only [Int.cast_neg,Int.cast_one,zero_add,Real.rpow_neg_one,Complex.real_smul,Complex.ofReal_inv]
    field_simp [hp.ne']
  open BackgroundInverse in
  cases j with
  | zero => exact (hzero 0).congr ((eventually_gt_atTop (0:ℝ)).mono fun p hp ↦ (background_raw hp).symm)
  | succ j => exact ((hzero (j+1)).add (class_scale _ (hm j))).congr (background_derivatives j).symm

namespace JetExpression
/-- Only coefficient leaves require a hypothesis. Each constant satisfies it. -/
def Admissible : JetExpression → Prop
  | .coeff a => TwoParities a.value
  | .jet _ => True
  | .add a b | .mul a b => Admissible a ∧ Admissible b

theorem admissible_background {e : JetExpression} (h : e.Admissible) : e.withBackground.Admissible := by
  induction e with
  | coeff => exact h
  | jet j => exact ⟨trivial,TwoParities.of_integer (background_integer j)⟩
  | add a b ha hb | mul a b ha hb => exact ⟨ha h.1,hb h.2⟩

theorem term_parities {e : JetExpression} (h : e.Admissible) (i : e.Index) :
    TwoParities (e.expansion.amplitude i) := by
  induction e with
  | coeff => exact h
  | jet j => exact TwoParities.of_half (jet_half j i)
  | add a b ha hb => cases i with
    | inl i => exact ha h.1 i
    | inr i => exact hb h.2 i
  | mul a b ha hb => exact (ha h.1 i.1).mul (hb h.2 i.2)

theorem group_parities {e : JetExpression} (h : e.Admissible) (k : Σ n, e.Frequency n) :
    TwoParities (e.expansion.groupAmplitude e.group k) := by
  classical
  have small : (e.group ⁻¹' {k}).Finite := (e.finite_window (e.decay k.1)).subset (by
    intro i hi; have he : e.group i = k := hi
    change (e.expansion.rate i).re ≤ _; rw [e.group_rate i,he])
  let _ := small.fintype
  unfold WaveExpansion.groupAmplitude
  simpa [WaveExpansion.groupAmplitude,tsum_fintype] using TwoParities.finsetSum Finset.univ
    (fun i : e.group ⁻¹' {k} ↦ e.expansion.amplitude i) (fun i _ ↦ term_parities h i)
end JetExpression
end Physical
end
end CubicTheta
end Helminen_PakStokes_PhysicalParity

section Helminen_PakStokes_ThetaControls
/-! Regression controls for the physical action argument. -/
namespace CubicTheta
open Real

/-- The exact Gaussian control in the original temperature variable. The dual
exponentials have physical actions π² n² in the variable 1/t. -/
theorem square_physical_identity {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, exp (-t*(n:ℝ)^2)) =
      1 / (t/π)^(1/2:ℝ) * ∑' n : ℤ, exp (-(π^2/t)*(n:ℝ)^2) := by
  convert Real.tsum_exp_neg_mul_int_sq (div_pos ht Real.pi_pos) using 2
  · funext n; congr 1; field_simp
  · congr 1; funext n; congr 1; field_simp

/-- Every nonfundamental square action collides with at most five strictly
smaller square actions. Zero summands may simply be deleted. -/
theorem square_collision_five (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧
       (n-1)^2 + a^2 + b^2 + c^2 + d^2 = n^2 := by
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares (2*n-1)
  have hpos : 1 ≤ 2*n := by omega
  have h1 := Nat.sub_add_cancel hpos
  have h2 := Nat.sub_add_cancel (show 1 ≤ n by omega)
  have bound (x : ℕ) (hx : x^2 ≤ 2*n-1) : x<n := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    nlinarith [Nat.zero_le ((n-1)*(n-1))]
  refine ⟨a,b,c,d,bound a (by omega),bound b (by omega),bound c (by omega),bound d (by omega),?_⟩
  nlinarith

/-- The cusp parametrization gives an exact singular-background test for a
first-order differential polynomial. Put u = exp(-p/2), y = u²+u³. -/
theorem cusp_separant_control (u : ℝ) (hu : 0 < u) :
    let y := u^2+u^3
    let z := -u^2-(3/2:ℝ)*u^3
    (3*y+2*z)^3-4*(y+z)^2 = 0 ∧
    0 < 6*(3*y+2*z)^2-8*(y+z) := by
  dsimp
  constructor
  · ring
  · convert (show 0 < 6*u^4+4*u^3 by positivity) using 1; ring

/-- Eliminate the independent variable as well as the exponential change of
coordinate: one more jet than the constant-field transcendence degree gives
an autonomous polynomial. The differential-field construction supplies the
dimension bound and the jet map. -/
theorem autonomous_relation_of_trdeg {E : Type} [Field E] [Algebra ℂ E]
    (d : ℕ) (bound : Algebra.trdeg ℂ E ≤ d) (jet : Fin (d+1) → E) :
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ MvPolynomial.aeval jet P = 0 := by
  classical
  by_contra! h
  have hi : AlgebraicIndependent ℂ jet := algebraicIndependent_iff.mpr fun P hp ↦ by
    by_contra hn
    exact h P hn hp
  have hm := hi.cardinalMk_le_trdeg.trans bound
  simp at hm

end CubicTheta
end Helminen_PakStokes_ThetaControls

section Helminen_PakStokes
/-! Coefficient separation on a common ray, allowing the two half-power parities.
A unit phase permits a tilted ray where the lateral Borel kernels are analytic. -/
namespace CubicTheta
open Real Filter
open scoped Topology

def Leading (a : ℝ → ℂ) (v : ℝ) (z : ℂ) :=
  Tendsto (fun x : ℝ ↦ x^v • a x) atTop (𝓝 z)

private theorem leading_shift {a : ℝ → ℂ} {v : ℝ} {z : ℂ}
    (h : Leading a v z) (d : ℝ) :
    Leading (fun x ↦ x^d • a x) (v-d) z := by
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [smul_smul, ← rpow_add hx, sub_add_cancel]

private theorem leading_add_of_lt {a b : ℝ → ℂ} {v t : ℝ} {z y : ℂ}
    (ha : Leading a v z) (hb : Leading b t y) (hlt : v < t) :
    Leading (fun x ↦ a x + b x) v z := by
  have hp : Tendsto (fun x : ℝ ↦ x^(v-t)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hlt))
  have hz : Tendsto (fun x : ℝ ↦ x^v • b x) atTop (𝓝 0) := by
    have h := hp.smul hb
    rw [zero_smul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [smul_smul, ← rpow_add hx, sub_add_cancel]
  simpa [Leading, smul_add] using ha.add hz

/-- Two ordinary Laplace sums shifted by powers in different classes modulo
the integers cannot cancel their leading terms. -/
theorem parity_leading (a b : ℝ → ℂ) (s t : ℝ)
    (disjoint : ∀ n m : ℕ, (n:ℝ)-s ≠ (m:ℝ)-t)
    (ha : (∀ᶠ x : ℝ in atTop, a x = 0) ∨
      ∃ (n : ℕ) (z : ℂ), z ≠ 0 ∧ Leading a n z)
    (hb : (∀ᶠ x : ℝ in atTop, b x = 0) ∨
      ∃ (m : ℕ) (y : ℂ), y ≠ 0 ∧ Leading b m y) :
    (∀ᶠ x : ℝ in atTop, x^s • a x + x^t • b x = 0) ∨
    (∃ v : ℝ, ∃ z : ℂ, z ≠ 0 ∧ Leading (fun x ↦ x^s • a x + x^t • b x) v z) := by
  rcases ha with ha | ⟨n,z,hz,ha⟩ <;> rcases hb with hb | ⟨m,y,hy,hb⟩
  · left; filter_upwards [ha,hb] with x h1 h2; simp [h1,h2]
  · right
    refine ⟨(m:ℝ)-t,y,hy,(leading_shift hb t).congr' ?_⟩
    filter_upwards [ha] with x h; simp [h]
  · right
    refine ⟨(n:ℝ)-s,z,hz,(leading_shift ha s).congr' ?_⟩
    filter_upwards [hb] with x h; simp [h]
  · right
    rcases lt_or_gt_of_ne (disjoint n m) with h | h
    · exact ⟨_,_,hz,leading_add_of_lt (leading_shift ha s) (leading_shift hb t) h⟩
    · refine ⟨(m:ℝ)-t,y,hy,?_⟩
      simpa only [add_comm] using leading_add_of_lt (leading_shift hb t) (leading_shift ha s) h

theorem parity_dichotomy (a b : ℝ → ℂ) (s t : ℝ)
    (disjoint : ∀ n m : ℕ, (n:ℝ)-s ≠ (m:ℝ)-t)
    (ha : (∀ᶠ x : ℝ in atTop, a x = 0) ∨
      ∃ (n : ℕ) (z : ℂ), z ≠ 0 ∧ Leading a n z)
    (hb : (∀ᶠ x : ℝ in atTop, b x = 0) ∨
      ∃ (m : ℕ) (y : ℂ), y ≠ 0 ∧ Leading b m y) :
    (∀ᶠ x : ℝ in atTop, x^s • a x + x^t • b x = 0) ∨
    Detectable (fun x ↦ x^s • a x + x^t • b x) := by
  apply (parity_leading _ _ _ _ disjoint ha hb).imp_right
  rintro ⟨_,_,hz,hl⟩
  exact detectable_of_leading hz hl

def RayKernel (F : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ F (Set.Ici 0) ∧ ∃ C D : ℝ, 0 ≤ D ∧ ∀ u > 0, ‖F u‖ ≤ C * exp (D*u)

/-- Every kernel needed by a physical background derivative satisfies the
analyticity and growth hypothesis used in coefficient separation. -/
theorem physical_background_moment_kernel (j : ℕ) : RayKernel (Physical.BackgroundInverse.momentKernel j) := by
  obtain ⟨C,hC⟩ := Physical.BackgroundInverse.momentKernel_growth j
  exact ⟨Physical.BackgroundInverse.momentKernel_analytic j,C,1,zero_le_one,by simpa using hC⟩

private theorem kernel_orders {F : ℝ → ℂ} (h : RayKernel F) :
    (∀ᶠ x : ℝ in atTop, raySum F x = 0) ∨
    ∃ (n : ℕ) (z : ℂ), z ≠ 0 ∧ Leading (raySum F) n z := by
  obtain ⟨ha,C,D,hD,hg⟩ := h
  rcases raySum_dichotomy ha hD hg with hz | ⟨n,z,hz,hl⟩
  · exact .inl ((eventually_gt_atTop (0:ℝ)).mono hz)
  · exact .inr ⟨n,z,hz, by simpa [Leading] using hl⟩

/-- End-to-end uniqueness from analytic kernels, an absolutely summable envelope
and zero total. The oscillating factors on a tilted ray need only have unit norm. -/
theorem separate_ray_sums (w : ℕ → ℝ) (hw : StrictMono w) (a : ℕ → ℝ → ℂ)
    (F G : ℕ → ℝ → ℂ) (s t : ℕ → ℝ) (unit : ℕ → ℝ → ℂ)
    (hunit : ∀ i x, ‖unit i x‖ = 1)
    (hF : ∀ i, RayKernel (F i)) (hG : ∀ i, RayKernel (G i))
    (disjoint : ∀ i (n m : ℕ), (n:ℝ)-s i ≠ (m:ℝ)-t i)
    (repr : ∀ i, ∀ᶠ x : ℝ in atTop, a i x = x^(s i) • raySum (F i) x + x^(t i) • raySum (G i) x)
    (b : ℕ → ℝ) (hb : Summable b) (K reserve : ℝ)
    (major : ∀ᶠ x : ℝ in atTop, ∀ i, ‖a i x‖ ≤ b i * exp (w i*reserve) * x^K)
    (zeroSum : ∀ᶠ x : ℝ in atTop,
      HasSum (fun i ↦ exp (-w i*x) • (unit i x * a i x)) 0) :
    ∀ i, ∀ᶠ x : ℝ in atTop, a i x = 0 := by
  have hnorm (i x) : ‖unit i x * a i x‖ = ‖a i x‖ := by rw [norm_mul,hunit,one_mul]
  have hd i := parity_dichotomy _ _ _ _ (disjoint i) (kernel_orders (hF i)) (kernel_orders (hG i))
  have h := separate_actions w hw (fun i x ↦ unit i x * a i x) b hb K reserve
    (by simpa only [hnorm] using major) zeroSum (fun i ↦ by
      rcases hd i with hz | ⟨v,c,hc,hl⟩
      · left; filter_upwards [hz,repr i] with x hx hr; rw [hr,hx,mul_zero]
      · right; refine ⟨v,c,hc,?_⟩
        filter_upwards [hl,repr i] with x hx hr; rwa [hnorm,hr])
  intro i
  filter_upwards [h i] with x hx
  apply norm_eq_zero.mp
  rw [← hnorm, hx, norm_zero]

/-- Regroup a zero polynomial expansion directly from its ungrouped terms.
The budget, the grouped majorant, and the grouped zero identity are derived. -/
theorem separate_wave_products {ι : Type*} (a : WaveExpansion ι)
    (g : ι → ℕ) (r : ℕ → ℂ) (hr : ∀ i, a.rate i = r (g i))
    (order : StrictMono (fun i ↦ (r i).re))
    (zero : ∀ᶠ x in atTop, a.value x = 0)
    (F G : ℕ → ℝ → ℂ) (s t : ℕ → ℝ)
    (hF : ∀ i, RayKernel (F i)) (hG : ∀ i, RayKernel (G i))
    (disjoint : ∀ i (n m : ℕ), (n:ℝ)-s i ≠ (m:ℝ)-t i)
    (repr : ∀ i, ∀ᶠ x : ℝ in atTop, a.groupAmplitude g i x =
      x^(s i) • raySum (F i) x + x^(t i) • raySum (G i) x) :
    ∀ i, ∀ᶠ x : ℝ in atTop, a.groupAmplitude g i x = 0 := by
  let phase (i : ℕ) (x : ℝ) := Complex.exp (↑(-(r i).im*x)*Complex.I)
  have unit (i x) : ‖phase i x‖ = 1 := by simp [phase,Complex.norm_exp]
  apply separate_ray_sums _ order _ F G s t phase unit hF hG disjoint repr
    (a.groupBudget g) (a.grouped_budget g) a.loss 1
  · simpa using a.grouped_bound g r hr
  filter_upwards [a.grouped_hasSum g r hr,zero] with x h hz
  rw [hz] at h
  apply h.congr_fun
  intro i
  symm
  change Complex.exp (-r i*x)*_ = (↑(Real.exp (-(r i).re*x)):ℂ) * (phase i x * _)
  unfold phase
  rw [Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  congr 2
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Kernel version of physical-axis separation. Frequencies may have equal real
decay. Only their imaginary parts within each cluster must be distinct. -/
theorem separate_physical_ray_sums {ι : Type*} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (a : WaveExpansion ι) (g : ι → Σ n, κ n) (w : ℕ → ℝ) (b : ∀ n, κ n → ℝ)
    (hr : ∀ i, a.rate i = ⟨w (g i).1,-b (g i).1 (g i).2⟩)
    (order : StrictMono w) (apart : ∀ n, Function.Injective (b n))
    (zero : ∀ᶠ x : ℝ in atTop, a.value x = 0)
    (F G : (Σ n, κ n) → ℝ → ℂ) (s t : (Σ n, κ n) → ℝ)
    (hF : ∀ k, RayKernel (F k)) (hG : ∀ k, RayKernel (G k))
    (disjoint : ∀ k (n m : ℕ), (n:ℝ)-s k ≠ (m:ℝ)-t k)
    (repr : ∀ k, ∀ᶠ x : ℝ in atTop, a.groupAmplitude g k x =
      x^(s k) • raySum (F k) x + x^(t k) • raySum (G k) x) :
    ∀ n (j : κ n), ∀ᶠ x : ℝ in atTop, a.groupAmplitude g ⟨n,j⟩ x = 0 := by
  apply separate_physical_products a g w b hr order apart zero
  intro k
  rcases parity_leading _ _ _ _ (disjoint k) (kernel_orders (hF k)) (kernel_orders (hG k))
    with hz | ⟨v,z,hn,hl⟩
  · left; filter_upwards [repr k,hz] with x hx hh; exact hx.trans hh
  · right; refine ⟨v,z,hn,hl.congr' ?_⟩
    filter_upwards [repr k] with x hx; rw [hx]

/-- Start with an identity in derivatives of the actual cube residual.
The real-rate ordering, finite clusters, absolute regrouping and zero total
are derived from the expression. Its two analytic kernel representations
per full complex action remain hypotheses. -/
theorem separate_cube_residual_identity (e : Physical.JetExpression)
    (zero : ∀ᶠ x : ℝ in atTop, e.eval x = 0)
    (F G : (Σ n, e.Frequency n) → ℝ → ℂ) (s t : (Σ n, e.Frequency n) → ℝ)
    (hF : ∀ k, RayKernel (F k)) (hG : ∀ k, RayKernel (G k))
    (disjoint : ∀ k (n m : ℕ), (n:ℝ)-s k ≠ (m:ℝ)-t k)
    (repr : ∀ k, ∀ᶠ x : ℝ in atTop, e.expansion.groupAmplitude e.group k x =
      x^(s k) • raySum (F k) x + x^(t k) • raySum (G k) x) :
    ∀ n (j : e.Frequency n), ∀ᶠ x : ℝ in atTop, e.expansion.groupAmplitude e.group ⟨n,j⟩ x = 0 := by
  apply separate_physical_ray_sums e.expansion e.group e.decay (fun _ j ↦ j.val)
    e.group_rate e.decay_strictMono (fun _ ↦ Subtype.val_injective) _ F G s t hF hG disjoint repr
  filter_upwards [e.expansion_value,zero] with x he hz
  exact he.trans hz

/-- Positive-temperature cube series with only the explicit endpoint and
gamma pole removed. All background derivatives are inserted as bounded
zero-action coefficients before the physical products are expanded. -/
theorem separate_regular_cube_identity (e : Physical.JetExpression)
    (zero : ∀ᶠ x : ℝ in atTop, e.evalRegular x = 0)
    (F G : (Σ n, e.withBackground.Frequency n) → ℝ → ℂ) (s t : (Σ n, e.withBackground.Frequency n) → ℝ)
    (hF : ∀ k, RayKernel (F k)) (hG : ∀ k, RayKernel (G k))
    (disjoint : ∀ k (n m : ℕ), (n:ℝ)-s k ≠ (m:ℝ)-t k)
    (repr : ∀ k, ∀ᶠ x : ℝ in atTop, e.withBackground.expansion.groupAmplitude e.withBackground.group k x =
      x^(s k) • raySum (F k) x + x^(t k) • raySum (G k) x) :
    ∀ n (j : e.withBackground.Frequency n), ∀ᶠ x : ℝ in atTop, e.withBackground.expansion.groupAmplitude e.withBackground.group ⟨n,j⟩ x = 0 := by
  apply separate_cube_residual_identity e.withBackground _ F G s t hF hG disjoint repr
  filter_upwards [e.withBackground_eval,zero] with x he hz
  exact he.trans hz

/-- All grouped representations follow from the coefficient leaves.
For a constant-coefficient differential polynomial these leaves are automatic. -/
theorem separate_admissible_regular_cube (e : Physical.JetExpression) (h : e.Admissible)
    (zero : ∀ᶠ x : ℝ in atTop, e.evalRegular x = 0) :
    ∀ n (j : e.withBackground.Frequency n), ∀ᶠ x : ℝ in atTop,
      e.withBackground.expansion.groupAmplitude e.withBackground.group ⟨n,j⟩ x = 0 := by
  choose F G s t hf hg apart repr using fun k ↦
    (Physical.JetExpression.group_parities (Physical.JetExpression.admissible_background h) k).kernels
  have weaken {K} (hk : RayDensity K) : RayKernel K := by
    obtain ⟨C,D,_,hD,he⟩ := hk.2
    exact ⟨hk.1,C,D,hD,fun u hu ↦ he u hu.le⟩
  exact separate_regular_cube_identity e zero F G s t (fun k ↦ weaken (hf k))
    (fun k ↦ weaken (hg k)) apart repr

namespace Physical.JetExpression
/-- Evaluate the expression on arbitrary jet values. This distinguishes a
symbolic representation of a polynomial from equality on one solution. -/
def onJets (x : ℝ) (v : ℕ → ℂ) : JetExpression → ℂ
  | .coeff a => a.value x
  | .jet j => v j
  | .add a b => onJets x v a + onJets x v b
  | .mul a b => onJets x v a * onJets x v b

theorem on_regular (e : JetExpression) (x : ℝ) :
    e.onJets x (fun j ↦ iteratedDeriv j regularCube x) = e.evalRegular x := by
  induction e with
  | coeff | jet => rfl
  | add a b ha hb | mul a b ha hb => simp [onJets,evalRegular,ha,hb]

theorem represent_polynomial {J : ℕ} (P : MvPolynomial (Fin J) ℂ) :
    ∃ e : JetExpression, e.Admissible ∧ ∀ x v, e.onJets x v = MvPolynomial.eval (fun i : Fin J ↦ v i) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    let a : RayCoefficient := ⟨fun _ ↦ c,‖c‖,0,norm_nonneg _,by simp⟩
    exact ⟨.coeff a,TwoParities.of_integer (PowerClass.const c),by simp [onJets,a]⟩
  | add P Q hP hQ =>
    obtain ⟨e,he,hp⟩ := hP; obtain ⟨f,hf,hq⟩ := hQ
    exact ⟨.add e f,⟨he,hf⟩,by simp [onJets,hp,hq]⟩
  | mul_X P i hP =>
    obtain ⟨e,he,hp⟩ := hP
    exact ⟨.mul e (.jet i),⟨he,trivial⟩,by simp [onJets,hp]⟩
end Physical.JetExpression

/-- A polynomial identity in actual derivatives gives zero at every action
of a symbolically faithful expansion. No summability or kernel data are inputs. -/
theorem separate_regular_cube_polynomial {J : ℕ} (P : MvPolynomial (Fin J) ℂ)
    (zero : ∀ᶠ x : ℝ in atTop, MvPolynomial.eval
      (fun i : Fin J ↦ iteratedDeriv i.val Physical.regularCube x) P = 0) :
    ∃ e : Physical.JetExpression, (∀ x v, e.onJets x v = MvPolynomial.eval (fun i : Fin J ↦ v i) P) ∧
      ∀ n (j : e.withBackground.Frequency n), ∀ᶠ x : ℝ in atTop,
        e.withBackground.expansion.groupAmplitude e.withBackground.group ⟨n,j⟩ x = 0 := by
  obtain ⟨e,he,repr⟩ := Physical.JetExpression.represent_polynomial P
  refine ⟨e,repr,separate_admissible_regular_cube e he ?_⟩
  filter_upwards [zero] with x h
  rwa [← e.on_regular,repr]

/-- The positive-ray regularized cube series has no nonzero autonomous
polynomial relation among any finite number of its actual derivatives. -/
theorem regular_cube_no_autonomous_ade {J : ℕ} (P : MvPolynomial (Fin J) ℂ)
    (zero : ∀ᶠ x : ℝ in atTop, MvPolynomial.eval
      (fun i : Fin J ↦ iteratedDeriv i.val Physical.regularCube x) P = 0) : P = 0 := by
  let f (i : Fin J) := Physical.markedJet i.val
  have encode (Q : MvPolynomial (Fin J) ℂ) : ∃ e : Physical.JetExpression,
      e.Admissible ∧ (∀ x v, e.onJets x v = MvPolynomial.eval (fun i : Fin J ↦ v i) Q) ∧
      e.withBackground.marked = MvPolynomial.aeval f Q := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      let a : Physical.RayCoefficient := ⟨fun _ ↦ c,‖c‖,0,norm_nonneg _,by simp⟩
      refine ⟨.coeff a,TwoParities.of_integer (PowerClass.const c),by simp [Physical.JetExpression.onJets,a],?_⟩
      change (Physical.JetExpression.coeff a).marked = _
      rw [Physical.JetExpression.marked_coeff,MvPolynomial.aeval_C,MvPowerSeries.algebraMap_apply]; rfl
    | add A B ha hb =>
      obtain ⟨a,ha,ea,ma⟩ := ha; obtain ⟨b,hb,eb,mb⟩ := hb
      refine ⟨.add a b,⟨ha,hb⟩,by simp [Physical.JetExpression.onJets,ea,eb],?_⟩
      simp [Physical.JetExpression.withBackground,Physical.JetExpression.marked_add,ma,mb]
    | mul_X A i ha =>
      obtain ⟨a,ha,ea,ma⟩ := ha
      refine ⟨.mul a (.jet i),⟨ha,trivial⟩,by simp [Physical.JetExpression.onJets,ea],?_⟩
      change (a.withBackground.mul (Physical.JetExpression.jet i).withBackground).marked = _
      rw [Physical.JetExpression.marked_mul,ma,map_mul,MvPolynomial.aeval_X]; rfl
  obtain ⟨e,he,repr,marked⟩ := encode P
  have z := separate_admissible_regular_cube e he (by
    filter_upwards [zero] with x hx; rwa [← e.on_regular,repr])
  exact algebraicIndependent_iff.mp (Physical.independent_marked_jets J) P
    (marked.symm.trans (e.withBackground.marked_zero z))

/-- Pak's Conjecture 2.6 in the formal power series ring over ℂ.
Coordinate zero is X. Coordinate j+1 is the jth ordinary formal derivative
of the series with coefficient one at the nonnegative cubes and zero elsewhere.
Injectivity excludes coefficients rational in X after clearing denominators. -/
theorem pak_conjecture_2_6 : AlgebraicIndependent ℂ Nome.coordinates := by
  apply algebraicIndependent_iff.mpr
  intro Q zero
  by_contra nonzero
  obtain ⟨_,P,hP,hz⟩ := Nome.pak_formal_transfer Q nonzero zero
  exact hP (regular_cube_no_autonomous_ade P hz)

/-- Once infinitely many isolated waves have been obtained, the normalized
linearized identities force the characteristic polynomial to be zero. -/
theorem characteristic_zero {ι : Type*} (w : ι → ℂ) (hinf : (Set.range w).Infinite)
    (P : Polynomial ℂ) (J : Finset ℕ) (hs : P.support ⊆ J) (c : ℕ → ℝ → ℂ) (jet : ι → ℕ → ℝ → ℂ)
    (hc : ∀ j ∈ J, Tendsto (c j) atTop (𝓝 (P.coeff j)))
    (hj : ∀ p j, Tendsto (jet p j) atTop (𝓝 (w p ^ j)))
    (hzero : ∀ p, ∀ᶠ x : ℝ in atTop, ∑ j ∈ J, c j x * jet p j x = 0) : P = 0 := by
  apply P.eq_zero_of_infinite_isRoot
  apply hinf.mono
  rintro _ ⟨p,rfl⟩
  have hlim := tendsto_finsetSum J (fun j hj' ↦ (hc j hj').mul (hj p j))
  have hz : Tendsto (fun x : ℝ ↦ ∑ j ∈ J, c j x * jet p j x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hzero p).mono fun _ h ↦ h.symm)
  have he := tendsto_nhds_unique hlim hz
  change P.eval (w p) = 0
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (Finset.sum_subset hs ?_).trans he
  intro j _ hn
  simp [Polynomial.notMem_support_iff.mp hn]

end CubicTheta
end Helminen_PakStokes

open scoped PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252570.main) := by
  rintro ⟨r, P, hP, hz⟩
  let e : Option (Fin (r + 1)) → ℕ
    | none => 0
    | some i => i.val + 1
  have he : Function.Injective e := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · change 0 = b.val + 1 at hab
      omega
    · change a.val + 1 = 0 at hab
      omega
    · exact congrArg some (Fin.ext (Nat.add_right_cancel hab))
  have hcomp : CubicTheta.Nome.coordinates ∘ e = OMA.S_mo_252570.differentialVariable r := by
    funext a
    cases a <;> rfl
  apply hP
  apply MvPolynomial.rename_injective e he
  rw [map_zero]
  apply algebraicIndependent_iff.mp CubicTheta.pak_conjecture_2_6
  change MvPolynomial.eval₂ (algebraMap ℂ (PowerSeries ℂ)) CubicTheta.Nome.coordinates
    (MvPolynomial.rename e P) = 0
  have hC : algebraMap ℂ (PowerSeries ℂ) = PowerSeries.C :=
    RingHom.ext fun a ↦ by simp
  rwa [MvPolynomial.eval₂_rename, hcomp, hC]
