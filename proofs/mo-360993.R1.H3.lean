import OMAReductions.R_mo_360993_R1

section
namespace Mo360993Small

def P (w v : ℝ) := (4430+v*(4750+v*(3000+v*(-1250)))) + w*(18540+v*(13500+v*(-4500))) + w^2*(23040) + w^3*(7680)
def Q (w v : ℝ) := (-1155+v*(-1395+v*(-975+v*(-1750+v*(625))))) + w*(-6740+v*(-7860+v*(-6200+v*(4500)))) + w^2*(-12640+v*(-8160+v*(10400))) + w^3*(-7680+v*(7680))

def seriesNum (v : ℝ) :=
  210*(v-1)*(v+1)^6 + 70*(v-1)^3*(v+1)^4 +
  42*(v-1)^5*(v+1)^2 + 30*(v-1)^7

def lowNum (w v : ℝ) := 105*(v+1)^7 * P w v + seriesNum v * Q w v
def highNum (w v : ℝ) := 2*v*lowNum w v + 105*(v-1)^9 * Q w v




end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology





def poly2 (a v L : ℝ) := (2 : ℝ)*a^1*v^1 + (-2 : ℝ)*a^1*v^1*L + (2 : ℝ)*a^1*v^2*L + (1 : ℝ)*a^2*v^1*L + (-3 : ℝ)*a^2*v^2*L + (1 : ℝ)*a^2*v^3*L


def poly3 (a v L : ℝ) := (6 : ℝ)*a^1*v^1 + (-6 : ℝ)*a^1*v^1*L + (6 : ℝ)*a^1*v^2*L + (5 : ℝ)*a^2*v^1*L + (-15 : ℝ)*a^2*v^2*L + (5 : ℝ)*a^2*v^3*L + (-1 : ℝ)*a^3*v^1 + (-1 : ℝ)*a^3*v^1*L + (3 : ℝ)*a^3*v^2 + (7 : ℝ)*a^3*v^2*L + (-1 : ℝ)*a^3*v^3 + (-6 : ℝ)*a^3*v^3*L + (1 : ℝ)*a^3*v^4*L










end Mo360993Small

open Real Set Filter MeasureTheory
open scoped Topology
namespace Mo360993Small








noncomputable def compactP (t x : ℝ) := (t^4-6*t^2*x^2+8*t*x^3-3*x^4)/12
noncomputable def compactD (t x : ℝ) := (4*t^3-12*t*x^2+8*x^3)/12






end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory






end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology ENNReal









end Mo360993Small

end

section
section
/-
The Bernstein-Widder representation below is adapted from work of the Tau Ceti contributors,
Copyright (c) 2026. Source revision afb1aacb3632d3236eee756ea1683290c07270a3:
https://github.com/TauCetiProject/TauCeti/tree/afb1aacb3632d3236eee756ea1683290c07270a3
This version collects the required results in one compilation unit and ports them to the
project's pinned Mathlib. The copula comparison follows those results. The license for the
Tau Ceti portions follows.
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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

/- TauCeti.Analysis.Calculus.IteratedDerivWithin -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



/-!
# Generic lemmas for iterated derivatives within sets

This file records calculus lemmas about `iteratedDerivWithin` that are independent of any
completely-monotone or Bernstein-function structure.

## Main declarations

* `TauCeti.ContDiffOn.hasDerivAt_iteratedDerivWithin`: differentiability of an
  `iteratedDerivWithin` on a neighbourhood inside a unique-differentiability set.
For the plain fundamental-theorem identity on a compact interval use Mathlib's
`intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc` together with
`iteratedDerivWithin_one`.
-/


open Set Filter
open scoped ContDiff Topology

namespace TauCeti


end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Basic -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







/-!
# Completely monotone functions

A function `f : ℝ → ℝ` is *completely monotone* if it is smooth on the closed half-line
`[0, ∞)` and its iterated derivatives there alternate in sign:
`(-1)ⁿ f⁽ⁿ⁾(t) ≥ 0` for every `n` and every `t ≥ 0`. Equivalently `f` is nonnegative,
nonincreasing, convex, and so on through every order. Bernstein's theorem identifies the
completely monotone functions on the *open* half-line `(0, ∞)` with the Laplace transforms of
positive measures on `[0, ∞)`. Demanding smoothness up to the boundary point `0`, as we do
here, is a genuine strengthening: it carves out the subclass whose representing measure has
every moment finite. (It thereby excludes some Laplace transforms of finite measures, such as
`t ↦ ∫₀^∞ e^{-x t} (1 + x)⁻² dx`, which is finite at `0` yet has `f'(0⁺) = -∞`.) The
prototypes `t ↦ e^{-x t}` (`x ≥ 0`) are the extreme rays out of which Bernstein's theorem
builds the general member.

The smoothness clause is essential and is not folded into the sign condition: an iterated
derivative defaults to a junk value where the function fails to be differentiable, so
without it a badly behaved `f` could satisfy `0 ≤ 0` vacuously. We phrase the sign condition
through `iteratedDerivWithin _ (Set.Ici 0)`, the derivative *within* the closed half-line,
which is the object that pairs cleanly with `ContDiffOn` (in particular at the boundary
point `0`); on the open half-line it agrees with the ordinary iterated derivative.

## Main declarations

* `TauCeti.IsCompletelyMonotone`: the predicate that `f` is smooth and sign-alternating on
  `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.congr`: complete monotonicity only depends on the values of the
  function on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.nonneg`, `TauCeti.IsCompletelyMonotone.derivWithin_nonpos`,
  `TauCeti.IsCompletelyMonotone.antitoneOn`: a completely monotone function is nonnegative
  and nonincreasing on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIci.exists_nonneg_tendsto_atTop`,
  `TauCeti.IsCompletelyMonotoneOnIci.le_of_tendsto_atTop`: order-limit consequences of
  nonnegativity and monotonicity on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_iteratedDeriv_nonneg`: on the open half-line,
  the sign condition also holds for ordinary iterated derivatives.
* `TauCeti.IsCompletelyMonotone.add`, `TauCeti.IsCompletelyMonotone.sum`,
  `TauCeti.IsCompletelyMonotone.smul`: closure under addition, finite sums, and nonnegative
  scalar multiples.
* `TauCeti.IsCompletelyMonotoneOnIoi`: the open-half-line analogue, using ordinary iterated
  derivatives on `(0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIci`: the closed-half-line predicate used by the
  finite-measure Hausdorff--Bernstein--Widder theorem: continuity on `[0, ∞)` plus complete
  monotonicity on `(0, ∞)`.
* `TauCeti.isCompletelyMonotone_const`: a nonnegative constant is completely monotone.
* `TauCeti.isCompletelyMonotone_exp_neg_mul`: the building block `t ↦ e^{-x t}` for `x ≥ 0`.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012).
-/


open Set Filter
open scoped ContDiff Topology

namespace TauCeti

/-- A function `f : ℝ → ℝ` is **completely monotone** if it is `C^∞` on the closed half-line
`[0, ∞)` and its iterated derivatives within `[0, ∞)` alternate in sign:
`0 ≤ (-1)ⁿ f⁽ⁿ⁾(t)` for every `n` and every `t ≥ 0`. The smoothness clause prevents the sign
condition from being satisfied vacuously by a junk iterated derivative. -/
def IsCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ici 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t

/-- `IsCompletelyMonotone f` unfolds to its defining conjunction: `f` is `C^∞` on `[0, ∞)`
and its iterated derivatives within `[0, ∞)` alternate in sign. -/
lemma isCompletelyMonotone_iff {f : ℝ → ℝ} :
    IsCompletelyMonotone f ↔
      ContDiffOn ℝ ∞ f (Ici 0) ∧
        ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t :=
  Iff.rfl

/-- Completely monotone functions are exactly absolutely monotone functions after reflecting the
closed half-line through zero. -/
lemma isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg {f : ℝ → ℝ} :
    IsCompletelyMonotone f ↔ AbsolutelyMonotoneOn (fun u => f (-u)) (Iic 0) := by
  rw [isCompletelyMonotone_iff,
    AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Iic 0)]
  constructor
  -- Reflect smoothness and the alternating-sign condition from `[0, ∞)` to `(-∞, 0]`.
  · rintro ⟨hcont, hsign⟩
    refine ⟨?_, fun n u hu => ?_⟩
    · have hpre : ((-ContinuousLinearMap.id ℝ ℝ) ⁻¹' Ici 0) = Iic 0 := by
        ext x
        simp
      rw [← hpre]
      simpa [Function.comp_def] using
        hcont.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
    · rw [iteratedDerivWithin_comp_neg (n := n) (f := f) (s := Iic 0) u]
      have hset : (-Iic (0 : ℝ) : Set ℝ) = Ici 0 := by
        ext x
        simp
      rw [hset]
      simpa [smul_eq_mul] using hsign n (-u) (neg_nonneg.mpr hu)
  -- Reflect the absolutely-monotone data back to the original closed half-line.
  · rintro ⟨hcont, hsign⟩
    refine ⟨?_, fun n t ht => ?_⟩
    · have hpre : ((-ContinuousLinearMap.id ℝ ℝ) ⁻¹' Iic 0) = Ici 0 := by
        ext x
        simp
      rw [← hpre]
      simpa [Function.comp_def] using
        hcont.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
    · have hsign' := hsign n (-t) (mem_Iic.mpr (neg_nonpos.mpr ht))
      rw [iteratedDerivWithin_comp_neg (n := n) (f := f) (s := Iic 0) (-t)] at hsign'
      have hset : (-Iic (0 : ℝ) : Set ℝ) = Ici 0 := by
        ext x
        simp
      rw [hset] at hsign'
      simpa [smul_eq_mul] using hsign'

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}

/-- A completely monotone function is `C^∞` on `[0, ∞)`. -/
lemma contDiffOn (hf : IsCompletelyMonotone f) : ContDiffOn ℝ ∞ f (Ici 0) := hf.1

/-- The sign-alternation property of the iterated derivatives of a completely monotone
function: `0 ≤ (-1)ⁿ f⁽ⁿ⁾(t)` for every `n` and every `t ≥ 0`. -/
lemma neg_one_pow_mul_iteratedDerivWithin_nonneg (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t := hf.2 n t ht

/-- On the open half-line, the completely monotone sign condition can be read using ordinary
iterated derivatives instead of derivatives within `[0, ∞)`. -/
lemma neg_one_pow_mul_iteratedDeriv_nonneg (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ (-1) ^ n * iteratedDeriv n f t := by
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioi.mem_nhds ht) Ioi_subset_Ici_self
  have hcont : ContDiffAt ℝ (n : WithTop ℕ∞) f t :=
    (hf.contDiffOn.contDiffAt hnhds).of_le (by exact_mod_cast le_top)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcont
    (mem_Ici.mpr ht.le)]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_nonneg n ht.le





end IsCompletelyMonotone

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}


/-- Completely monotone functions are closed under addition. -/
lemma add (hf : IsCompletelyMonotone f) (hg : IsCompletelyMonotone g) :
    IsCompletelyMonotone (f + g) := by
  rw [isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg]
  convert (isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg.mp hf).add
    (isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg.mp hg) using 1
  ext u
  simp [Pi.add_apply]

end IsCompletelyMonotone


/-- Complete monotonicity on the open half-line `(0, ∞)`: the function is `C^∞` there and its
ordinary iterated derivatives alternate in sign. This is the version used for derivatives of
Bernstein functions, whose right derivatives need not be finite at `0`. -/
def IsCompletelyMonotoneOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1) ^ n * iteratedDeriv n f t

namespace IsCompletelyMonotoneOnIoi

variable {f g : ℝ → ℝ}

/-- A completely monotone function on `(0, ∞)` is smooth there. -/
lemma contDiffOn (hf : IsCompletelyMonotoneOnIoi f) : ContDiffOn ℝ ∞ f (Ioi 0) := hf.1

/-- The sign-alternation property on `(0, ∞)`. -/
lemma neg_one_pow_mul_iteratedDeriv_nonneg (hf : IsCompletelyMonotoneOnIoi f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ (-1) ^ n * iteratedDeriv n f t := hf.2 n t ht





/-- Complete monotonicity on `(0, ∞)` is closed under addition. -/
lemma add (hf : IsCompletelyMonotoneOnIoi f) (hg : IsCompletelyMonotoneOnIoi g) :
    IsCompletelyMonotoneOnIoi (f + g) := by
  refine ⟨hf.contDiffOn.add hg.contDiffOn, fun n t ht => ?_⟩
  rw [iteratedDeriv_add
    ((hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast le_top))
    ((hg.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast le_top))]
  simpa [mul_add] using add_nonneg (hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht)
    (hg.neg_one_pow_mul_iteratedDeriv_nonneg n ht)

/-- The closed-half-line Tau Ceti predicate restricts to complete monotonicity on `(0, ∞)`. -/
lemma _root_.TauCeti.IsCompletelyMonotone.isCompletelyMonotoneOnIoi
    (hf : IsCompletelyMonotone f) : IsCompletelyMonotoneOnIoi f :=
  ⟨hf.contDiffOn.mono Ioi_subset_Ici_self,
    fun n _ ht => hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht⟩


end IsCompletelyMonotoneOnIoi

/-! ## Closed-half-line complete monotonicity -/

/-- Roadmap-level complete monotonicity on the closed half-line.

This is the classical finite-measure hypothesis: the function is continuous on `[0, ∞)` and
completely monotone on the open half-line `(0, ∞)`. It is weaker at the endpoint than the existing
`IsCompletelyMonotone`, which requires all derivatives within `[0, ∞)` to exist at `0`. -/
def IsCompletelyMonotoneOnIci (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ IsCompletelyMonotoneOnIoi f

namespace IsCompletelyMonotoneOnIci

variable {f g : ℝ → ℝ}

/-- A closed-half-line completely monotone function is continuous on `[0, ∞)`. -/
lemma continuousOn (hf : IsCompletelyMonotoneOnIci f) : ContinuousOn f (Ici 0) := hf.1

/-- A closed-half-line completely monotone function is completely monotone on `(0, ∞)`. -/
lemma isCompletelyMonotoneOnIoi (hf : IsCompletelyMonotoneOnIci f) :
    IsCompletelyMonotoneOnIoi f := hf.2


/-- Closed-half-line complete monotonicity is closed under addition. -/
lemma add (hf : IsCompletelyMonotoneOnIci f) (hg : IsCompletelyMonotoneOnIci g) :
    IsCompletelyMonotoneOnIci (f + g) :=
  ⟨hf.continuousOn.add hg.continuousOn,
    hf.isCompletelyMonotoneOnIoi.add hg.isCompletelyMonotoneOnIoi⟩









end IsCompletelyMonotoneOnIci




namespace IsCompletelyMonotoneOnIci

variable {f : ℝ → ℝ}



end IsCompletelyMonotoneOnIci

namespace IsCompletelyMonotone

variable {f : ℝ → ℝ}


end IsCompletelyMonotone

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



/-!
# The Laplace kernel on `ℝ≥0`

The exponential kernel `p ↦ e^{-xp}` of the Laplace transform on `ℝ≥0`, as a plain function
and as a bundled bounded continuous function, together with its basic bounds and its
integrability against finite measures. This lightweight module is shared by the Chafaï
approximating-measure machinery and the Laplace-representation theory, which otherwise do not
depend on each other.

## Main declarations

* `TauCeti.laplaceKernelBoundedContinuous`: the kernel as a bounded continuous function.
* `TauCeti.integrable_exp_neg_mul`: the kernel is integrable against any finite measure.
-/


open MeasureTheory
open scoped BoundedContinuousFunction NNReal

namespace TauCeti

/-- The Laplace kernel `p ↦ e^{-tp}` is continuous in the coordinate variable. -/
lemma continuous_exp_neg_mul (t : ℝ) :
    Continuous fun x : ℝ≥0 => Real.exp (-(t * (x : ℝ))) := by
  fun_prop

/-- For `0 ≤ x` the Laplace kernel is bounded by `1` on `ℝ≥0`. -/
lemma exp_neg_mul_le_one {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    Real.exp (-(x * (p : ℝ))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hx p.coe_nonneg)

/-- The Laplace kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed nonnegative `x`. -/
noncomputable def laplaceKernelBoundedContinuous {x : ℝ} (hx : 0 ≤ x) : ℝ≥0 →ᵇ ℝ where
  toFun := fun p => Real.exp (-(x * (p : ℝ)))
  continuous_toFun := continuous_exp_neg_mul x
  map_bounded' :=
    ⟨1, fun p q => by
      rw [Real.dist_eq]
      have hp0 : 0 < Real.exp (-(x * (p : ℝ))) := Real.exp_pos _
      have hp1 := exp_neg_mul_le_one hx p
      have hq0 : 0 < Real.exp (-(x * (q : ℝ))) := Real.exp_pos _
      have hq1 := exp_neg_mul_le_one hx q
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- The bundled Laplace kernel evaluates to the usual exponential kernel on `ℝ≥0`. -/
@[simp]
lemma laplaceKernelBoundedContinuous_apply {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    laplaceKernelBoundedContinuous hx p = Real.exp (-(x * (p : ℝ))) := by
  rw [laplaceKernelBoundedContinuous]; rfl

/-- **The Laplace kernel is integrable against a finite measure.** For `0 ≤ x` the kernel
`p ↦ e^{-xp}` is bounded and continuous on `ℝ≥0`, hence integrable against any finite measure. -/
lemma integrable_exp_neg_mul (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun p : ℝ≥0 => Real.exp (-(x * (p : ℝ)))) μ := by
  have h := (laplaceKernelBoundedContinuous hx).integrable μ
  rwa [funext (laplaceKernelBoundedContinuous_apply hx)] at h

end TauCeti
end

/- TauCeti.Probability.Moments.Determinacy -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/





/-!
# Moment determinacy of finite measures with finite exponential moments

A finite measure on `ℝ` whose exponential moments are finite in a neighbourhood of the origin is
determined by its sequence of polynomial moments `∫ xⁿ dμ`.  This is the analytic engine behind the
completeness step (**B1**) of the `OrthogonalL2Bases` roadmap
(`TauCetiRoadmap/OrthogonalL2Bases/README.md`, *Part B1 — Completeness toolkit (moment
determinacy)*): the roadmap's `ae_eq_zero_of_forall_moment_eq_zero`-style lemmas rest on the fact
that "vanishing moments" pins a distribution down, which for finite measures is exactly the
determinacy result proved here.

The mechanism is the one the roadmap describes — the (complex) moment-generating function is
analytic on a strip around the imaginary axis, and its Taylor coefficients at `0` are the moments,
so matching moments force the two functions to agree, hence the characteristic functions agree and
the measures coincide.  The proof stays inside Mathlib's `ProbabilityTheory.complexMGF` /
`MeasureTheory.charFun` API:

* `ProbabilityTheory.analyticAt_complexMGF` and `analyticOnNhd_complexMGF` supply the analyticity
  on the strip `{z | z.re ∈ interior (integrableExpSet id μ)}`;
* `ProbabilityTheory.iteratedDeriv_complexMGF` identifies the `n`-th derivative at `0` with the
  `n`-th complex moment;
* the identity principle (`analyticOrderAt_eq_top`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) propagates equality from `0` to the whole
  strip, in particular to the imaginary axis;
* `ProbabilityTheory.complexMGF_id_mul_I` turns the imaginary-axis values into `charFun`, and
  `MeasureTheory.Measure.ext_of_charFun` concludes.

The strip-propagation core of `charFun_eq_of_forall_integral_pow_eq` adapts Mathlib's
`ProbabilityTheory.eqOn_complexMGF_of_mgf'` (`Mathlib/Probability/Moments/ComplexMGF.lean`): it
reuses the same analyticity strip and the same
`convex_integrableExpSet.interior.…linear_preimage Complex.reLm |>.isPreconnected`
identity-principle idiom.  That file's `## TODO` note ("once we know that equal `mgf` implies equal
distributions …")
records the determinacy fact as an open gap in Mathlib; the results here complete it for finite
measures via the polynomial-moment route.

## Main declarations

* `TauCeti.charFun_eq_of_forall_integral_pow_eq`: matching moments (and finite exponential moments
  near `0`) give equal characteristic functions.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq`: matching moments determine a finite measure on
  `ℝ`.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp`: the same conclusion from
  the roadmap's exponential-moment hypothesis `∃ a > 0, Integrable (fun x => exp (a * |x|)) μ`,
  which already puts `0` in the interior of the integrability strip.  This is the form the
  completeness argument consumes: the hypothesis holds for Gaussian decay and automatically for
  compactly supported measures.
-/


namespace TauCeti

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

variable {μ ν : Measure ℝ}

end TauCeti
end

/- TauCeti.Probability.Moments.LaplaceDeterminacy -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# A finite measure on `ℝ≥0` is determined by its Laplace transform

## Main results

* `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` — the sharp form: the transform's
  values at the natural numbers already determine the measure.
* `TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq` — the convenience form, hypothesis at
  every nonnegative real.

## Implementation

The substitution `y = e^{-x}` converts the Laplace transform into a moment sequence: at a natural
argument `n`, `∫ e^{-n x} dμ = ∫ yⁿ d(μ.map (x ↦ e^{-x}))`. So matching Laplace transforms give
pushforwards with matching moments, and the pushforwards are moment-determinate because they are
carried by `(0, 1]` — bounded support makes the exponential-moment hypothesis of
`Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp` automatic. Finally `x ↦ e^{-x}` is
injective and measurable between standard Borel spaces, hence a measurable embedding by
Lusin–Souslin, and `MeasurableEmbedding.map_injective` recovers `μ = ν` from the equal pushforwards.

Only the transform's values at *natural* arguments are used, which is why the primary statement
quantifies over `ℕ`; the real-argument form is a one-line corollary for callers that have it.

This is the uniqueness half of the Bernstein milestone in
`TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B. The existence half is a separate,
independent development, and the two are combined in the Hausdorff--Bernstein--Widder theorem
(`TauCeti.hausdorff_bernstein_widder_existsUnique` in
`Analysis/CompletelyMonotone/Bernstein/HausdorffBernsteinWidder.lean`).
Nothing here mentions complete monotonicity — the statement is about two arbitrary
finite measures — which is why it lives beside the other determinacy results rather than under
`Analysis/CompletelyMonotone/`.
-/



open MeasureTheory Set Filter
open scoped NNReal

namespace TauCeti

/-- The substitution `x ↦ e^{-x}`, which turns Laplace transforms into moments. -/
private def expNeg (x : ℝ≥0) : ℝ := Real.exp (-(x : ℝ))

@[simp]
private theorem expNeg_apply (x : ℝ≥0) : expNeg x = Real.exp (-(x : ℝ)) := rfl

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Laplace.Representation -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




-- Non-public: dominated convergence and the `mgf` derivative and analyticity calculus, all
-- consumed inside proofs only (the latter through the bridge `laplaceTransform_eq_mgf`).


-- Non-public: `Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` supplies the
-- Laplace-determinacy step in the uniqueness proof.


/-!
# Laplace representations for completely monotone functions

This file contains the Laplace-transform side of the finite-measure
Hausdorff--Bernstein--Widder theorem on `ℝ≥0`: helper lemmas for finite-measure Laplace
transforms and the predicate that a finite measure represents a function by its Laplace transform.

## Main declarations

* `TauCeti.laplaceTransform`: the Laplace transform of a measure on `ℝ≥0`, with its algebraic
  API and the bridge `TauCeti.laplaceTransform_eq_mgf` to Mathlib's moment-generating function.
* `TauCeti.RepresentsLaplace`: the predicate that a finite measure represents a function by its
  Laplace transform on `[0, ∞)`, with `congr`/`add`/`smul`/`unique` API.
* `TauCeti.isCompletelyMonotoneOnIci_laplaceTransform`,
  `TauCeti.isCompletelyMonotone_laplaceTransform_of_moments`: the easy direction of the
  representation theorem, in the closed-half-line and all-moments forms.
* `TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq`: finite measures are determined
  by their Laplace transforms at the natural numbers.

## References

The finite-measure representation is the Hausdorff--Bernstein--Widder theorem, after
S. Bernstein (1928) and D. V. Widder, *The Laplace Transform*, Chapter IV; see also
R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012),
Theorem 1.4. This file provides the Laplace-transform API used by the representation theorem.

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).
-/


open MeasureTheory ProbabilityTheory Set Filter
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Pointwise Topology

namespace TauCeti

/-! ## Laplace transforms of finite measures on `ℝ≥0` -/

/-- The Laplace transform of a measure on `ℝ≥0`, evaluated at a real parameter `t`.

The theorem statements in this file use the transform only for `0 ≤ t`; for negative `t`, the
Bochner integral is still a total Lean term, but may be the default value when the integrand is not
integrable. -/
noncomputable def laplaceTransform (μ : Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-(t * (x : ℝ))) ∂μ




/-- The Laplace transform is the moment-generating function of the coordinate negation
`p ↦ -p` on `ℝ≥0`. This bridge lets the transform consume Mathlib's `mgf` calculus. -/
lemma laplaceTransform_eq_mgf (μ : Measure ℝ≥0) :
    laplaceTransform μ = mgf (fun p : ℝ≥0 => -(p : ℝ)) μ := by
  ext t
  simp only [laplaceTransform, mgf, mul_neg]

/-- The value of the Laplace transform at the parameter `0` is the total mass (under the
total Bochner-integral convention both sides are `0` for an infinite measure). -/
@[simp]
lemma laplaceTransform_zero (μ : Measure ℝ≥0) :
    laplaceTransform μ 0 = μ.real univ := by
  rw [laplaceTransform_eq_mgf, mgf_zero']

/-- The Laplace transform of the zero measure vanishes identically. -/
@[simp]
lemma laplaceTransform_zero_measure (t : ℝ) :
    laplaceTransform (0 : Measure ℝ≥0) t = 0 := by
  simp [laplaceTransform_eq_mgf, mgf_zero_measure]

/-- Additivity of the Laplace transform in the measure, wherever the kernel is integrable
against both summands. -/
lemma laplaceTransform_add_measure (μ ν : Measure ℝ≥0) {t : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 => Real.exp (-(t * (p : ℝ)))) μ)
    (hν : Integrable (fun p : ℝ≥0 => Real.exp (-(t * (p : ℝ)))) ν) :
    laplaceTransform (μ + ν) t = laplaceTransform μ t + laplaceTransform ν t := by
  simp only [laplaceTransform_eq_mgf]
  exact mgf_add_measure (by simpa [integrableExpSet, mul_neg] using hμ)
    (by simpa [integrableExpSet, mul_neg] using hν)

/-- The Laplace transform of the Dirac mass at `x₀` is the exponential kernel `exp (-(t · x₀))`;
the point masses are the building blocks of the representing mixtures. -/
@[simp]
lemma laplaceTransform_dirac (x₀ : ℝ≥0) (t : ℝ) :
    laplaceTransform (Measure.dirac x₀) t = Real.exp (-(t * (x₀ : ℝ))) := by
  rw [laplaceTransform_eq_mgf, mgf_dirac', mul_neg]

/-! ## Easy direction: finite measures give completely monotone Laplace transforms -/

/-! ## Representation predicate -/

/-- A finite measure represents a function by its Laplace transform on the nonnegative
half-line. -/
def RepresentsLaplace (μ : Measure ℝ≥0) (f : ℝ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ t : ℝ, 0 ≤ t → f t = laplaceTransform μ t


namespace RepresentsLaplace

variable {f : ℝ → ℝ} {μ : Measure ℝ≥0}

/-- A representing measure is finite. -/
lemma isFiniteMeasure (h : RepresentsLaplace μ f) : IsFiniteMeasure μ := h.1

/-- A representing measure has the advertised Laplace-transform values on `[0, ∞)`. -/
lemma eq_laplaceTransform (h : RepresentsLaplace μ f) {t : ℝ} (ht : 0 ≤ t) :
    f t = laplaceTransform μ t :=
  h.2 t ht


/-- The sum of two representing measures represents the sum of the functions. -/
protected lemma add {f g : ℝ → ℝ} {μ ν : Measure ℝ≥0}
    (hf : RepresentsLaplace μ f) (hg : RepresentsLaplace ν g) :
    RepresentsLaplace (μ + ν) (f + g) := by
  have := hf.isFiniteMeasure
  have := hg.isFiniteMeasure
  refine ⟨inferInstance, fun t ht => ?_⟩
  rw [Pi.add_apply, hf.eq_laplaceTransform ht, hg.eq_laplaceTransform ht,
    laplaceTransform_add_measure μ ν (integrable_exp_neg_mul μ ht) (integrable_exp_neg_mul ν ht)]

end RepresentsLaplace

/-! ## Uniqueness: finite measures are determined by their Laplace transforms -/

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Closure -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# Closure of completely monotone functions under products and differentiation

This file extends the basic API of `TauCeti.IsCompletelyMonotone` (sums and nonnegative scalar
multiples, in `TauCeti.Analysis.CompletelyMonotone.Basic`) with two further closure properties
called for by the `OneParameterSemigroups` roadmap:

* the **product** of two completely monotone functions is completely monotone, hence so is any
  finite product and any natural power;
* if `f` is completely monotone then so is `t ↦ -f'(t)`, the **negated derivative**.

Both are elementary consequences of the sign-alternation definition. For the product, the
Leibniz rule expands `(-1)ⁿ (fg)⁽ⁿ⁾` as a nonnegative combination
`∑ₖ (n choose k) · [(-1)ᵏ f⁽ᵏ⁾] · [(-1)ⁿ⁻ᵏ g⁽ⁿ⁻ᵏ⁾]` of products of the (nonnegative) alternating
derivatives of `f` and `g`. For the negated derivative, the `(n+1)`-st alternating derivative of
`f` is the `n`-th alternating derivative of `-f'`. Mathlib has the analogous closure lemmas for
`AbsolutelyMonotoneOn` only up to sums and scalar multiples (`AbsolutelyMonotoneOn.add`,
`AbsolutelyMonotoneOn.smul`), so the multiplicative and differential closure built here is new.

These workhorses combine with the prototypes `t ↦ e^{-x t}` to manufacture completely monotone
functions: e.g. any finite sum `∑ⱼ cⱼ e^{-xⱼ t}` with `cⱼ, xⱼ ≥ 0`, or a product like
`t ↦ e^{-x t} / (1 + t)`-style mixtures once their factors are known completely monotone. The
negated-derivative closure is the first step towards the completely-monotone ↔ Bernstein-function
correspondence (a Bernstein function is a nonnegative function whose derivative is completely
monotone).

## Main declarations

* `TauCeti.IsCompletelyMonotone.mul`: completely monotone functions are closed under pointwise
  multiplication.
* `TauCeti.IsCompletelyMonotone.prod`: closure under finite products.
* `TauCeti.IsCompletelyMonotone.pow`: closure under natural powers.
* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_iteratedDerivWithin`: every alternating
  iterated derivative of a completely monotone function is completely monotone.
* `TauCeti.IsCompletelyMonotone.neg_derivWithin`: the negated derivative within `[0, ∞)` of a
  completely monotone function is completely monotone.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012).
-/


open Set
open scoped ContDiff

namespace TauCeti

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}





end IsCompletelyMonotone

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Integral -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






/-!
# Integral lemmas for completely monotone functions

Taylor-remainder sign bounds and finite- and improper-integral facts about completely monotone
functions.

These extend the object API in `CompletelyMonotone/Basic.lean` with the sign of the Taylor
integral remainder, the finite-interval integral-of-`(-f')` identity, and improper-integral facts
for the first derivative within `[0, ∞)`.

## Main declarations

* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_taylor_remainder_nonneg`: the Taylor integral
  remainder has sign `(-1)ⁿ`.
* `TauCeti.IsCompletelyMonotone.continuousOn_iteratedDerivWithin_uIcc`: every iterated derivative
  within `[0, ∞)` is continuous on a compact interval `[x, T] ⊆ [0, ∞)`.
* `TauCeti.IsCompletelyMonotone.integral_neg_iteratedDerivWithin_one_Ici_eq_sub`: on a compact
  interval in `[0, ∞)`, the integral of `-f'` is the endpoint drop `f x - f T`.
* `TauCeti.IsCompletelyMonotone.neg_iteratedDerivWithin_one_integrableOn`,
  `TauCeti.IsCompletelyMonotone.integral_Ioi_neg_iteratedDerivWithin_one`: integrability and the
  improper integral of `-f'` on `(0, ∞)`, represented as `iteratedDerivWithin 1`.
* `TauCeti.IsCompletelyMonotone.integral_Ioi_neg_iteratedDerivWithin_one_of_nonneg`: the same
  improper integral from an arbitrary nonnegative endpoint, `∫ₓ^∞ (-f') = f x - L`.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).

* D. V. Widder, *The Laplace Transform* (Princeton, 1941), Ch. IV.
* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
-/


open MeasureTheory Set intervalIntegral Filter
open scoped ContDiff Topology

namespace TauCeti

variable {f : ℝ → ℝ}



namespace IsCompletelyMonotone

end IsCompletelyMonotone

/-! ## Smoothness-index helpers -/





end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Measures -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





-- Non-public: the bundled Laplace kernel and its integrability.


/-!
# Approximating measures for Bernstein's theorem

The Chafaï-style approximating measures for the **non-constant part** of a completely monotone
function in Bernstein's theorem. For a completely monotone `f` with `L = lim_{t→∞} f t`, the
densities `ρ_n(t) = (-1)ⁿ/(n-1)! · tⁿ⁻¹ · f⁽ⁿ⁾(t)` are nonnegative on `[0, ∞)`, the positive
support used by `chafaiMeasure`; they define finite measures whose total mass is bounded by
`f(0) - f(∞) = f(0) - L`, and after the rescaling `t ↦ (n-1)/t` give measures `chafaiRescaled f n`
on `ℝ≥0` whose Laplace kernels `(1 - xp/(n-1))₊ⁿ⁻¹` converge to `e^{-xp}`. These feed the Prokhorov
tightness argument and, in the limit, represent `f - L` (mass `f(0) - L`), i.e. the non-constant
part; the **full** Bernstein representing measure adds the atom `L · δ₀` at `0` (the constant `L =
∫ e^{-tx} d(L·δ₀)`). That final assembly — recovering `f` itself, not merely `f - L` — is performed
downstream in the Bernstein-theorem file, not here. This file supplies only the approximating
infrastructure.

These build on the `IsCompletelyMonotone` API in `CompletelyMonotone/Basic.lean` and
`CompletelyMonotone/Integral.lean`.

## Main declarations

* `TauCeti.chafaiDensity`, `TauCeti.chafaiMeasure`: the approximating densities and measures.
* `TauCeti.bernsteinKernel`, `TauCeti.continuous_bernsteinKernel`,
  `TauCeti.bernsteinKernel_nonneg`, `TauCeti.bernsteinKernel_le_one`,
  `TauCeti.bernsteinKernelBoundedContinuous`,
  `TauCeti.bernsteinKernelBoundedContinuous_apply`, `TauCeti.integrable_bernsteinKernel`,
  `TauCeti.bernsteinKernel_tendsto`: the rescaled Laplace kernel, its bundled
  bounded-continuous `p`-dependence on the nonnegative half-line, and its pointwise limit
  `e^{-xp}` (bundled as `TauCeti.laplaceKernelBoundedContinuous` in
  `CompletelyMonotone/Laplace/Kernel.lean`).
* `TauCeti.integral_exp_neg_mul_add_smul_dirac_zero`: adjoining an atom `c • δ₀` adds exactly
  `c` to the transform, the kernel being `1` at `0`.
* `TauCeti.chafaiRescaled`, `TauCeti.chafaiRescaled_mass_eq`: the `ℝ≥0`-valued pushed-forward
  measures and mass preservation.
* `TauCeti.chafaiRescaled_integral_bernsteinKernel`,
  `TauCeti.chafaiRescaled_integral_bernsteinKernelBoundedContinuous`,
  `TauCeti.ae_nonneg_bernsteinKernel_chafaiRescaled`: characteristic lemmas pairing the
  rescaled Chafaï measures with the Bernstein kernel without unfolding either definition.
* `TauCeti.chafaiMeasure_finite_mass`, `TauCeti.chafaiRescaled_finite_mass`: finiteness and the
  total-mass bound `≤ f(0) - L`.
* `TauCeti.chafaiRescaled_prokhorov_mass_bound`,
  `TauCeti.chafaiRescaled_tendsto_laplace_integral_of_weak`: Prokhorov-ready mass bounds and
  the Laplace test-function specialization of weak convergence for the rescaled measures.
* `TauCeti.chafaiRescaled_lintegral_coe_le`: first-moment / coe-lintegral bound.
* `TauCeti.chafaiRescaled_integral_bernsteinKernel_eq_sub_tendsto_atTop`: Chafaï
  reconstruction identity `f x - L = ∫ bernsteinKernel ∂chafaiRescaled`.
* `TauCeti.integral_bernsteinKernel_sub_laplaceKernel_tendsto_zero_of_mass_bound`:
  Bernstein-kernel to Laplace-kernel error tends to `0`.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).

* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/


open MeasureTheory Set intervalIntegral Filter
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}

/-! ## Smoothness-index helpers -/



/-! ## Measure construction for Bernstein -/

/-- The density `ρ_n(t) = (-1)ⁿ/(n-1)! · tⁿ⁻¹ · f⁽ⁿ⁾(t)` for nonzero `n`, used for the `n`-th
approximating measure in the Bernstein proof (Chafaï 2013). By convention the `n = 0` branch
returns `0`. -/
noncomputable def chafaiDensity (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 0
  else (-1 : ℝ) ^ n / (Nat.factorial (n - 1) : ℝ) *
    t ^ (n - 1) * iteratedDerivWithin n f (Ici 0) t

/-- `chafaiDensity f 0 = 0`. -/
@[simp] lemma chafaiDensity_zero (f : ℝ → ℝ) (t : ℝ) : chafaiDensity f 0 t = 0 := by
  rw [chafaiDensity, if_pos rfl]

/-- The defining formula for `chafaiDensity` at a nonzero order. -/
@[simp]
lemma chafaiDensity_of_ne_zero {n : ℕ} (hn : n ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    chafaiDensity f n t = (-1 : ℝ) ^ n / (Nat.factorial (n - 1) : ℝ) *
      t ^ (n - 1) * iteratedDerivWithin n f (Ici 0) t := by
  rw [chafaiDensity, if_neg hn]


/-- The `n`-th Chafaï approximating measure `σ_n` for the Bernstein representation, with density
`ρ_n` on
`(0, ∞)`. -/
noncomputable def chafaiMeasure (f : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (chafaiDensity f n t))

/-- `chafaiMeasure` as a `withDensity`, exposed as a lemma rather than an unfoldable body. -/
lemma chafaiMeasure_eq_withDensity (f : ℝ → ℝ) (n : ℕ) :
    chafaiMeasure f n =
      (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (chafaiDensity f n t)) := by
  rw [chafaiMeasure]

/-- The mass `chafaiMeasure f n` assigns to a measurable set, as a set lintegral of the density. -/
@[simp]
lemma chafaiMeasure_apply (f : ℝ → ℝ) (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    chafaiMeasure f n s =
      ∫⁻ t in s, ENNReal.ofReal (chafaiDensity f n t) ∂(volume.restrict (Ioi 0)) := by
  rw [chafaiMeasure, withDensity_apply _ hs]




/-! ## Rescaled measures and Prokhorov extraction -/

/-- The Bernstein kernel `φ_n(x,p) = max(1 - xp/(n-1), 0)ⁿ⁻¹` for `n ≥ 2`. After the change of
variable `p = (n-1)/t`, the Taylor integral kernel on `[0, T]` becomes `φ_n(x, p)`, which
converges pointwise to `e^{-xp}` as `n → ∞` (the classical `(1-x/n)ⁿ → e^{-x}` limit). -/
noncomputable def bernsteinKernel (n : ℕ) (x p : ℝ) : ℝ :=
  if n ≤ 1 then 0 else (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1)

/-- The Bernstein kernel vanishes for `n ≤ 1`. -/
@[simp] lemma bernsteinKernel_of_le_one {n : ℕ} (hn : n ≤ 1) (x p : ℝ) :
    bernsteinKernel n x p = 0 := by
  rw [bernsteinKernel, if_pos hn]

/-- The defining formula for the Bernstein kernel at `2 ≤ n`. -/
@[simp]
lemma bernsteinKernel_of_two_le {n : ℕ} (hn : 2 ≤ n) (x p : ℝ) :
    bernsteinKernel n x p = (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1) := by
  have hnle : ¬ n ≤ 1 := by omega
  rw [bernsteinKernel, if_neg hnle]

/-- The Bernstein kernel is continuous in `p` for fixed `n` and `x`. -/
lemma continuous_bernsteinKernel (n : ℕ) (x : ℝ) : Continuous (bernsteinKernel n x) := by
  unfold bernsteinKernel
  split_ifs <;> fun_prop

/-- The Bernstein kernel is nonnegative. -/
@[simp] lemma bernsteinKernel_nonneg (n : ℕ) (x p : ℝ) : 0 ≤ bernsteinKernel n x p := by
  rw [bernsteinKernel]; split_ifs <;> positivity

/-- On the nonnegative half-plane, the Bernstein kernel is bounded above by `1`. -/
lemma bernsteinKernel_le_one {n : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    bernsteinKernel n x p ≤ 1 := by
  rw [bernsteinKernel]
  split_ifs with hn
  · norm_num
  · have hn_pos : (0 : ℝ) < (↑(n - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_nonneg : 0 ≤ x * p / (↑(n - 1) : ℝ) :=
      div_nonneg (mul_nonneg hx hp) hn_pos.le
    have hbase_nonneg : 0 ≤ max (1 - x * p / (↑(n - 1) : ℝ)) 0 := le_max_right _ _
    have hbase_le_one : max (1 - x * p / (↑(n - 1) : ℝ)) 0 ≤ 1 := by
      exact max_le (by linarith) zero_le_one
    exact pow_le_one₀ hbase_nonneg hbase_le_one

/-- The Bernstein kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed `n` and nonnegative `x`. -/
noncomputable def bernsteinKernelBoundedContinuous (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ℝ≥0 →ᵇ ℝ where
  toFun := fun p => bernsteinKernel n x (p : ℝ)
  continuous_toFun := (continuous_bernsteinKernel n x).comp continuous_subtype_val
  map_bounded' :=
    ⟨1, fun p q => by
      rw [Real.dist_eq]
      have hp0 : 0 ≤ bernsteinKernel n x (p : ℝ) := bernsteinKernel_nonneg n x (p : ℝ)
      have hp1 : bernsteinKernel n x (p : ℝ) ≤ 1 := bernsteinKernel_le_one hx p.2
      have hq0 : 0 ≤ bernsteinKernel n x (q : ℝ) := bernsteinKernel_nonneg n x (q : ℝ)
      have hq1 : bernsteinKernel n x (q : ℝ) ≤ 1 := bernsteinKernel_le_one hx q.2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- The bundled Bernstein kernel evaluates to the unbundled kernel on `ℝ≥0`. -/
@[simp]
lemma bernsteinKernelBoundedContinuous_apply (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    bernsteinKernelBoundedContinuous n hx p = bernsteinKernel n x (p : ℝ) := by
  rw [bernsteinKernelBoundedContinuous]; rfl


/-- **An atom at `0` shifts the Laplace transform by its mass.** The kernel takes the value `1` at
`p = 0`, so adjoining `c • δ₀` to a finite measure adds exactly `c`. -/
@[simp]
lemma integral_exp_neg_mul_add_smul_dirac_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (c : ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ p : ℝ≥0, Real.exp (-(x * (p : ℝ))) ∂(μ + c • Measure.dirac (0 : ℝ≥0))
      = (∫ p : ℝ≥0, Real.exp (-(x * (p : ℝ))) ∂μ) + c := by
  rw [integral_add_measure (integrable_exp_neg_mul μ hx)
      (integrable_exp_neg_mul (c • Measure.dirac (0 : ℝ≥0)) hx),
    integral_smul_nnreal_measure, integral_dirac]
  simp [NNReal.smul_def]


/-- The rescaling map `t ↦ max ((n-1)/t) 0`, valued in `ℝ≥0`. -/
noncomputable def chafaiRescaling (n : ℕ) (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (((n : ℝ) - 1) / t)

/-- The rescaling map `t ↦ max ((n-1)/t) 0`, valued in `ℝ≥0`, is measurable. -/
lemma measurable_chafaiRescaling (n : ℕ) :
    Measurable (chafaiRescaling n) :=
  continuous_real_toNNReal.measurable.comp (measurable_const.div measurable_id)

/-- On the positive part of the source, the `ℝ≥0` rescaling coerces back to `(n-1)/t`. -/
@[simp]
lemma chafaiRescaling_coe_of_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (chafaiRescaling n t : ℝ) = ((n : ℝ) - 1) / t := by
  have hnum : 0 ≤ (n : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hnonneg : 0 ≤ ((n : ℝ) - 1) / t := div_nonneg hnum ht.le
  simp [chafaiRescaling, Real.coe_toNNReal', max_eq_left hnonneg]

/-- The rescaled measure `σ̃_n`: pushforward of `chafaiMeasure f n` under the `ℝ≥0` rescaling. -/
noncomputable def chafaiRescaled (f : ℝ → ℝ) (n : ℕ) : Measure ℝ≥0 :=
  Measure.map (chafaiRescaling n) (chafaiMeasure f n)

/-- `chafaiRescaled` as a pushforward, exposed as a lemma rather than an unfoldable body. -/
lemma chafaiRescaled_eq_map (f : ℝ → ℝ) (n : ℕ) :
    chafaiRescaled f n = Measure.map (chafaiRescaling n) (chafaiMeasure f n) := by
  rw [chafaiRescaled]

/-- The mass `chafaiRescaled f n` assigns to a measurable set, as the pushforward formula. -/
@[simp]
lemma chafaiRescaled_apply (f : ℝ → ℝ) (n : ℕ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    chafaiRescaled f n s = chafaiMeasure f n ((chafaiRescaling n) ⁻¹' s) := by
  rw [chafaiRescaled, Measure.map_apply (measurable_chafaiRescaling n) hs]

/-- Integrating against `chafaiRescaled f n` is integrating the pullback along the Chafaï
rescaling against `chafaiMeasure f n`. -/
lemma chafaiRescaled_integral (f : ℝ → ℝ) (n : ℕ) {g : ℝ≥0 → ℝ}
    (hg : AEStronglyMeasurable g (chafaiRescaled f n)) :
    ∫ x, g x ∂(chafaiRescaled f n) =
      ∫ t, g (chafaiRescaling n t) ∂(chafaiMeasure f n) := by
  rw [chafaiRescaled_eq_map] at hg ⊢
  exact MeasureTheory.integral_map (measurable_chafaiRescaling n).aemeasurable hg


/-- The Bernstein kernel is nonnegative almost everywhere against every rescaled Chafaï measure.
This is the public positivity lemma consumers need before using monotone or positivity facts for
the kernel pairing. -/
@[simp]
lemma ae_nonneg_bernsteinKernel_chafaiRescaled (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ᵐ[chafaiRescaled f n] fun p : ℝ≥0 => bernsteinKernel n x (p : ℝ) := by
  exact Filter.Eventually.of_forall fun p => bernsteinKernel_nonneg n x (p : ℝ)

/-- Characteristic pairing of the rescaled Chafaï measure with the Bernstein kernel: integrating
`p ↦ φ_n(x,p)` against `chafaiRescaled f n` is the same as integrating its Chafaï-rescaling
pullback against the original Chafaï measure. -/
@[simp]
lemma chafaiRescaled_integral_bernsteinKernel (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∫ p, bernsteinKernel n x (p : ℝ) ∂(chafaiRescaled f n) =
      ∫ t, bernsteinKernel n x (chafaiRescaling n t : ℝ) ∂(chafaiMeasure f n) := by
  exact chafaiRescaled_integral f n
    (((continuous_bernsteinKernel n x).comp continuous_subtype_val).measurable.aestronglyMeasurable)








/-- The public `n = 0` convention for Chafaï measures: the zeroth approximating measure is
zero. -/
@[simp]
lemma chafaiMeasure_zero (f : ℝ → ℝ) : chafaiMeasure f 0 = 0 := by
  rw [chafaiMeasure_eq_withDensity]
  ext s hs
  rw [withDensity_apply _ hs]
  simp

/-- The rescaled Chafaï measure on the target type `ℝ≥0` shares the `n = 0` zero convention:
`chafaiRescaled f 0 = 0`, as the pushforward of the zero measure. -/
@[simp]
lemma chafaiRescaled_zero (f : ℝ → ℝ) : chafaiRescaled f 0 = 0 := by
  rw [chafaiRescaled_eq_map, chafaiMeasure_zero, Measure.map_zero]











/-! ## Chafaï reconstruction and Bernstein-to-Laplace replacement -/






















end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Tightness -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






/-!
# Tightness of the Chafaï approximating measures

This file proves the tightness input for the Prokhorov extraction step in Bernstein's theorem.
For a completely monotone function `f`, the rescaled Chafaï measures have uniformly bounded
first moment:

`∫⁻ p, p ∂(chafaiRescaled f n) ≤ -f'(0)`.

Markov's inequality therefore bounds their mass outside `[0, R]` by `-f'(0) / R`, uniformly in
`n`. Since the intervals `[0, R]` are compact in `ℝ≥0`, this proves that the whole family is
tight.

## Main declarations

* `TauCeti.chafaiRescaled_measure_Ioi_le`: the uniform first-moment tail bound.
* `TauCeti.isTightMeasureSet_range_chafaiRescaled`: the rescaled Chafaï measures form a tight
  family.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B, Bernstein's theorem
  milestone (“measure extraction via Prokhorov tightness”).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012), Ch. 1.
* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
-/


open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}



end TauCeti
end

/- TauCeti.MeasureTheory.Measure.Prokhorov -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# Weak cluster limits of tight finite measures

This file contains a generic finite-measure extraction lemma based on Mathlib's Prokhorov
compactness theorem for finite measures. It has no real-line support condition and no
normalization step: tightness and a uniform mass bound place the sequence in a compact set of
`FiniteMeasure`s, and compactness gives a weak cluster limit.

## Main declarations

* `TauCeti.finite_measure_cluster_limit`: a tight, mass-bounded sequence of finite measures has a
  weak cluster limit along an ultrafilter below `atTop`.
* `TauCeti.finite_measure_subseq_limit`: the corresponding subsequence form when the weak topology
  on `FiniteMeasure α` is first-countable.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).
-/


open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [T2Space α] [BorelSpace α]



end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Theorem -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


-- Non-public: the Chafaï approximating measures, their tightness, and the Prokhorov extraction are
-- used only inside the proof; the statement mentions none of them.



/-!
# Bernstein's theorem: existence of a representing measure

A completely monotone function on `[0, ∞)` is the Laplace transform of a finite positive measure
on `ℝ≥0`.

## Main results

* `TauCeti.exists_representsLaplace_of_isCompletelyMonotone`

## Scope

This is the **existence** half of the Bernstein milestone in
`TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B. Uniqueness of the representing measure
is `TauCeti.RepresentsLaplace.unique`, the converse direction is
`TauCeti.isCompletelyMonotoneOnIci_laplaceTransform`, and all three combine in
`Bernstein/HausdorffBernsteinWidder.lean` as `TauCeti.hausdorff_bernstein_widder` and
`TauCeti.hausdorff_bernstein_widder_existsUnique`.

Finiteness of the representing measure is not an extra hypothesis but a consequence of complete
monotonicity on the *closed* half-line: `IsCompletelyMonotone` builds in `Set.Ici 0`, so `f` takes a
real value at `0`, and the representing measure has total mass `f 0`. On the open half-line alone
the value at `0` need not exist and the representing measure can be infinite — `1/t` is completely
monotone on `(0, ∞)` with representing measure Lebesgue.

## Implementation

`Bernstein/Measures.lean` supplies the Chafaï approximating measures `chafaiRescaled f n` on `ℝ≥0`
and the reconstruction identity `f x - L = ∫ bernsteinKernel n x ∂(chafaiRescaled f n)`, where
`L = lim_{t→∞} f t`. Those measures are uniformly mass-bounded and, by `Bernstein/Tightness.lean`,
tight. The three remaining steps are:

1. extract a weak limit `μ₀` from tightness;
2. pass the reconstruction identity to that limit, replacing the Bernstein kernel by `e^{-xp}`,
   which represents the non-constant part `f - L`;
3. add the atom `L • δ₀`, whose Laplace transform is the constant `L`, to represent `f` itself.

Step 1 uses `finite_measure_cluster_limit` rather than its subsequence form
`finite_measure_subseq_limit`: the latter needs `FirstCountableTopology (FiniteMeasure ℝ≥0)`, and
Mathlib's metrizability instances for spaces of measures are stated for `ProbabilityMeasure`, not
`FiniteMeasure`. No subsequence is actually required — every ingredient is a filter limit, so an
ultrafilter below `atTop` suffices, and being `NeBot` it still gives uniqueness of limits.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).

* D. Chafaï, *Aspects of the Bernstein theorem* (2013) — the approximating measures this proof
  passes to the limit.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/


open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}



end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


-- Non-public: the metrizability class of the finite-set tightness lemmas.

-- Non-public: Bernstein's existence theorem supplies the representing measures of the shifts.

-- Non-public: `finite_measure_cluster_limit` extracts the weak cluster point.


/-!
# Hausdorff--Bernstein--Widder theorem

This file proves the finite-measure form of the Hausdorff--Bernstein--Widder theorem for
completely monotone functions on the closed half-line: a function is continuous on `[0, ∞)`
and completely monotone on `(0, ∞)` if and only if it is the Laplace transform of a (unique)
finite positive measure on `ℝ≥0`.

The hard direction applies Bernstein's existence theorem
(`TauCeti.exists_representsLaplace_of_isCompletelyMonotone`) to the
positive shifts `t ↦ f (t + a)`, which satisfy the strong `IsCompletelyMonotone` predicate,
and passes to a weak cluster point of the representing measures as `a ↓ 0`; the tightness of
that family is an elementary Laplace-kernel tail estimate. The easy direction and the
uniqueness both live in `Laplace/Representation.lean`.

## Main declarations

* `TauCeti.exists_representsLaplace_of_isCompletelyMonotoneOnIci`
* `TauCeti.hausdorff_bernstein_widder`, `TauCeti.hausdorff_bernstein_widder_existsUnique`

## References

The finite-measure representation is the Hausdorff--Bernstein--Widder theorem, after
S. Bernstein (1928) and D. V. Widder, *The Laplace Transform*, Chapter IV.

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).
-/


open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace TauCeti

/-! ## Hard direction: tightness of the shifted representing measures -/












/-! ## Headline theorem -/

end TauCeti
end


open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
end

section
open Real Filter MeasureTheory Set
open scoped ContDiff Topology NNReal
namespace Mo360993






end Mo360993
end

section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Mo360993Large






end Mo360993Large
end

section
namespace Mo360993Large
open Real Filter Set MeasureTheory
open scoped Topology







end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology







end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology









end Mo360993Large
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- Module Zeta23.GammaFacts.Series -/
section
noncomputable section

namespace Zeta23

namespace DigammaSeries

open Complex Filter Topology















end DigammaSeries
end Zeta23
end
end
end

section
namespace Mo360993Large
open Real Filter Set MeasureTheory Finset
open scoped Topology

noncomputable def B (v : ℝ) := 2 - Real.eulerMascheroniConstant*v +
  ∑' k : ℕ, v^2/(((k:ℝ)+1)*((k:ℝ)+1+v))





end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology









end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology

end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology















end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology





end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology

end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology



end Mo360993Large

end
end

section
/-! Bound the four finite differences of the digamma series on intervals
[i/80,(i+1)/80]. The tail of the linear coefficient is bounded by a
telescoping reciprocal sum. All other omitted summands are nonnegative. -/

open Real Finset Filter Set
open scoped Topology
namespace Mo360993
def scale : ℕ := 1000000

def lower (x y : ℕ) : ℕ := scale * x / y

def upper (x y : ℕ) : ℕ := (scale * x + y - 1) / y

def coeffs (i : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let den := 80
  let j := i + 1
  let mut constant := 2 * scale - upper (58 * j) (100 * den)
  let mut penalty := upper (8 * j^2) (den^2 * 128)
  let mut quadratic := 0
  let mut cubic := 0
  for k in [:128] do
    let n := k + 1
    let v := den * n
    let m := (v + j) * (v + 3*j)
    let w := m * (v + 5*j)
    constant := constant + lower (i^2) (v * (v+j))
    penalty := penalty + upper (2*j*(4*v*j + 3*j^2)) (v*m)
    quadratic := quadratic + lower (4*i^2*v) w
    cubic := cubic + lower (8*i^3*v) (w*(v+7*j))
  return (constant, penalty - lower (2*57*i) (100*den), quadratic, cubic)

def cellOK (i : ℕ) : Bool :=
  let (a, b, c, d) := coeffs i
  decide (27*d < 4*b ∧ 27*d < 4*a ∧ (4*b-27*d)^2 < 16*c*(4*a-27*d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cubic_cells : (List.range 24).all (fun i => cellOK (40+i)) = true := by
  decide +kernel

theorem cubic_pos (a b c d y : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (h : (4*b - 27*d)^2 < 16*c*(4*a - 27*d)) :
    0 < a - b*y + c*y^2 + d*y^3 := by
  have tangent : 0 ≤ d * ((y - 3/2)^2 * (y + 3)) :=
    mul_nonneg hd (mul_nonneg (sq_nonneg _) (by linarith))
  have hs := sq_nonneg (8*c*y - (4*b - 27*d))
  nlinarith only [h, hs, mul_nonneg hc.le tangent, hc]




/-- Pass from the verified integer in a cell to all real arguments and all
coefficients enclosed by that cell's four directed bounds. -/
theorem enclosed_cubic_pos (i : ℕ) (hi : 40 ≤ i ∧ i < 64)
    (A B C D y : ℝ) (hy : 0 ≤ y)
    (hA : (coeffs i).1 ≤ A * scale) (hB : B * scale ≤ (coeffs i).2.1)
    (hC : (coeffs i).2.2.1 ≤ C * scale) (hD : (coeffs i).2.2.2 ≤ D * scale) :
    0 < A - B*y + C*y^2 + D*y^3 := by
  have hbool := List.all_eq_true.mp cubic_cells (i-40) (List.mem_range.mpr (by omega))
  rw [show 40+(i-40) = i by omega] at hbool
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, coeffs i = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := coeffs i
    exact ⟨a,b,c,d,rfl⟩
  simp only [cellOK, he, decide_eq_true_eq] at hbool
  simp only [he] at hA hB hC hD
  obtain ⟨hb, ha, hs⟩ := hbool
  have hc : 0 < c := by
    by_contra! h
    have : c = 0 := by omega
    simp [this] at hs
  have hcast : ((4:ℝ)*b-27*d)^2 < 16*c*(4*a-27*d) := by
    have hh : ((4*b-27*d : ℕ) : ℝ)^2 < 16*(c:ℝ)*((4*a-27*d : ℕ) : ℝ) := by exact_mod_cast hs
    simpa only [Nat.cast_sub hb.le, Nat.cast_sub ha.le, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hpos := cubic_pos (a:ℝ) b c d y (by exact_mod_cast hc) (by positivity) hy hcast
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  apply (mul_pos_iff_of_pos_right hscale).mp
  nlinarith only [hpos, hA, mul_nonneg (sub_nonneg.mpr hB) hy,
    mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hD) (pow_nonneg hy 3)]

set_option maxRecDepth 10000 in
theorem euler_bounds : 0.57 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 0.58 := by
  have lo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 256
  have hi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq',
    Nat.cast_ofNat, OfNat.ofNat_ne_zero, if_false] at lo hi
  have log256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
  have log257 : Real.log 257 ≤ Real.log 256 + 1/256 := by
    rw [← sub_le_iff_le_add', ← Real.log_div (by norm_num) (by norm_num)]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hrat : (6124/1000 : ℚ) ≤ harmonic 256 ∧ harmonic 256 ≤ 6125/1000 := by
    decide +kernel
  have hreal : (6124/1000 : ℝ) ≤ (harmonic 256 : ℝ) ∧ (harmonic 256 : ℝ) ≤ 6125/1000 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat.1
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat.2
  norm_num only [show (256:ℝ)+1 = 257 by norm_num] at lo
  constructor <;> linarith [hreal.1, hreal.2, Real.log_two_gt_d9, Real.log_two_lt_d9]




def aTerm {K : Type*} [Field K] (l u n : K) :=
  l^2/(n*(n+u))

def bTerm {K : Type*} [Field K] (u n : K) :=
  2*u*(1/n - n/((n+u)*(n+3*u)))

def cTerm {K : Type*} [Field K] (l u n : K) :=
  4*n*l^2/((n+u)*(n+3*u)*(n+5*u))

def dTerm {K : Type*} [Field K] (l u n : K) :=
  8*n*l^3/((n+u)*(n+3*u)*(n+5*u)*(n+7*u))

def capA {K : Type*} [Field K] (l u : K) := 2-58/100*u+
  ∑ k ∈ range 128, aTerm l u ((k : K)+1)
def capB {K : Type*} [Field K] (l u : K) := 8*u^2/128-2*57/100*l+
  ∑ k ∈ range 128, bTerm u ((k : K)+1)
def capC {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, cTerm l u ((k : K)+1)
def capD {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, dTerm l u ((k : K)+1)

def capsOK (i : ℕ) : Prop :=
  let l : ℚ := i/80
  let u : ℚ := (i+1)/80
  let (a,b,c,d) := coeffs i
  a ≤ capA l u*scale ∧ capB l u*scale ≤ b ∧ c ≤ capC l u*scale ∧ d ≤ capD l u*scale

instance (i : ℕ) : Decidable (capsOK i) := by unfold capsOK; dsimp only; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem caps_checked : (List.range 24).all (fun k => decide (capsOK (40+k))) = true := by
  decide +kernel



noncomputable def moment (r : ℝ) := 2-Real.eulerMascheroniConstant*r+
  ∑' k : ℕ, aTerm r r ((k:ℝ)+1)

theorem aTerm_summable {v : ℝ} (hv : 0 < v) :
    Summable (fun k : ℕ => aTerm v v ((k : ℝ)+1)) := by
  have hs := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by omega))
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => v^2 * (1/((k:ℝ)+1)^2))
  · intro k; unfold aTerm; positivity
  · intro k
    unfold aTerm
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) hv.le])
  · simpa using hs.mul_left (v^2)

theorem bTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm (3*r) (3*r) n - aTerm r r n = bTerm r n := by
  unfold aTerm bTerm
  field_simp
  ring

theorem cTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm r r n - 2*aTerm (3*r) (3*r) n + aTerm (5*r) (5*r) n = 2*cTerm r r n := by
  unfold aTerm cTerm
  field_simp
  ring

theorem dTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm r r n - 3*aTerm (3*r) (3*r) n + 3*aTerm (5*r) (5*r) n -
      aTerm (7*r) (7*r) n = 6*dTerm r r n := by
  unfold aTerm dTerm
  field_simp
  ring

theorem bTerm_le {n r u : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hu : r ≤ u) :
    bTerm r n ≤ bTerm u n := by
  have hu' : 0 ≤ u := hr.trans hu
  unfold bTerm
  apply mul_le_mul (by linarith) _ _ (by positivity)
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    gcongr
  · apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    nlinarith [sq_nonneg r, mul_nonneg hn.le hr]

theorem bTerm_le_tail {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    bTerm r n ≤ 8*r^2/n^2 := by
  unfold bTerm
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg n),
    mul_nonneg (pow_nonneg hr 3) hn.le, pow_nonneg hr 4,
    mul_nonneg (pow_nonneg hr 3) (sq_nonneg n),
    mul_nonneg (pow_nonneg hr 4) hn.le]

theorem bounds_acd_terms {n l r u : ℝ} (hn : 0 < n) (hl : 0 ≤ l)
    (hlr : l ≤ r) (hru : r ≤ u) :
    aTerm l u n ≤ aTerm r r n ∧ cTerm l u n ≤ cTerm r r n ∧ dTerm l u n ≤ dTerm r r n := by
  have hr := hl.trans hlr
  have hu := hr.trans hru
  unfold aTerm cTerm dTerm
  constructor
  · gcongr
  constructor <;> gcongr

theorem bTail_sum {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (∑ k ∈ range m, bTerm r ((k : ℝ)+129)) ≤ 8*r^2*(1/128-1/((m:ℝ)+128)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 := bTerm_le_tail (n := (m:ℝ)+129) (by positivity) hr
    have h2 : 1/((m:ℝ)+129)^2 ≤ 1/((m:ℝ)+128)-1/((m:ℝ)+129) := by
      field_simp
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8*r^2 by positivity)
    rw [show (m:ℝ)+1+128 = (m:ℝ)+129 by ring]
    linarith [show 8*r^2 / ((m:ℝ)+129)^2 = 8*r^2 * (1/((m:ℝ)+129)^2) by ring]


theorem aTerm_hasSum {v : ℝ} (hv : 0 < v) :
    HasSum (fun k : ℕ => aTerm v v ((k:ℝ)+1)) (moment v - 2+Real.eulerMascheroniConstant*v) := by
  unfold moment
  convert! (aTerm_summable hv).hasSum using 1
  ring

theorem moment_bounds {l r u : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hlr : l ≤ r) (hru : r ≤ u) :
    capA l u ≤ moment r ∧ moment (3*r)-moment r ≤ capB l u ∧
    capC l u ≤ (moment r-2*moment (3*r)+moment (5*r))/2 ∧
    capD l u ≤ (moment r-3*moment (3*r)+3*moment (5*r)-moment (7*r))/6 := by
  let γ := Real.eulerMascheroniConstant
  have hu := hr.le.trans hru
  have ha := aTerm_hasSum hr
  have h3 := aTerm_hasSum (show 0 < 3*r by positivity)
  have h5 := aTerm_hasSum (show 0 < 5*r by positivity)
  have h7 := aTerm_hasSum (show 0 < 7*r by positivity)
  have hb : HasSum (fun k : ℕ => bTerm r ((k:ℝ)+1)) (moment (3*r)-moment r+2*γ*r) := by
    convert! (h3.sub ha).congr_fun (fun k => (bTerm_eq (n := (k:ℝ)+1) (by positivity) hr).symm) using 1
    dsimp [γ]; ring
  have hc : HasSum (fun k : ℕ => cTerm r r ((k:ℝ)+1))
      ((moment r-2*moment (3*r)+moment (5*r))/2) := by
    have h := ((ha.sub (h3.mul_left 2)).add h5).mul_left (1/2)
    convert! h.congr_fun (g := fun k : ℕ => cTerm r r ((k:ℝ)+1)) (fun k => by
      rw [cTerm_eq (by positivity) hr]; ring) using 1
    ring
  have hd : HasSum (fun k : ℕ => dTerm r r ((k:ℝ)+1))
      ((moment r-3*moment (3*r)+3*moment (5*r)-moment (7*r))/6) := by
    have h := (((ha.sub (h3.mul_left 3)).add (h5.mul_left 3)).sub h7).mul_left (1/6)
    convert! h.congr_fun (g := fun k : ℕ => dTerm r r ((k:ℝ)+1)) (fun k => by
      rw [dTerm_eq (by positivity) hr]; ring) using 1
    ring
  have lower_sum {f g : ℕ → ℝ} {s : ℝ} (hs : HasSum f s) (hfg : ∀ n, g n ≤ f n)
      (hn : ∀ n, 0 ≤ f n) : (∑ k ∈ range 128, g k) ≤ s :=
    (sum_le_sum (fun k _ => hfg k)).trans (hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun k _ => hn k))
  have hbounds (k : ℕ) := bounds_acd_terms (n := (k:ℝ)+1) (by positivity) hl hlr hru
  refine ⟨?_,?_,?_,?_⟩
  · unfold capA
    have hsum := lower_sum ha (fun k => (hbounds k).1) (fun k => by unfold aTerm; positivity)
    have hg := mul_le_mul euler_bounds.2.le hru hr.le (by norm_num)
    linarith only [hsum, hg]
  · unfold capB
    have hlimit : moment (3*r)-moment r+2*γ*r ≤
        8*u^2/128 + ∑ k ∈ range 128, bTerm u ((k:ℝ)+1) := by
      apply le_of_tendsto hb.tendsto_sum_nat
      filter_upwards [eventually_ge_atTop (128 : ℕ)] with m hm
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [sum_range_add]
      have hfront : (∑ k ∈ range 128, bTerm r ((k:ℝ)+1)) ≤
          ∑ k ∈ range 128, bTerm u ((k:ℝ)+1) :=
        sum_le_sum (fun _ _ => bTerm_le (by positivity) hr.le hru)
      have htail := bTail_sum hr.le j
      simp only [Nat.cast_add, Nat.cast_ofNat]
      simp_rw [show ∀ k : ℕ, (128 : ℝ)+(k:ℝ)+1 = (k:ℝ)+129 by intro k; ring]
      have hprod : 0 ≤ 8*r^2*(1/((j:ℝ)+128)) := by positivity
      nlinarith only [htail, hfront, hprod, pow_le_pow_left₀ hr.le hru 2]
    have hg := mul_le_mul euler_bounds.1.le hlr hl (euler_bounds.1.le.trans' (by norm_num))
    dsimp [γ] at hlimit
    linarith only [hlimit,hg]
  · exact lower_sum hc (fun k => (hbounds k).2.1) (fun k => by unfold cTerm; positivity)
  · exact lower_sum hd (fun k => (hbounds k).2.2) (fun k => by unfold dTerm; positivity)



theorem cap_enclosures (i : ℕ) (hi : 40 ≤ i ∧ i < 64) :
    let l : ℝ := i/80
    let u : ℝ := (i+1)/80
    (coeffs i).1 ≤ capA l u * scale ∧ capB l u * scale ≤ (coeffs i).2.1 ∧
      (coeffs i).2.2.1 ≤ capC l u * scale ∧ (coeffs i).2.2.2 ≤ capD l u * scale := by
  have hb := List.all_eq_true.mp caps_checked (i-40) (List.mem_range.mpr (by omega))
  rw [show 40+(i-40) = i by omega] at hb
  have hq := of_decide_eq_true hb
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, coeffs i = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := coeffs i
    exact ⟨a,b,c,d,rfl⟩
  simp only [capsOK,he] at hq
  simp only [he]
  obtain ⟨ha,hb,hc,hd⟩ := hq
  simp only [capA,capB,capC,capD,aTerm,bTerm,cTerm,dTerm] at ha hb hc hd ⊢
  refine ⟨?_,?_,?_,?_⟩
  · have cast := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at cast
    exact cast

theorem cell_cover {r : ℝ} (hr : r ∈ Set.Icc (1/2) (4/5)) :
    ∃ i : ℕ, (40 ≤ i ∧ i < 64) ∧ (i:ℝ)/80 ≤ r ∧ r ≤ ((i:ℝ)+1)/80 := by
  let k := ⌊80*r⌋₊
  have hr' : 0 ≤ r := by linarith [hr.1]
  have h₀ : (k:ℝ) ≤ 80*r := Nat.floor_le (by positivity)
  have h₁ : 80*r < (k:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : 63 < k
  · refine ⟨63, by norm_num, ?_, ?_⟩
    · have hh : (63:ℝ) < (k:ℝ) := by exact_mod_cast h
      linarith
    · norm_num; linarith [hr.2]
  · refine ⟨k, ⟨?_,by omega⟩, by linarith, by linarith⟩
    by_contra! hh
    have hh' : (k:ℝ) ≤ 39 := by exact_mod_cast (show k ≤ 39 by omega)
    linarith [hr.1]


theorem scalar_cubic {r y : ℝ} (hr : r ∈ Set.Icc (1/2) (4/5)) (hy : 0 ≤ y) :
    0 ≤ moment r + (moment r - moment (3*r))*y +
      (moment r - 2*moment (3*r) + moment (5*r))*y^2/2 +
      (moment r - 3*moment (3*r) + 3*moment (5*r) - moment (7*r))*y^3/6 := by
  obtain ⟨i,hi,hlr,hru⟩ := cell_cover hr
  have h := moment_bounds (l := (i:ℝ)/80) (u := ((i:ℝ)+1)/80)
    (by positivity) (by linarith [hr.1]) hlr hru
  obtain ⟨hA,hB,hC,hD⟩ := h
  obtain ⟨cA,cB,cC,cD⟩ := cap_enclosures i hi
  have hn : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have hpos := enclosed_cubic_pos i hi _ _ _ _ y hy
    (cA.trans (mul_le_mul_of_nonneg_right hA hn))
    ((mul_le_mul_of_nonneg_right hB hn).trans cB)
    (cC.trans (mul_le_mul_of_nonneg_right hC hn))
    (cD.trans (mul_le_mul_of_nonneg_right hD hn))
  linarith only [hpos]


end Mo360993

theorem Mo360993Full.scalar : OMA.R_mo_360993_R1.H3 := by
  intro r y hr hy
  exact Mo360993.scalar_cubic hr hy
end

theorem OMA.solution : OMA.R_mo_360993_R1.H3 := Mo360993Full.scalar
