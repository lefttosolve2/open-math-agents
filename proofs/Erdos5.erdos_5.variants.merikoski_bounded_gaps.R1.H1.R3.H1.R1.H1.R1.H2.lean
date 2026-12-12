import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Proof of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1.R1.H2
-- Adapted material (Apache-2.0, open-math-agents): proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean (L-function bounds),
-- proofs/Erdos375.erdos_375.variants.bounded_gap.lean, and proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean
-- (local zero count, copied verbatim; its notice follows). Comments were removed to fit the size limit.
/-
Local zero count adapted from the dependency closure of Zeta23.RvM.LocalCount at
https://github.com/anthropics/zeta-23-lean/tree/3635e74826a4c1fcece7d1cd2b6fa75e43a00510.
The original modules have been combined and unused declarations omitted.
Reflection preserves multiplicities and reduces the count to the right half-strip,
where a disk estimate controls the number of zeros. The final argument covers
the required absolute-height interval by three half-open counting windows.
Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set — fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 Marc Huisinga). None of these dependencies is included in this repository.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, notes, derived works, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a 'NOTICE' text file as part of its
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
      Contributor provides its Contributions) on an 'AS IS' BASIS,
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
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment format for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section
section
open Complex Filter LSeries Metric Set Topology
open Complex Filter LSeries Metric Set Topology
namespace BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs

end
end BVHeight
end

noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

theorem dirSeriesSummable_iff_real {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg hpos.le,
      div_eq_mul_inv]

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)

  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le

  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by

  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]

  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring

  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

end RHDirect.Stage3RealAnalyticLandau

noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace RHDirect.Stage5ZetaZeroFree
def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by

  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      ·
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    ·
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩

lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

end RHDirect.Stage5ZetaZeroFree
end

namespace W4AProof
open Complex Filter Metric Set Topology

lemma sum_order_le {g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hgc : g c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖g z‖ ≤ M) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ closedBall c r) :
    ∑ ρ ∈ S, ((analyticOrderAt g ρ).toNat : ℝ) ≤ Real.log (M / ‖g c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have key := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := g)
    (by rwa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hgc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at key
  refine le_trans ?_ key
  have hgr : AnalyticOnNhd ℂ g (closedBall c r) := hg.mono (closedBall_subset_closedBall hrR.le)
  have hDval : ∀ u ∈ closedBall c r,
      (MeromorphicOn.divisor g (closedBall c r)) u = ((analyticOrderAt g u).toNat : ℤ) := by
    intro u hu
    rw [MeromorphicOn.divisor_apply hgr.meromorphicOn hu, (hgr u hu).meromorphicOrderAt_eq]
    generalize analyticOrderAt g u = o
    induction o using ENat.recTopCoe with
    | top => simp
    | coe n => simp
  have hfin := (MeromorphicOn.divisor g (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hnn : ∀ u, 0 ≤ (MeromorphicOn.divisor g (closedBall c r)) u := by
    intro u
    by_cases hu : u ∈ closedBall c r
    · rw [hDval u hu]; exact Int.natCast_nonneg _
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hZ : ∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor g (closedBall c r)) u := by
    rw [finsum_eq_sum_of_support_subset _
      (show Function.support (fun u => (MeromorphicOn.divisor g (closedBall c r)) u) ⊆
        ↑(hfin.toFinset ∪ S) from fun u hu => Finset.mem_coe.mpr
          (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hu)))]
    calc ∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ))
        = ∑ ρ ∈ S, (MeromorphicOn.divisor g (closedBall c r)) ρ :=
          Finset.sum_congr rfl (fun ρ hρ => (hDval ρ (hS ρ hρ)).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun u _ _ => hnn u)
  have hZ' : ((∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ)) : ℤ) : ℝ) ≤
      ((∑ᶠ u, (MeromorphicOn.divisor g (closedBall c r)) u : ℤ) : ℝ) := by exact_mod_cast hZ
  push_cast at hZ'
  exact hZ'

lemma norm_L_center {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1 / 3 ≤ ‖χ.LFunction s‖ := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1, LSeries]
  set f : ℕ → ℂ := fun n => LSeries.term (fun n => χ n) s n with hf
  have hbd : ∀ n : ℕ, ‖f n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf, LSeries.term_zero]
    · have hn' : n ≠ 0 := hn.ne'
      rw [hf]
      simp only [LSeries.term_of_ne_zero hn', norm_div]
      rw [Complex.norm_natCast_cpow_of_pos hn, hs]
      have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by positivity)]
      calc ‖χ n‖ * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by gcongr
        _ = 1 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable) hbd
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hshift : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) :=
    (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have hnorm := tsum_of_norm_bounded hshift (fun n => hbd (n + 2))
  have hf0 : f 0 = 0 := by simp [hf, LSeries.term_zero]
  have hf1 : f 1 = 1 := by simp [hf, LSeries.term_of_ne_zero]
  rw [← hsplit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, zero_add] at hnorm ⊢
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h2 : Real.pi ^ 2 / 6 - (1 / ((0:ℕ) : ℝ) ^ 2 + 1 / ((1:ℕ) : ℝ) ^ 2) ≤ 2 / 3 := by
    norm_num
    nlinarith
  have h3 : ‖(1 : ℂ) + ∑' i, f (i + 2)‖ ≥ ‖(1 : ℂ)‖ - ‖∑' i, f (i + 2)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑' i, f (i + 2)))
    simpa [sub_neg_eq_add] using this
  simp only [norm_one] at h3
  linarith

lemma re_le_one_of_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (h : χ.LFunction ρ = 0) : ρ.re ≤ 1 := by
  by_contra hlt
  push Not at hlt
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) hlt.le h
  intro h1; rw [h1] at hlt; simp at hlt

lemma mem_ball_of_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} {t0 : ℝ}
    (h : χ.LFunction ρ = 0) (h1 : 1 / 2 ≤ ρ.re) (h2 : |ρ.im - t0| ≤ 1 / 2) :
    ρ ∈ closedBall (2 + I * t0 : ℂ) (8 / 5) := by
  have hr := re_le_one_of_zero χ h
  rw [mem_closedBall, dist_eq_norm]
  have hn : ‖ρ - (2 + I * t0 : ℂ)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t0) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sub_re, sub_im, mul_re, mul_im]; ring
  have h3 : (ρ.im - t0) ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp h2
    nlinarith
  have h4 : (ρ.re - 2) ^ 2 ≤ 9 / 4 := by nlinarith
  have : ‖ρ - (2 + I * t0 : ℂ)‖ ^ 2 ≤ (8 / 5) ^ 2 := by nlinarith
  exact le_of_sq_le_sq (by simpa using this) (by norm_num) |> fun h => by
    simpa using abs_le_of_sq_le_sq' this (by norm_num) |>.2

lemma window_core {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t0 : ℝ) {g : ℂ → ℂ} {M : ℝ}
    (hM1 : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (closedBall (2 + I * t0 : ℂ) (17 / 10)))
    (hgc : 1 / 3 ≤ ‖g (2 + I * t0 : ℂ)‖)
    (hb : ∀ z ∈ sphere (2 + I * t0 : ℂ) (17 / 10), ‖g z‖ ≤ M)
    (hord : ∀ ρ ∈ closedBall (2 + I * t0 : ℂ) (8 / 5), χ.LFunction ρ = 0 →
      (analyticOrderAt χ.LFunction ρ).toNat ≤ (analyticOrderAt g ρ).toNat)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t0| ≤ 1 / 2) :
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      Real.log (3 * M) / Real.log (17 / 16) := by
  have hgc0 : g (2 + I * t0 : ℂ) ≠ 0 := by
    intro h; rw [h] at hgc; norm_num at hgc
  have hmem : ∀ ρ ∈ S, ρ ∈ closedBall (2 + I * t0 : ℂ) (8 / 5) :=
    fun ρ hρ => mem_ball_of_zero χ (hS ρ hρ).1 (hS ρ hρ).2.1 (hS ρ hρ).2.2
  have h1 := sum_order_le (g := g) (r := 8 / 5) (R := 17 / 10) (M := M) (by norm_num)
    (by norm_num) hM1 hg hgc0 hb S hmem
  have h2 : ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      ∑ ρ ∈ S, ((analyticOrderAt g ρ).toNat : ℝ) :=
    Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hord ρ (hmem ρ hρ) (hS ρ hρ).1
  refine h2.trans (h1.trans ?_)
  have hlog : (0 : ℝ) < Real.log (17 / 10 / (8 / 5)) := Real.log_pos (by norm_num)
  have e : (17 / 10 : ℝ) / (8 / 5) = 17 / 16 := by norm_num
  rw [e] at hlog ⊢
  gcongr
  have hn : 0 < ‖g (2 + I * t0 : ℂ)‖ := norm_pos_iff.mpr hgc0
  rw [div_le_iff₀ hn]
  nlinarith

noncomputable def Sc : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ (-5 / 4 : ℝ)

lemma Sc_nonneg : 0 ≤ Sc := tsum_nonneg fun k => by positivity

lemma nonprin_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t0 : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t0| ≤ 1 / 2) :
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      Real.log (3 * ((4 + |t0|) * (q : ℝ) ^ 2 * Sc + 1)) / Real.log (17 / 16) := by
  have hdiff := BVHeight.characterLBlockSeries_differentiableOn t0 χ hχ
  have hanB : AnalyticOnNhd ℂ (BVHeight.characterLBlockSeries χ) (ball (2 + I * t0 : ℂ) (7 / 4)) :=
    hdiff.analyticOnNhd isOpen_ball
  have hcb : closedBall (2 + I * t0 : ℂ) (17 / 10) ⊆ ball (2 + I * t0 : ℂ) (7 / 4) :=
    closedBall_subset_ball (by norm_num)
  have hEq : ∀ z ∈ ball (2 + I * t0 : ℂ) (7 / 4),
      χ.LFunction z = BVHeight.characterLBlockSeries χ z :=
    fun z hz => BVHeight.LFunction_eq_characterLBlockSeries t0 χ hχ hz
  have hbound : ∀ z ∈ ball (2 + I * t0 : ℂ) (7 / 4),
      ‖BVHeight.characterLBlockSeries χ z‖ ≤ (4 + |t0|) * (q : ℝ) ^ 2 * Sc := by
    intro z hz
    have hsum := (BVHeight.characterLBlockMajorant_summable t0 q).hasSum
    have h := tsum_of_norm_bounded hsum
      (fun k => BVHeight.norm_characterLBlock_le t0 χ hχ k hz)
    have : ∑' k, BVHeight.characterLBlockMajorant t0 q k = (4 + |t0|) * (q : ℝ) ^ 2 * Sc := by
      unfold BVHeight.characterLBlockMajorant Sc
      rw [tsum_mul_left]
    rw [this] at h
    exact h
  have hc : (2 + I * t0 : ℂ) ∈ ball (2 + I * t0 : ℂ) (7 / 4) := mem_ball_self (by norm_num)
  have hre2 : (2 + I * t0 : ℂ).re = 2 := by simp
  refine window_core χ t0 (g := BVHeight.characterLBlockSeries χ)
    (M := (4 + |t0|) * (q : ℝ) ^ 2 * Sc + 1) ?_ (hanB.mono hcb) ?_ ?_ ?_ S hS
  · have : 0 ≤ (4 + |t0|) * (q : ℝ) ^ 2 * Sc := by
      have := Sc_nonneg; positivity
    linarith
  · rw [← hEq _ hc]; exact norm_L_center χ hre2
  · intro z hz
    have := hbound z (sphere_subset_closedBall.trans hcb hz |> fun h => by simpa using h)
    linarith
  · intro ρ hρ _
    have hρ' : ρ ∈ ball (2 + I * t0 : ℂ) (7 / 4) :=
      closedBall_subset_ball (by norm_num : (8 / 5 : ℝ) < 7 / 4) hρ
    have hev : χ.LFunction =ᶠ[nhds ρ] BVHeight.characterLBlockSeries χ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hρ') hEq
    rw [analyticOrderAt_congr hev]

lemma P_bound (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ q := by
  have h1 : ∀ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := by
    intro p hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
    have : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by simp; linarith)
    calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp; linarith
  have h2 : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) h1
  have h3 : 2 ^ q.primeFactors.card ≤ q := by
    have := Finset.pow_card_le_prod q.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact this.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
      (Nat.prod_primeFactors_dvd q))
  have h4 : ∏ p ∈ q.primeFactors, (2 : ℝ) = 2 ^ q.primeFactors.card := by simp
  rw [h4] at h2
  exact h2.trans (by exact_mod_cast h3)

lemma not_analyticAt_trivChar (q : ℕ) [NeZero q] :
    ¬ AnalyticAt ℂ (1 : DirichletCharacter ℂ q).LFunction 1 := by
  intro h
  have hc : ContinuousAt (1 : DirichletCharacter ℂ q).LFunction 1 := h.continuousAt
  have h1 : Tendsto (fun s : ℂ => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s) (nhds 1)
      (nhds (((1 : ℂ) - 1) * (1 : DirichletCharacter ℂ q).LFunction 1)) :=
    (continuousAt_id.sub continuousAt_const).mul hc
  have h2 := DirichletCharacter.LFunctionTrivChar_residue_one (N := q)
  have h3 := h1.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have h4 := tendsto_nhds_unique h2 h3
  have h5 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  simp only [Function.update_self] at h5
  apply h5
  rw [h4]; simp

lemma principal_bound (q : ℕ) [NeZero q] (t0 : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (2 + I * t0 : ℂ) (17 / 10)) :
    ‖DirichletCharacter.LFunctionTrivChar₁ q z‖ ≤ 60 * (q : ℝ) * (|t0| + 2) ^ 2 := by
  set a := |t0| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := by linarith
  rcases eq_or_ne z 1 with rfl | hz1
  · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
    have : ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) =
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 : ℂ))) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Complex.cpow_neg_one]
    rw [this]
    refine (P_bound q (by simp)).trans ?_
    have h4 : (4 : ℝ) ≤ (a + 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hq0]
  · have hdz : ‖z - (2 + I * t0 : ℂ)‖ ≤ 17 / 10 := by
      rw [mem_closedBall, dist_eq_norm] at hz; exact hz
    have hre : 3 / 10 ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - (2 + I * t0 : ℂ))
      simp only [sub_re, add_re, re_ofNat, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_zero, add_zero] at h
      have := (abs_le.mp (h.trans hdz)).1
      linarith
    have hc1 : ‖(2 + I * t0 : ℂ) - 1‖ ≤ 1 + a := by
      have : (2 + I * t0 : ℂ) - 1 = 1 + I * t0 := by ring
      rw [this]
      calc ‖(1 : ℂ) + I * t0‖ ≤ ‖(1 : ℂ)‖ + ‖I * (t0 : ℂ)‖ := norm_add_le _ _
        _ = 1 + a := by simp [ha]
    have hc0 : ‖(2 + I * t0 : ℂ)‖ ≤ 2 + a := by
      calc ‖(2 + I * t0 : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖I * (t0 : ℂ)‖ := norm_add_le _ _
        _ = 2 + a := by simp [ha]
    have hz1n : ‖z - 1‖ ≤ 3 + a := by
      calc ‖z - 1‖ = ‖(z - (2 + I * t0 : ℂ)) + ((2 + I * t0 : ℂ) - 1)‖ := by ring_nf
        _ ≤ ‖z - (2 + I * t0 : ℂ)‖ + ‖(2 + I * t0 : ℂ) - 1‖ := norm_add_le _ _
        _ ≤ 3 + a := by linarith
    have hzn : ‖z‖ ≤ 4 + a := by
      calc ‖z‖ = ‖(z - (2 + I * t0 : ℂ)) + (2 + I * t0 : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (2 + I * t0 : ℂ)‖ + ‖(2 + I * t0 : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 + a := by linarith
    have hre0 : 0 < z.re := by linarith
    have hEM := RHDirect.Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hre0 hz1
    have hI := RHDirect.Stage5ZetaZeroFree.norm_eulerMaclaurin_tail_le (a := 1) le_rfl hre0
    set I' := ∫ t in Ioi (1 : ℝ), ((RHDirect.Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) *
      (t : ℂ) ^ (-z - 1) with hI'
    have hI4 : ‖I'‖ ≤ 4 := by
      refine hI.trans ?_
      rw [Real.one_rpow, div_le_iff₀ hre0]
      linarith
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzeta : (z - 1) * riemannZeta z = 1 + (z - 1) * (1 - z * I') := by
      have : riemannZeta z = 1 / (z - 1) + (1 - z * I') := by rw [← hEM]; ring
      rw [this]; field_simp
    have hg : DirichletCharacter.LFunctionTrivChar₁ q z =
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * (1 + (z - 1) * (1 - z * I')) := by
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz1, ← hzeta]; ring
    rw [hg, norm_mul]
    have hP := P_bound q hre0
    have h1 : ‖1 + (z - 1) * (1 - z * I')‖ ≤ 1 + (3 + a) * (1 + (4 + a) * 4) := by
      calc ‖1 + (z - 1) * (1 - z * I')‖ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * I')‖ := norm_add_le _ _
        _ ≤ 1 + (3 + a) * (1 + (4 + a) * 4) := by
          rw [norm_one, norm_mul]
          have h2 : ‖1 - z * I'‖ ≤ 1 + (4 + a) * 4 := by
            calc ‖1 - z * I'‖ ≤ ‖(1 : ℂ)‖ + ‖z * I'‖ := norm_sub_le _ _
              _ ≤ 1 + (4 + a) * 4 := by
                rw [norm_one, norm_mul]
                have := mul_le_mul hzn hI4 (norm_nonneg _) (by linarith)
                linarith
          have := mul_le_mul hz1n h2 (norm_nonneg _) (by linarith)
          linarith
    calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ * ‖1 + (z - 1) * (1 - z * I')‖
        ≤ (q : ℝ) * (1 + (3 + a) * (1 + (4 + a) * 4)) :=
          mul_le_mul hP h1 (norm_nonneg _) hq0
      _ ≤ 60 * (q : ℝ) * (a + 2) ^ 2 := by
          have : 1 + (3 + a) * (1 + (4 + a) * 4) ≤ 60 * (a + 2) ^ 2 := by nlinarith
          nlinarith

lemma prin_count (q : ℕ) [NeZero q] (t0 : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, (1 : DirichletCharacter ℂ q).LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧
      |ρ.im - t0| ≤ 1 / 2) :
    ∑ ρ ∈ S, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) ≤
      Real.log (3 * (60 * (q : ℝ) * (|t0| + 2) ^ 2)) / Real.log (17 / 16) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hdiff := DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  have hc1 : (2 + I * t0 : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  refine window_core (1 : DirichletCharacter ℂ q) t0
    (g := DirichletCharacter.LFunctionTrivChar₁ q) (M := 60 * (q : ℝ) * (|t0| + 2) ^ 2)
    ?_ (fun z _ => hdiff.analyticAt z) ?_ ?_ ?_ S hS
  · have h4 : (4 : ℝ) ≤ (|t0| + 2) ^ 2 := by nlinarith [abs_nonneg t0]
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ q)]
  · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hc1]
    rw [norm_mul]
    have h1 : 1 ≤ ‖(2 + I * t0 : ℂ) - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp; norm_num
    have h2 := norm_L_center (1 : DirichletCharacter ℂ q) (s := (2 + I * t0 : ℂ)) (by simp)
    nlinarith [norm_nonneg ((1 : DirichletCharacter ℂ q).LFunction (2 + I * t0 : ℂ))]
  · intro z hz
    exact principal_bound q t0 (sphere_subset_closedBall hz)
  · intro ρ _ _
    rcases eq_or_ne ρ 1 with rfl | hρ1
    · rw [analyticOrderAt_of_not_analyticAt (not_analyticAt_trivChar q)]
      exact Nat.zero_le _
    · have hLan : AnalyticAt ℂ (1 : DirichletCharacter ℂ q).LFunction ρ := by
        refine DifferentiableOn.analyticAt (s := {(1 : ℂ)}ᶜ) ?_
          (isOpen_compl_singleton.mem_nhds hρ1)
        intro w hw
        have hw' : w ≠ 1 := hw
        exact (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) w
          (Or.inl hw')).differentiableWithinAt
      have hev : DirichletCharacter.LFunctionTrivChar₁ q =ᶠ[nhds ρ]
          fun s => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hρ1] with w hw
        simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw]
      have hA1 : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := analyticAt_id.sub analyticAt_const
      rw [analyticOrderAt_congr hev,
        show (fun s : ℂ => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s) =
          (fun s : ℂ => s - 1) * (1 : DirichletCharacter ℂ q).LFunction from rfl,
        analyticOrderAt_mul hA1 hLan]
      have h0 : analyticOrderAt (fun s : ℂ => s - 1) ρ = 0 :=
        (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1)
      simp [h0]

lemma window_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t0 : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t0| ≤ 1 / 2) :
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      Real.log (3 * ((2 * Sc + 61) * (q : ℝ) ^ 2 * (|t0| + 2) ^ 2)) / Real.log (17 / 16) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ha0 : 0 ≤ |t0| := abs_nonneg t0
  have hℓ : 0 < Real.log (17 / 16) := Real.log_pos (by norm_num)
  have hSc := Sc_nonneg
  have h4 : (4 : ℝ) ≤ (|t0| + 2) ^ 2 := by nlinarith
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ 2 * (|t0| + 2) ^ 2 := by nlinarith
  by_cases hχ : χ = 1
  · subst hχ
    refine (prin_count q t0 S hS).trans ?_
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hℓ.le
    have : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (|t0| + 2))]
  · refine (nonprin_count χ hχ t0 S hS).trans ?_
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hℓ.le
    have h5 : (4 + |t0|) * (q : ℝ) ^ 2 * Sc ≤ 2 * Sc * ((q : ℝ) ^ 2 * (|t0| + 2) ^ 2) := by
      have : (4 + |t0|) ≤ 2 * (|t0| + 2) ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (q : ℝ)) hSc)
      nlinarith
    nlinarith

end W4AProof

open W4AProof in
theorem W4A_local : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁ := by
  have hℓ : 0 < Real.log (17 / 16) := Real.log_pos (by norm_num)
  have hSc := Sc_nonneg
  set A : ℝ := Real.log (3 * (2 * Sc + 61)) + 2 * Real.log 2 with hA
  refine ⟨4 / Real.log (17 / 16) + 2 * |A| / Real.log (17 / 16) + 1, by positivity, ?_⟩
  intro q _ χ t S hS
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hL : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := Real.log_nonneg (by nlinarith)

  have hwin : ∀ t0 : ℝ, |t0 - t| ≤ 1 / 2 → ∀ S' : Finset ℂ,
      (∀ ρ ∈ S', χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t0| ≤ 1 / 2) →
      ∑ ρ ∈ S', ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        (A + 2 * Real.log ((q : ℝ) * (|t| + 2))) / Real.log (17 / 16) := by
    intro t0 ht S' hS'
    refine (window_count χ t0 S' hS').trans ?_
    refine div_le_div_of_nonneg_right ?_ hℓ.le
    have ha : |t0| ≤ |t| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub t0 t
      linarith
    have hb : (|t0| + 2) ≤ 2 * (|t| + 2) := by linarith
    have ht00 := abs_nonneg t0
    have hpos : 0 < (2 * Sc + 61) := by linarith
    have hq0 : (0 : ℝ) < q := by linarith
    have h1 : (2 * Sc + 61) * (q : ℝ) ^ 2 * (|t0| + 2) ^ 2 ≤
        (2 * Sc + 61) * (2 * 2 * ((q : ℝ) * (|t| + 2)) ^ 2) := by
      have h2 : (|t0| + 2) ^ 2 ≤ (2 * (|t| + 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hb 2
      calc (2 * Sc + 61) * (q : ℝ) ^ 2 * (|t0| + 2) ^ 2
          ≤ (2 * Sc + 61) * (q : ℝ) ^ 2 * (2 * (|t| + 2)) ^ 2 := by gcongr
        _ = (2 * Sc + 61) * (2 * 2 * ((q : ℝ) * (|t| + 2)) ^ 2) := by ring
    have hlog : Real.log (3 * ((2 * Sc + 61) * (q : ℝ) ^ 2 * (|t0| + 2) ^ 2)) ≤
        Real.log (3 * ((2 * Sc + 61) * (2 * 2 * ((q : ℝ) * (|t| + 2)) ^ 2))) :=
      Real.log_le_log (by positivity) (by linarith)
    have hqt : 0 < (q : ℝ) * (|t| + 2) := by positivity
    have hexp : Real.log (3 * ((2 * Sc + 61) * (2 * 2 * ((q : ℝ) * (|t| + 2)) ^ 2))) =
        Real.log (3 * (2 * Sc + 61)) + 2 * Real.log 2 +
          2 * Real.log ((q : ℝ) * (|t| + 2)) := by
      rw [show 3 * ((2 * Sc + 61) * (2 * 2 * ((q : ℝ) * (|t| + 2)) ^ 2)) =
          (3 * (2 * Sc + 61)) * (2 ^ 2 * ((q : ℝ) * (|t| + 2)) ^ 2) by ring]
      rw [Real.log_mul (x := 3 * (2 * Sc + 61)) (y := 2 ^ 2 * ((q : ℝ) * (|t| + 2)) ^ 2)
        (by positivity) (by positivity),
        Real.log_mul (x := 2 ^ 2) (y := ((q : ℝ) * (|t| + 2)) ^ 2) (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun ρ => ρ.im ≤ t)
    (fun ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ))
  have h1 := hwin (t - 1 / 2) (by rw [abs_le]; constructor <;> linarith) (S.filter (fun ρ => ρ.im ≤ t))
    (by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have := hS ρ hρ.1
      refine ⟨this.1, this.2.1, ?_⟩
      have h2 := abs_le.mp this.2.2
      rw [abs_le]; constructor <;> linarith [hρ.2])
  have h2 := hwin (t + 1 / 2) (by rw [abs_le]; constructor <;> linarith) (S.filter (fun ρ => ¬ ρ.im ≤ t))
    (by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have := hS ρ hρ.1
      refine ⟨this.1, this.2.1, ?_⟩
      have h2 := abs_le.mp this.2.2
      have h3 := not_le.mp hρ.2
      rw [abs_le]; constructor <;> linarith)
  rw [← hsplit]
  have hsum : (A + 2 * Real.log ((q : ℝ) * (|t| + 2))) / Real.log (17 / 16) +
      (A + 2 * Real.log ((q : ℝ) * (|t| + 2))) / Real.log (17 / 16) ≤
      (4 / Real.log (17 / 16) + 2 * |A| / Real.log (17 / 16) + 1) *
        Real.log ((q : ℝ) * (|t| + 2)) + (4 / Real.log (17 / 16) + 2 * |A| / Real.log (17 / 16) + 1) := by
    have e : (A + 2 * Real.log ((q : ℝ) * (|t| + 2))) / Real.log (17 / 16) +
        (A + 2 * Real.log ((q : ℝ) * (|t| + 2))) / Real.log (17 / 16) =
        2 * A / Real.log (17 / 16) + 4 / Real.log (17 / 16) * Real.log ((q : ℝ) * (|t| + 2)) := by
      field_simp; ring
    rw [e]
    have : 2 * A / Real.log (17 / 16) ≤ 2 * |A| / Real.log (17 / 16) :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self A]) hℓ.le
    have h3 : 0 ≤ 2 * |A| / Real.log (17 / 16) := by positivity
    have h4 : 0 ≤ 4 / Real.log (17 / 16) := by positivity
    nlinarith
  linarith
end
end

section
namespace W4BNS

open Finset Complex

lemma cpow_diff_le1 {s : ℂ} (hre : 0 < s.re) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ ‖s‖ * (y - x) * x ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst this
    simp at hre
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc x y) t :=
    (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Set.Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have : (-s - 1).re = -s.re - 1 := by simp
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by linarith)
  have hmv := (convex_Icc x y : Convex ℝ (Set.Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc _ ≤ (‖s‖ * x ^ (-s.re - 1)) * (y - x) := hmv
    _ = _ := by ring

lemma cpow_diff_le2 {s : ℂ} (hre : 0 < s.re) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re * (x ^ (-s.re) - y ^ (-s.re)) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst this
    simp at hre
  set b := s.re with hb
  have hpos : ∀ u : ℝ, x ≤ u → 0 < u := fun u hu => lt_of_lt_of_le zero_lt_one (hx.trans hu)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun u : ℝ => (u : ℂ) ^ (-s) - (x : ℂ) ^ (-s))
    (f' := fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (a := x) (b := y)
    (B := fun u : ℝ => ‖s‖ / b * (x ^ (-b) - u ^ (-b)))
    (B' := fun u : ℝ => ‖s‖ * u ^ (-b - 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · have := key (x := y) (Set.right_mem_Icc.mpr hxy)
    simpa [norm_sub_rev] using this
  · apply ContinuousOn.sub _ continuousOn_const
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (hpos u hu.1)) hs0).continuousAt.continuousWithinAt
  · intro u hu
    exact ((hasDerivAt_ofReal_cpow_const (ne_of_gt (hpos u hu.1)) hs0).sub_const _).hasDerivWithinAt
  · simp
  · intro u hu
    have : ContinuousAt (fun u : ℝ => u ^ (-b)) u := Real.continuousAt_rpow_const _ _ (Or.inl (hpos u hu.1).ne')
    exact (continuousAt_const.sub this |>.const_mul _).continuousWithinAt
  · intro u hu
    have hu0 := hpos u hu.1
    have h1 : HasDerivAt (fun u : ℝ => u ^ (-b)) ((-b) * u ^ (-b - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have h2 := ((h1.const_sub (x ^ (-b))).const_mul (‖s‖ / b))
    have hbne : b ≠ 0 := hre.ne'
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    field_simp
  · intro u hu
    have hu0 := hpos u hu.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have : (-s - 1).re = -b - 1 := by simp [hb]
    rw [this]

section moll

noncomputable def cf (X x n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), (ArithmeticFunction.moebius m : ℂ)

theorem cf_norm_le (X x n : ℕ) : ‖cf X x n‖ ≤ n.divisors.card := by
  unfold cf
  calc _ ≤ ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), ‖(ArithmeticFunction.moebius m : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        have := ArithmeticFunction.abs_moebius_le_one (n := m)
        have h2 : ‖(ArithmeticFunction.moebius m : ℂ)‖ = |((ArithmeticFunction.moebius m : ℤ) : ℝ)| := by
          simp
        rw [h2]
        exact_mod_cast this
    _ ≤ n.divisors.card := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _

lemma cf_small (X x n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) (hXx : X ≤ x) :
    cf X x n = if n = 1 then 1 else 0 := by
  unfold cf
  have : n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x) = n.divisors := by
    apply filter_true_of_mem
    intro m hm
    have hm' := Nat.mem_divisors.mp hm
    have h1 : m ≤ n := Nat.le_of_dvd (by omega) hm'.1
    exact ⟨by omega, le_trans (Nat.div_le_self _ _) (by omega)⟩
  rw [this]
  have h := ArithmeticFunction.coe_mul_zeta_apply (R := ℤ) (f := ArithmeticFunction.moebius) (x := n)
  have h2 : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ArithmeticFunction.one_apply]
  rw [h2] at h
  have h3 : (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℂ)) = (((∑ m ∈ n.divisors, ArithmeticFunction.moebius m : ℤ)) : ℂ) := by
    push_cast; rfl
  rw [h3, ← h]
  split_ifs <;> simp

theorem mollify_identity (g : ℕ → ℂ) (hg : ∀ m k, g (m * k) = g m * g k) (hg1 : g 1 = 1)
    (X x : ℕ) (hX : 1 ≤ X) (hXx : X ≤ x) :
    (∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * g m) *
        (∑ k ∈ Icc 1 x, g k) =
      1 + ∑ n ∈ Ioc X (X * x), cf X x n * g n := by
  have hmain : (∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * g m) *
        (∑ k ∈ Icc 1 x, g k) = ∑ n ∈ Icc 1 (X * x), cf X x n * g n := by
    rw [sum_mul_sum, ← sum_product']
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Icc 1 (X * x))]
    · apply sum_congr rfl
      intro n hn
      unfold cf
      rw [sum_mul]
      symm
      apply sum_nbij' (fun m => (m, n / m)) (fun p => p.1)
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hm ⊢
        obtain ⟨⟨hmn, hn0⟩, hmX, hnx⟩ := hm
        have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
        refine ⟨⟨⟨?_, hmX⟩, ?_, ?_⟩, ?_⟩
        · omega
        · have := Nat.div_pos (Nat.le_of_dvd (by omega) hmn) hm0
          omega
        · exact hnx
        · exact Nat.mul_div_cancel' hmn
      · intro p hp
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hp ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
        try simp only at h5
        have hn0 : n ≠ 0 := by
          have := mem_Icc.mp hn
          omega
        refine ⟨⟨⟨p.2, by rw [← h5]⟩, hn0⟩, h2, ?_⟩
        have : n / p.1 = p.2 := by
          rw [← h5]
          exact Nat.mul_div_cancel_left _ (by omega : 0 < p.1)
        rw [this]; exact h4
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors] at hm
        rfl
      · intro p hp
        simp only [mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
        try simp only at h5 ⊢
        ext
        · rfl
        · simp only
          rw [← h5]
          exact (Nat.mul_div_cancel_left _ (by omega : 0 < p.1))
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hm
        obtain ⟨⟨hmn, hn0⟩, hmX, hnx⟩ := hm
        simp only
        have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
        have hk : g n = g m * g (n / m) := by
          rw [← hg, Nat.mul_div_cancel' hmn]
        rw [mul_assoc, ← hk]
    · intro p hp
      simp only [mem_product, mem_Icc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), Nat.mul_le_mul h2 h4⟩
  rw [hmain]
  have hsplit : Icc 1 (X * x) = Icc 1 X ∪ Ioc X (X * x) := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]
    have : x ≥ 1 := by omega
    have : X ≤ X * x := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsplit, sum_union]
  · congr 1
    rw [sum_congr rfl (fun n hn => by rw [cf_small X x n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hXx])]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq' (Icc 1 X) 1]
    simp [hX, hg1]
  · rw [disjoint_left]
    intro n h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2
    omega

end moll

section chars

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

noncomputable def A (N : ℕ) : ℂ := ∑ k ∈ range N, χ ((k + 1 : ℕ) : ZMod q)

lemma finEquiv_eq (i : Fin q) : ZMod.finEquiv q i = ((i : ℕ) : ZMod q) := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  simp only [ZMod.finEquiv]
  exact (Fin.cast_val_eq_self i).symm

lemma block_sum_zero (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range q, χ ((a + k : ℕ) : ZMod q) = 0 := by
  rw [Finset.sum_range]
  have h := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← h]
  refine Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft (a : ZMod q))) _ _ ?_
  intro i
  simp [finEquiv_eq]

lemma A_add_period (hχ : χ ≠ 1) (N : ℕ) : A χ (N + q) = A χ N := by
  unfold A
  rw [Finset.sum_range_add]
  have := block_sum_zero χ hχ (N + 1)
  have e : ∑ x ∈ range q, χ ((N + x + 1 : ℕ) : ZMod q) = ∑ k ∈ range q, χ ((N + 1 + k : ℕ) : ZMod q) :=
    Finset.sum_congr rfl (fun k _ => by congr 2; ring)
  rw [e, this, add_zero]

lemma norm_A_le (hχ : χ ≠ 1) (N : ℕ) : ‖A χ N‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < q
    · unfold A
      calc _ ≤ ∑ k ∈ range N, ‖χ ((k + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range N, (1 : ℝ) := Finset.sum_le_sum (fun k _ => χ.norm_le_one _)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + q := ⟨N - q, by omega⟩
      rw [A_add_period χ hχ]
      exact ih M (by have := NeZero.pos q; omega)

omit [NeZero q] in

lemma abel_finite (s : ℂ) (N : ℕ) :
    ∑ k ∈ range N, χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-s) =
      A χ N * ((N + 1 : ℕ) : ℂ) ^ (-s) +
      ∑ n ∈ range N, A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have : A χ (N + 1) = A χ N + χ ((N + 1 : ℕ) : ZMod q) := by
      unfold A; rw [Finset.sum_range_succ]
    rw [this]
    have e1 : ((N + 1 + 1 : ℕ) : ℂ) = ((N + 2 : ℕ) : ℂ) := rfl
    rw [e1]
    ring

noncomputable def Phi (s : ℂ) : ℂ :=
  ∑' n : ℕ, A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

lemma norm_term_le (hχ : χ ≠ 1) {s : ℂ} (hre : 0 < s.re) (n : ℕ) :
    ‖A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      q * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  rw [norm_mul]
  have h1 := cpow_diff_le1 hre (x := ((n : ℝ) + 1)) (y := ((n : ℝ) + 2)) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) (by linarith)
  have e1 : (((n + 1 : ℕ) : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (((n + 2 : ℕ) : ℂ)) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2]
  have h2 : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
  rw [h2, mul_one] at h1
  calc _ ≤ (q : ℝ) * (‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) :=
        mul_le_mul (norm_A_le χ hχ _) h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma summable_shift (c : ℝ) (hc : 1 < c) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-c)) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-c)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have := (summable_nat_add_iff 1).mpr hp
  refine this.congr (fun n => ?_)
  simp

lemma phi_diffAt (hχ : χ ≠ 1) {s0 : ℂ} (hre : 0 < s0.re) : DifferentiableAt ℂ (Phi χ) s0 := by
  set δ := s0.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ‖s0‖ + 1 with hR
  set V : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} with hV
  have hVo : IsOpen V := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt continuous_norm continuous_const
  have hs0V : s0 ∈ V := by
    refine ⟨by simp only [hδ]; linarith, by simp [hR]⟩
  have hsum : Summable (fun n : ℕ => (q : ℝ) * R * ((n : ℝ) + 1) ^ (-(δ + 1))) :=
    (summable_shift (δ + 1) (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun s => ∑' n : ℕ, A χ (n + 1) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum ?_ hVo ?_
    · intro n s _
      have hx : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hy : (((n + 2 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
        ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul _
    · intro n s hs
      have hre' : 0 < s.re := by have := hs.1; linarith
      refine (norm_term_le χ hχ hre' n).trans ?_
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have h3 : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn (by have := hs.1; linarith)
      have h4 : ‖s‖ ≤ R := hs.2.le
      calc (q : ℝ) * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)
          ≤ (q : ℝ) * R * ((n : ℝ) + 1) ^ (-(δ + 1)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3
              (by positivity) (by positivity)
        _ = _ := rfl
  exact (hd.differentiableAt (hVo.mem_nhds hs0V))

lemma phi_summable (hχ : χ ≠ 1) {s : ℂ} (hre : 0 < s.re) :
    Summable (fun n : ℕ => A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded ((summable_shift (s.re + 1) (by linarith)).mul_left ((q : ℝ) * ‖s‖))
    (fun n => ?_)
  have := norm_term_le χ hχ hre n
  have e : -(s.re + 1) = -s.re - 1 := by ring
  rw [e]
  exact this

lemma L_eq_phi_of_one_lt (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : χ.LFunction s = Phi χ s := by
  have hN : q ≠ 1 := by
    rintro rfl
    exact hχ (Subsingleton.elim _ _)
  have hre : 0 < s.re := by linarith
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by simpa using χ.map_zero' hN
  have hsumm := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have h1 : Filter.Tendsto (fun n => ∑ i ∈ range n, LSeries.term (fun n => χ ↑n) s i) Filter.atTop
      (nhds (χ.LFunction s)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact hsumm.hasSum.tendsto_sum_nat
  have h1' : Filter.Tendsto (fun N : ℕ => ∑ k ∈ range N, χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop (nhds (χ.LFunction s)) := by
    have h2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
    refine h2.congr (fun N => ?_)
    rw [Finset.sum_range_succ']
    simp only [LSeries.term_zero, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
  have h3 : Filter.Tendsto (fun N : ℕ => A χ N * ((N + 1 : ℕ) : ℂ) ^ (-s)) Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun N : ℕ => (q : ℝ) * ((N : ℝ) + 1) ^ (-s.re)) Filter.atTop (nhds 0) := by
      have h4 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h5 := (tendsto_rpow_neg_atTop hre).comp h4
      simpa using h5.const_mul (q : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hb
    rw [norm_mul]
    have e : ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ = ((N : ℝ) + 1) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N)]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (norm_A_le χ hχ N) (by positivity)
  have h6 := h1'.sub h3
  have h7 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N,
      A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) Filter.atTop
      (nhds (Phi χ s)) := (phi_summable χ hχ hre).hasSum.tendsto_sum_nat
  have h8 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N,
      A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) Filter.atTop
      (nhds (χ.LFunction s - 0)) := by
    refine h6.congr (fun N => ?_)
    rw [abel_finite χ s N]; ring
  rw [sub_zero] at h8
  exact tendsto_nhds_unique h8 h7

lemma L_eq_phi (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : χ.LFunction s = Phi χ s := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (χ.LFunction) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have hP : AnalyticOnNhd ℂ (Phi χ) U := by
    have : DifferentiableOn ℂ (Phi χ) U := fun w hw => (phi_diffAt χ hχ hw).differentiableWithinAt
    exact this.analyticOnNhd hUo
  have hconv : Convex ℝ U := by
    intro a ha b hb c d hc hd hcd
    simp only [hU, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at *
    rcases hc.eq_or_lt with h | h
    · have : d = 1 := by linarith
      subst this; rw [← h]; linarith
    · have := mul_pos h ha
      have := mul_nonneg hd hb.le
      linarith
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have heq : χ.LFunction =ᶠ[nhds (2 : ℂ)] Phi χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    exact L_eq_phi_of_one_lt χ hχ hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hP hconv.isPreconnected h2 heq hs

lemma norm_term_le2 (hχ : χ ≠ 1) {s : ℂ} (hre : 0 < s.re) (n : ℕ) :
    ‖A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      q * (‖s‖ / s.re) * (((n : ℝ) + 1) ^ (-s.re) - ((n : ℝ) + 2) ^ (-s.re)) := by
  rw [norm_mul]
  have h1 := cpow_diff_le2 hre (x := ((n : ℝ) + 1)) (y := ((n : ℝ) + 2)) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) (by linarith)
  have e1 : (((n + 1 : ℕ) : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (((n + 2 : ℕ) : ℂ)) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2]
  calc _ ≤ (q : ℝ) * (‖s‖ / s.re * (((n : ℝ) + 1) ^ (-s.re) - ((n : ℝ) + 2) ^ (-s.re))) :=
        mul_le_mul (norm_A_le χ hχ _) h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem trunc_bound (hχ : χ ≠ 1) {s : ℂ} (hre : 0 < s.re) (Y : ℕ) :
    ‖χ.LFunction s - ∑ k ∈ range Y, χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      q * ((Y : ℝ) + 1) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  set f : ℕ → ℂ := fun n => A χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) with hf
  have hsum := phi_summable χ hχ hre
  have hPhi : χ.LFunction s = ∑' n, f n := L_eq_phi χ hχ hre
  have hsplit := hsum.sum_add_tsum_nat_add Y
  have hab := abel_finite χ s Y
  have hid : χ.LFunction s - ∑ k ∈ range Y, χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-s) =
      ∑' n, f (n + Y) - A χ Y * ((Y + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [hPhi, hab, ← hsplit]
    ring
  rw [hid]
  have hA : ‖A χ Y * ((Y + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ q * ((Y : ℝ) + 1) ^ (-s.re) := by
    rw [norm_mul]
    have e : ‖((Y + 1 : ℕ) : ℂ) ^ (-s)‖ = ((Y : ℝ) + 1) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos Y)]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (norm_A_le χ hχ Y) (by positivity)
  have hT : ‖∑' n, f (n + Y)‖ ≤ q * ((Y : ℝ) + 1) ^ (-s.re) * (‖s‖ / s.re) := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (hsum.comp_injective (add_left_injective Y)).norm
    · refine Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) (fun N => ?_)
      have hb : ∀ n ∈ range N, ‖f (n + Y)‖ ≤ q * (‖s‖ / s.re) *
          ((((n + Y : ℕ) : ℝ) + 1) ^ (-s.re) - (((n + Y : ℕ) : ℝ) + 2) ^ (-s.re)) :=
        fun n _ => norm_term_le2 χ hχ hre (n + Y)
      refine (Finset.sum_le_sum hb).trans ?_
      rw [← Finset.mul_sum]
      have htel : ∀ M : ℕ, ∑ n ∈ range M, ((((n + Y : ℕ) : ℝ) + 1) ^ (-s.re) -
          (((n + Y : ℕ) : ℝ) + 2) ^ (-s.re)) =
          ((Y : ℝ) + 1) ^ (-s.re) - (((M + Y : ℕ) : ℝ) + 1) ^ (-s.re) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          have : (((M + 1 + Y : ℕ) : ℝ) + 1) = (((M + Y : ℕ) : ℝ) + 2) := by push_cast; ring
          rw [this]; ring
      rw [htel N]
      have h0 : 0 ≤ (((N + Y : ℕ) : ℝ) + 1) ^ (-s.re) := by positivity
      have h00 : 0 ≤ q * (‖s‖ / s.re) := by positivity
      nlinarith [mul_nonneg h00 h0]
  calc _ ≤ ‖∑' n, f (n + Y)‖ + ‖A χ Y * ((Y + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ _ := by nlinarith

end chars

lemma icc_range (f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_rpow_le (X : ℕ) : ∑ m ∈ Icc 1 X, (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 6 * (X : ℝ) ^ (1 / 6 : ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hz : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
    set z : ℝ := ((X + 1 : ℕ) : ℝ) with hzdef
    have hXz : (X : ℝ) = z * (1 + (-(1 / z))) := by
      rw [hzdef]; push_cast; field_simp; ring
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / z)) (by
      have : 1 / z ≤ 1 := by
        rw [div_le_one hz]; rw [hzdef]; push_cast; linarith [(Nat.cast_nonneg X : (0:ℝ) ≤ X)]
      linarith) (p := 1 / 6) (by norm_num) (by norm_num)
    have h1 : (X : ℝ) ^ (1 / 6 : ℝ) = z ^ (1 / 6 : ℝ) * (1 + (-(1 / z))) ^ (1 / 6 : ℝ) := by
      have : (0 : ℝ) ≤ 1 + (-(1 / z)) := by
        have : 1 / z ≤ 1 := by
          rw [div_le_one hz]; rw [hzdef]; push_cast; linarith [(Nat.cast_nonneg X : (0:ℝ) ≤ X)]
        linarith
      rw [hXz, Real.mul_rpow hz.le this]

    have h2 : z ^ (-(5 / 6 : ℝ)) = z ^ (1 / 6 : ℝ) * (1 / z) := by
      have e : (1 / z) = z ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      rw [e, ← Real.rpow_add hz]
      norm_num
    have hzp : 0 ≤ z ^ (1 / 6 : ℝ) := by positivity
    have h3 : (X : ℝ) ^ (1 / 6 : ℝ) ≤ z ^ (1 / 6 : ℝ) * (1 + 1 / 6 * (-(1 / z))) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left hb hzp
    calc _ ≤ 6 * (X : ℝ) ^ (1 / 6 : ℝ) + z ^ (-(5 / 6 : ℝ)) := by
          have : ((X + 1 : ℕ) : ℝ) ^ (-(5 / 6 : ℝ)) = z ^ (-(5 / 6 : ℝ)) := rfl
          linarith
      _ ≤ _ := by
          rw [h2]
          have : (X : ℝ) ^ (1 / 6 : ℝ) ≤ z ^ (1 / 6 : ℝ) - z ^ (1 / 6 : ℝ) * (1 / 6) * (1 / z) := by
            nlinarith [h3]
          nlinarith [this]

lemma mcoef_zero_of_large (X n : ℕ) (hn : X * X ^ 2 < n) : (∑ d ∈ n.divisors.filter
    (fun d => d ≤ X ∧ n / d ≤ X ^ 2), (ArithmeticFunction.moebius d : ℤ)) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  exfalso
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, hn0⟩, hdX, hdY⟩ := hd
  have : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
  have : d * (n / d) ≤ X * X ^ 2 := Nat.mul_le_mul hdX hdY
  omega

lemma sum_Ioc_dyadic (f : ℕ → ℂ) (a J : ℕ) :
    ∑ n ∈ Ioc a (a * 2 ^ J), f n = ∑ j ∈ range J, ∑ n ∈ Ioc (a * 2 ^ j) (a * 2 ^ (j + 1)), f n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ioc_consecutive]
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))

section chars2

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma cf_eq_mcoef_aux (X n : ℕ) :
    cf X (X ^ 2) n = ((∑ d ∈ n.divisors.filter (fun d => d ≤ X ∧ n / d ≤ X ^ 2),
      (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) := by
  unfold cf
  push_cast
  rfl

lemma detect_P (hχ : χ ≠ 1) (T : ℝ) (hT : 2 ≤ T) (hqT : 10000 ≤ (q : ℝ) * T) (ρ : ℂ)
    (hρ : χ.LFunction ρ = 0) (hβ : 5 / 6 ≤ ρ.re) (hγ : |ρ.im| ≤ T) :
    1 / 2 ≤ ‖∑ n ∈ Ioc ⌈(q : ℝ) * T⌉₊ (⌈(q : ℝ) * T⌉₊ * ⌈(q : ℝ) * T⌉₊ ^ 2),
      cf ⌈(q : ℝ) * T⌉₊ (⌈(q : ℝ) * T⌉₊ ^ 2) n * (χ (n : ZMod q) * (n : ℂ) ^ (-ρ))‖ := by
  set X := ⌈(q : ℝ) * T⌉₊ with hX
  have hqTX : (q : ℝ) * T ≤ X := Nat.le_ceil _
  have hX4 : (10000 : ℝ) ≤ X := hqT.trans hqTX
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hre : 0 < ρ.re := by linarith
  set a : ℝ := (X : ℝ) with ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith

  have ht := trunc_bound χ hχ hre (X ^ 2)
  rw [hρ, zero_sub, norm_neg] at ht
  set g : ℕ → ℂ := fun n => χ (n : ZMod q) * (n : ℂ) ^ (-ρ) with hg
  have hS : ∑ k ∈ Icc 1 (X ^ 2), g k =
      ∑ k ∈ range (X ^ 2), χ ((k + 1 : ℕ) : ZMod q) * ((k + 1 : ℕ) : ℂ) ^ (-ρ) :=
    icc_range g (X ^ 2)
  have hE : ‖∑ k ∈ Icc 1 (X ^ 2), g k‖ ≤ q * (((X ^ 2 : ℕ) : ℝ) + 1) ^ (-ρ.re) * (1 + ‖ρ‖ / ρ.re) := by
    rw [hS]; exact ht

  have hM : ‖∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * g m‖ ≤ 6 * a ^ (1 / 6 : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun m hm => ?_)).trans (sum_rpow_le X))
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 : ‖g m‖ ≤ (m : ℝ) ^ (-(5 / 6 : ℝ)) := by
      simp only [hg]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
      calc _ ≤ 1 * (m : ℝ) ^ (-ρ).re := by
            apply mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)
        _ ≤ _ := by
            rw [one_mul, Complex.neg_re]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
    calc _ ≤ 1 * (m : ℝ) ^ (-(5 / 6 : ℝ)) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _

  have hnum : ‖∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * g m‖ *
      ‖∑ k ∈ Icc 1 (X ^ 2), g k‖ ≤ 1 / 2 := by
    have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hβ0 : 0 < ρ.re := hre
    have hpow1 : (((X ^ 2 : ℕ) : ℝ) + 1) ^ (-ρ.re) ≤ a ^ (-(5 / 3 : ℝ)) := by
      have h1 : (((X ^ 2 : ℕ) : ℝ) + 1) ^ (-ρ.re) ≤ (a ^ 2) ^ (-ρ.re) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith)
        linarith
      have h2 : (a ^ 2) ^ (-ρ.re) ≤ (a ^ 2) ^ (-(5 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
      have h3 : (a ^ 2) ^ (-(5 / 6 : ℝ)) = a ^ (-(5 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
      linarith
    have hnorm : 1 + ‖ρ‖ / ρ.re ≤ 11 / 5 * T := by
      have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      rw [abs_of_pos hre] at h1
      have h2 : ‖ρ‖ / ρ.re ≤ 1 + T / ρ.re := by
        rw [div_le_iff₀ hre, add_mul, one_mul, div_mul_cancel₀ _ hre.ne']
        linarith
      have h3 : T / ρ.re ≤ 6 / 5 * T := by
        rw [div_le_iff₀ hre]; nlinarith
      linarith
    have hEb : ‖∑ k ∈ Icc 1 (X ^ 2), g k‖ ≤ 11 / 5 * a ^ (-(2 / 3 : ℝ)) := by
      refine hE.trans ?_
      have h4 : (q : ℝ) * (((X ^ 2 : ℕ) : ℝ) + 1) ^ (-ρ.re) * (1 + ‖ρ‖ / ρ.re) ≤
          (q : ℝ) * a ^ (-(5 / 3 : ℝ)) * (11 / 5 * T) := by
        have hpos : 0 ≤ 1 + ‖ρ‖ / ρ.re := by positivity
        calc _ ≤ (q : ℝ) * a ^ (-(5 / 3 : ℝ)) * (1 + ‖ρ‖ / ρ.re) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hqnn) hpos
          _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
      refine h4.trans ?_
      have h5 : a * a ^ (-(5 / 3 : ℝ)) = a ^ (-(2 / 3 : ℝ)) := by
        have : a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        calc a * a ^ (-(5 / 3 : ℝ)) = a ^ (1 : ℝ) * a ^ (-(5 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add ha0]; norm_num
      have hpp : 0 ≤ a ^ (-(5 / 3 : ℝ)) := by positivity
      calc (q : ℝ) * a ^ (-(5 / 3 : ℝ)) * (11 / 5 * T) = 11 / 5 * (((q : ℝ) * T) * a ^ (-(5 / 3 : ℝ))) := by ring
        _ ≤ 11 / 5 * (a * a ^ (-(5 / 3 : ℝ))) := by
            gcongr
        _ = _ := by rw [h5]
    have h6 : a ^ (1 / 6 : ℝ) * a ^ (-(2 / 3 : ℝ)) = a ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    have h7 : a ^ (-(1 / 2 : ℝ)) ≤ 1 / 100 := by
      have : (100 : ℝ) ≤ a ^ (1 / 2 : ℝ) := by
        have h8 : ((10000 : ℝ)) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
        have h9 : ((10000 : ℝ)) ^ (1 / 2 : ℝ) = 100 := by
          rw [← Real.sqrt_eq_rpow, show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      rw [Real.rpow_neg ha0.le]
      have hpos : (0 : ℝ) < a ^ (1 / 2 : ℝ) := by positivity
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    calc _ ≤ (6 * a ^ (1 / 6 : ℝ)) * (11 / 5 * a ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul hM hEb (norm_nonneg _) (by positivity)
      _ = 66 / 5 * (a ^ (1 / 6 : ℝ) * a ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ 1 / 2 := by rw [h6]; nlinarith
  have hmult : ∀ m k, g (m * k) = g m * g k := by
    intro m k
    simp only [hg]
    push_cast
    rw [map_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hid := mollify_identity g hmult (by simp [hg]) X (X ^ 2) hX1
    (by nlinarith [hX1] : X ≤ X ^ 2)
  set P := ∑ n ∈ Ioc X (X * X ^ 2), cf X (X ^ 2) n * g n with hP
  have h1 : ‖1 + P‖ ≤ 1 / 2 := by
    rw [← hid, norm_mul]; exact hnum
  have h2 : (1 : ℝ) ≤ ‖1 + P‖ + ‖P‖ := by
    calc (1 : ℝ) = ‖(1 + P) - P‖ := by simp
      _ ≤ ‖1 + P‖ + ‖P‖ := norm_sub_le _ _
  have h3 : 1 / 2 ≤ ‖P‖ := by linarith
  exact h3

end chars2

end W4BNS

def mcoef (X n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ X ∧ n / d ≤ X ^ 2), (ArithmeticFunction.moebius d : ℤ)

theorem W4B_detect : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (T σ : ℝ), 2 ≤ T → 5 / 6 ≤ σ → 10000 ≤ (q : ℝ) * T →
    ∀ ρ : ℂ, χ.LFunction ρ = 0 → σ ≤ ρ.re → |ρ.im| ≤ T →
      ∃ j ∈ Finset.range (3 * Nat.log 2 ⌈(q : ℝ) * T⌉₊ + 3),
        1 / (6 * (Nat.log 2 ⌈(q : ℝ) * T⌉₊ : ℝ) + 6) ≤
          ‖∑ n ∈ Finset.Ioc (⌈(q : ℝ) * T⌉₊ * 2 ^ j) (⌈(q : ℝ) * T⌉₊ * 2 ^ (j + 1)),
            (mcoef ⌈(q : ℝ) * T⌉₊ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ := by
  intro q _ χ hχ T σ hT hσ hqT ρ hρ hβ hγ
  have hP := W4BNS.detect_P χ hχ T hT hqT ρ hρ (hσ.trans hβ) hγ
  set X := ⌈(q : ℝ) * T⌉₊ with hX
  set L := Nat.log 2 X with hL
  have hX4 : (10000 : ℝ) ≤ X := hqT.trans (Nat.le_ceil _)
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  set J := 3 * L + 3 with hJ
  have hXlt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hle : X * X ^ 2 ≤ X * 2 ^ J := by
    apply Nat.mul_le_mul_left
    calc X ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hXlt.le 2
      _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
  set f : ℕ → ℂ := fun n => (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) with hf
  have e1 : ∑ n ∈ Finset.Ioc X (X * X ^ 2), W4BNS.cf X (X ^ 2) n * (χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) =
      ∑ n ∈ Finset.Ioc X (X * X ^ 2), f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [W4BNS.cf_eq_mcoef_aux]
    simp only [hf, mcoef]
    ring
  have e2 : ∑ n ∈ Finset.Ioc (X * X ^ 2) (X * 2 ^ J), f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := (Finset.mem_Ioc.mp hn).1
    have : mcoef X n = 0 := W4BNS.mcoef_zero_of_large X n hn'
    simp [hf, this]
  have e3 : ∑ n ∈ Finset.Ioc X (X * 2 ^ J), f n = ∑ n ∈ Finset.Ioc X (X * X ^ 2), f n := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.le_mul_of_pos_right _ (by positivity)) hle, e2, add_zero]
  rw [e1, ← e3, W4BNS.sum_Ioc_dyadic] at hP
  by_contra hcon
  push_neg at hcon
  have hLpos : (0 : ℝ) < 6 * (L : ℝ) + 6 := by positivity
  have hlt : ∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ioc (X * 2 ^ j) (X * 2 ^ (j + 1)), f n‖ <
      ∑ _j ∈ Finset.range J, 1 / (6 * (L : ℝ) + 6) :=
    Finset.sum_lt_sum_of_nonempty (by simp [hJ]) (fun j hj => hcon j hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hJ' : (J : ℝ) = 3 * L + 3 := by simp [hJ]
  rw [hJ'] at hlt
  have : (3 * (L : ℝ) + 3) * (1 / (6 * (L : ℝ) + 6)) = 1 / 2 := by
    field_simp; ring
  have h5 := (norm_sum_le _ _).trans_lt hlt |>.le
  have := hP.trans ((norm_sum_le _ _))
  linarith
end

section
lemma w4d_orth (q : ℕ) [NeZero q] (m n : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ m * star (χ n) =
      if IsUnit n ∧ m = n then (q.totient : ℂ) else 0 := by
  by_cases hn : IsUnit n
  · obtain ⟨u, rfl⟩ := hn
    have h1 : ∀ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) = χ ((u : ZMod q)⁻¹) := by
      intro χ
      rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    simp only [h1]
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := q) (a := (u : ZMod q)) u.isUnit m
    simp only [mul_comm (_ : ℂ) _] at this ⊢
    rw [this]
    simp only [u.isUnit, true_and]
    simp only [eq_comm]
  · have : ∀ χ : DirichletCharacter ℂ q, χ n = 0 := fun χ => χ.map_nonunit hn
    simp [this, hn]

lemma w4d_pt (q : ℕ) [NeZero q] (x : ℕ → ℂ) (I : Finset ℕ) :
    ((∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ I, x n * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        (if IsUnit (n : ZMod q) ∧ (m : ZMod q) = n then x m * (starRingEnd ℂ) (x n) else 0) := by
  push_cast
  have h1 : ∀ χ : DirichletCharacter ℂ q, ((‖∑ n ∈ I, x n * χ (n : ZMod q)‖ : ℝ) : ℂ) ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I, (x m * (starRingEnd ℂ) (x n)) * (χ (m : ZMod q) * star (χ (n : ZMod q))) := by
    intro χ
    rw [← Complex.mul_conj']
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [Complex.star_def]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, w4d_orth]
  split_ifs <;> simp [mul_comm]

lemma w4d_harmsum (q N : ℕ) (hq : 0 < q) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * q) ≤ (1 + Real.log N) / q := by
  have h := harmonic_le_one_add_log N
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
    simp [harmonic]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * q)
      = (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) / q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    _ ≤ (1 + Real.log N) / q := by
        rw [← h2]
        exact div_le_div_of_nonneg_right h hq'.le

lemma w4d_harm (q N : ℕ) (hq : 0 < q) (x : ℤ) (T : Finset ℤ)
    (hT : ∀ y ∈ T, y ≠ x ∧ (q : ℤ) ∣ y - x ∧ |y - x| ≤ N) :
    ∑ y ∈ T, (1 : ℝ) / |((y : ℝ) - (x : ℝ))| ≤ 2 * ((1 + Real.log N) / q) := by
  classical
  set f : ℤ → ℝ := fun y => (1 : ℝ) / |((y : ℝ) - (x : ℝ))| with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by positivity
  set A : Finset ℤ := (Finset.range N).image (fun k : ℕ => x + ((k : ℤ) + 1) * q) with hA
  set B : Finset ℤ := (Finset.range N).image (fun k : ℕ => x - ((k : ℤ) + 1) * q) with hB
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hsub : T ⊆ A ∪ B := by
    intro y hy
    obtain ⟨hne, ⟨c, hc⟩, hle⟩ := hT y hy
    have hy' : y = x + q * c := by linarith
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hy')
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · right
      rw [hB, Finset.mem_image]
      refine ⟨(-c - 1).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : |y - x| = q * (-c) := by
          rw [hc, abs_of_neg (by nlinarith)]; ring
        have h2 : (-c : ℤ) ≤ q * (-c) := by nlinarith
        omega
      · have : (((-c - 1).toNat : ℕ) : ℤ) = -c - 1 := Int.toNat_of_nonneg (by omega)
        rw [this]; rw [hy']; ring
    · left
      rw [hA, Finset.mem_image]
      refine ⟨(c - 1).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : |y - x| = q * c := by
          rw [hc, abs_of_pos (by nlinarith)]
        have h2 : c ≤ q * c := by nlinarith
        omega
      · have : (((c - 1).toNat : ℕ) : ℤ) = c - 1 := Int.toNat_of_nonneg (by omega)
        rw [this]; rw [hy']; ring
  have hAsum : ∑ y ∈ A, f y ≤ (1 + Real.log N) / q := by
    rw [hA, Finset.sum_image]
    · refine le_trans (le_of_eq ?_) (w4d_harmsum q N hq)
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hf]
      push_cast
      rw [show (x : ℝ) + (((k : ℝ) + 1) * q) - x = ((k : ℝ) + 1) * q by ring,
        abs_of_nonneg (by positivity)]
    · intro a _ b _ hab
      have : ((a : ℤ) + 1) * q = ((b : ℤ) + 1) * q := by linarith [hab]
      have := mul_right_cancel₀ hq'.ne' this
      omega
  have hBsum : ∑ y ∈ B, f y ≤ (1 + Real.log N) / q := by
    rw [hB, Finset.sum_image]
    · refine le_trans (le_of_eq ?_) (w4d_harmsum q N hq)
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hf]
      push_cast
      rw [show (x : ℝ) - (((k : ℝ) + 1) * q) - x = -(((k : ℝ) + 1) * q) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    · intro a _ b _ hab
      have : ((a : ℤ) + 1) * q = ((b : ℤ) + 1) * q := by linarith [hab]
      have := mul_right_cancel₀ hq'.ne' this
      omega
  calc ∑ y ∈ T, f y ≤ ∑ y ∈ A ∪ B, f y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hf0 y)
    _ ≤ ∑ y ∈ A, f y + ∑ y ∈ B, f y := by
        have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
        have h0 : 0 ≤ ∑ y ∈ A ∩ B, f y := Finset.sum_nonneg fun y _ => hf0 y
        linarith
    _ ≤ 2 * ((1 + Real.log N) / q) := by linarith

lemma w4d_row (q N : ℕ) [NeZero q] (T : ℝ) (m : ℕ) (hm : m ∈ Finset.Ioc N (2 * N)) :
    ∑ n ∈ Finset.Ioc N (2 * N), (if (m : ZMod q) = (n : ZMod q) then
        ((if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))|) else 0)
      ≤ 2 * T + 8 * N * (1 + Real.log N) / q := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hsplit : ∀ n : ℕ, (if (m : ZMod q) = (n : ZMod q) then
        ((if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))|) else 0)
      = (if m = n then 2 * T else 0) +
        (if (m : ZMod q) = (n : ZMod q) then 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))| else 0) := by
    intro n
    by_cases h : m = n
    · subst h; simp
    · by_cases h2 : (m : ZMod q) = (n : ZMod q) <;> simp [h, h2]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq (Finset.Ioc N (2 * N)) m (fun _ => 2 * T), if_pos hm]
  have h2 : ∑ n ∈ Finset.Ioc N (2 * N),
      (if (m : ZMod q) = (n : ZMod q) then 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))| else 0)
      = 4 * (N : ℝ) * ∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => n ≠ m ∧ (m : ZMod q) = (n : ZMod q)), (1 : ℝ) / |((n : ℝ) - (m : ℝ))| := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : n = m
    · subst h; simp
    · by_cases h3 : (m : ZMod q) = (n : ZMod q) <;> simp [h, h3, div_eq_mul_inv]
  rw [h2]
  have h3 : ∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => n ≠ m ∧ (m : ZMod q) = (n : ZMod q)), (1 : ℝ) / |((n : ℝ) - (m : ℝ))|
        ≤ 2 * ((1 + Real.log N) / q) := by
    have := w4d_harm q N hq (m : ℤ)
      (((Finset.Ioc N (2 * N)).filter (fun n => n ≠ m ∧ (m : ZMod q) = (n : ZMod q))).image
        (fun n : ℕ => (n : ℤ))) ?_
    · rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)] at this
      simpa using this
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨hn1, hn2⟩, hne, hmod⟩ := hn
      rw [Finset.mem_Ioc] at hm
      refine ⟨by exact_mod_cast hne, ?_, ?_⟩
      · have : (((m : ℤ) : ZMod q)) = (((n : ℤ) : ZMod q)) := by
          simpa using hmod
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
      · rw [abs_le]; constructor <;> omega
  have h4 : (4 : ℝ) * N * ∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => n ≠ m ∧ (m : ZMod q) = (n : ZMod q)), (1 : ℝ) / |((n : ℝ) - (m : ℝ))|
        ≤ 4 * N * (2 * ((1 + Real.log N) / q)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc 2 * T + 4 * (N : ℝ) * ∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => n ≠ m ∧ (m : ZMod q) = (n : ZMod q)), (1 : ℝ) / |((n : ℝ) - (m : ℝ))|
      ≤ 2 * T + 4 * N * (2 * ((1 + Real.log N) / q)) := by linarith
    _ = 2 * T + 8 * N * (1 + Real.log N) / q := by ring

lemma w4d_comb (q N : ℕ) [NeZero q] (T : ℝ) (hT : 0 ≤ T) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.Ioc N (2 * N), ∑ n ∈ Finset.Ioc N (2 * N),
      (if (m : ZMod q) = (n : ZMod q) then
        ‖a m‖ * ‖a n‖ * ((if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))|)
        else 0)
      ≤ (2 * T + 8 * N * (1 + Real.log N) / q) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  classical
  set I := Finset.Ioc N (2 * N) with hI
  set W : ℕ → ℕ → ℝ := fun m n =>
    (if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))| with hW
  have hW0 : ∀ m n, 0 ≤ W m n := by
    intro m n
    simp only [hW]
    have : 0 ≤ (if m = n then 2 * T else 0) := by split_ifs <;> linarith
    positivity
  have hWs : ∀ m n, W n m = W m n := by
    intro m n
    simp only [hW]
    rw [abs_sub_comm]
    by_cases h : m = n
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  set R : ℝ := 2 * T + 8 * N * (1 + Real.log N) / q with hR
  have hrow : ∀ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then W m n else 0) ≤ R :=
    fun m hm => w4d_row q N T m hm
  have step1 : ∀ m n : ℕ, (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ * ‖a n‖ * W m n else 0) ≤
      (1 / 2) * (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0) +
      (1 / 2) * (if (m : ZMod q) = (n : ZMod q) then ‖a n‖ ^ 2 * W m n else 0) := by
    intro m n
    by_cases h : (m : ZMod q) = (n : ZMod q)
    · simp only [if_pos h]
      have := hW0 m n
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖), mul_nonneg (sq_nonneg (‖a m‖ - ‖a n‖)) this]
    · simp [h]
  have key1 : ∑ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0)
      ≤ R * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have : ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0)
        = ‖a m‖ ^ 2 * ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then W m n else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [this, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)
  have key2 : ∑ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a n‖ ^ 2 * W m n else 0)
      = ∑ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hWs m n]
    by_cases h : (m : ZMod q) = (n : ZMod q)
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  calc _ ≤ ∑ m ∈ I, ∑ n ∈ I, ((1 / 2) * (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0) +
      (1 / 2) * (if (m : ZMod q) = (n : ZMod q) then ‖a n‖ ^ 2 * W m n else 0)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => step1 m n
    _ = (1 / 2) * ∑ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a m‖ ^ 2 * W m n else 0)
        + (1 / 2) * ∑ m ∈ I, ∑ n ∈ I, (if (m : ZMod q) = (n : ZMod q) then ‖a n‖ ^ 2 * W m n else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ R * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [key2]; linarith

lemma w4d_log_lb (N m n : ℕ) (hm : m ∈ Finset.Ioc N (2 * N)) (hn : n ∈ Finset.Ioc N (2 * N))
    (hlt : m < n) :
    ((n : ℝ) - m) / (2 * N) ≤ |Real.log n - Real.log m| := by
  rw [Finset.mem_Ioc] at hm hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnle : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn.2
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (n : ℝ) / m by positivity)
  rw [Real.log_div hn0.ne' hm0.ne', inv_div] at h1
  have h2 : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
  rw [h2] at h1
  have h3 : ((n : ℝ) - m) / (2 * N) ≤ ((n : ℝ) - m) / n := by
    apply div_le_div_of_nonneg_left _ hn0 hnle
    have : (m : ℝ) < n := by exact_mod_cast hlt
    linarith
  exact le_trans (le_trans h3 h1) (le_abs_self _)

lemma w4d_log_lb' (N m n : ℕ) (hm : m ∈ Finset.Ioc N (2 * N)) (hn : n ∈ Finset.Ioc N (2 * N))
    (hne : m ≠ n) :
    |(n : ℝ) - m| / (2 * N) ≤ |Real.log n - Real.log m| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := w4d_log_lb N m n hm hn h
    rwa [abs_of_nonneg (by have : (m : ℝ) < n := by exact_mod_cast h
                           linarith)]
  · have := w4d_log_lb N n m hn hm h
    rw [abs_sub_comm (n : ℝ), abs_sub_comm (Real.log n)]
    rwa [abs_of_nonneg (by have : (n : ℝ) < m := by exact_mod_cast h
                           linarith)]

lemma w4d_exp_int (T δ : ℝ) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ))‖ ≤
      (if δ = 0 then 2 * T else 2 / |δ|) := by
  by_cases h : δ = 0
  · subst h
    simp only [if_true]
    simp
    have : (T : ℂ) + T = ((2 * T : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  · rw [if_neg h]
    have hc : Complex.I * (δ : ℂ) ≠ 0 := by
      simp [h]
    rw [integral_exp_mul_complex hc, norm_div]
    have hn : ‖Complex.I * (δ : ℂ)‖ = |δ| := by
      simp
    have he : ∀ x : ℝ, ‖Complex.exp (Complex.I * (δ : ℂ) * (x : ℂ))‖ = 1 := by
      intro x
      rw [Complex.norm_exp]
      simp
    rw [hn]
    have hpos : 0 < |δ| := abs_pos.2 h
    apply div_le_div_of_nonneg_right _ hpos.le
    calc _ ≤ ‖Complex.exp (Complex.I * (δ : ℂ) * (T : ℂ))‖ +
          ‖Complex.exp (Complex.I * (δ : ℂ) * ((-T : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [he, he]; norm_num

lemma w4d_Kle (N m n : ℕ) (hm : m ∈ Finset.Ioc N (2 * N)) (hn : n ∈ Finset.Ioc N (2 * N))
    (T : ℝ) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ))‖ ≤
      (if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))| := by
  have h0 := w4d_exp_int T (Real.log n - Real.log m) hT
  by_cases h : m = n
  · subst h
    simp only [sub_self, if_true] at h0 ⊢
    simpa using h0
  · rw [if_neg h, zero_add]
    have hm' := hm
    have hn' := hn
    rw [Finset.mem_Ioc] at hm' hn'
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hδ : Real.log n - Real.log m ≠ 0 := by
      intro h1
      have : Real.log n = Real.log m := by linarith
      exact h (Nat.cast_injective (R := ℝ) (Real.log_injOn_pos hn0 hm0 this).symm)
    rw [if_neg hδ] at h0
    refine le_trans h0 ?_
    have hlb := w4d_log_lb' N m n hm hn h
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hd : 0 < |(n : ℝ) - m| := by
      apply abs_pos.2
      intro h1
      exact h (Nat.cast_injective (R := ℝ) (by linarith))
    have hlb' : |(n : ℝ) - m| / (2 * N) ≤ |Real.log n - Real.log m| := hlb
    have : 0 < |(n : ℝ) - m| / (2 * N) := by positivity
    calc 2 / |Real.log n - Real.log m| ≤ 2 / (|(n : ℝ) - m| / (2 * N)) :=
          div_le_div_of_nonneg_left (by norm_num) this hlb'
      _ = 4 * N / |(n : ℝ) - m| := by field_simp; ring

theorem W4D_hybrid : ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ), 1 ≤ N → 0 ≤ T →
    ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
    C * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  refine ⟨24, by norm_num, ?_⟩
  intro q N _ T a hN hT
  classical
  set I := Finset.Ioc N (2 * N) with hI
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hI1 : ∀ n ∈ I, (n : ℂ) ≠ 0 := by
    intro n hn
    rw [hI, Finset.mem_Ioc] at hn
    exact_mod_cast (by omega : n ≠ 0)

  set xx : ℝ → ℕ → ℂ := fun t n =>
    a n * Complex.exp (((Real.log n : ℝ) : ℂ) * (-((t : ℂ) * Complex.I))) with hxx
  set f : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
    ‖∑ n ∈ I, a n * χ (n : ZMod q) * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 with hf
  have hfx : ∀ χ t, f χ t = ‖∑ n ∈ I, xx t n * χ (n : ZMod q)‖ ^ 2 := by
    intro χ t
    simp only [hf]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Complex.cpow_def_of_ne_zero (hI1 n hn), hxx]
    simp only
    have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
    rw [hlog]
    ring
  have hcont : ∀ χ : DirichletCharacter ℂ q, Continuous (f χ) := by
    intro χ
    simp only [hf]
    have : ∀ n ∈ I, Continuous fun t : ℝ => (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
      intro n hn
      exact Continuous.const_cpow (by fun_prop) (Or.inl (hI1 n hn))
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun n hn => ?_)) 2
    exact (continuous_const.mul continuous_const).mul (this n hn)
  set c : ℕ → ℕ → ℂ := fun m n => Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) with hc
  have hF : ∀ t : ℝ, ((∑ χ : DirichletCharacter ℂ q, f χ t : ℝ) : ℂ) =
      (q.totient : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        (if IsUnit (n : ZMod q) ∧ (m : ZMod q) = n then
          a m * (starRingEnd ℂ) (a n) * Complex.exp (c m n * (t : ℂ)) else 0) := by
    intro t
    simp only [hfx]
    rw [w4d_pt q (xx t) I]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · simp only [hxx, hc, map_mul]
      rw [← Complex.exp_conj]
      have : xx t m = xx t m := rfl
      calc _ = a m * (starRingEnd ℂ) (a n) *
            (Complex.exp (((Real.log m : ℝ) : ℂ) * (-((t : ℂ) * Complex.I))) *
              Complex.exp ((starRingEnd ℂ) (((Real.log n : ℝ) : ℂ) * (-((t : ℂ) * Complex.I))))) := by ring
        _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
          push_cast
          ring
    · rfl
  set J : ℕ → ℕ → ℂ := fun m n => ∫ t in (-T)..T, Complex.exp (c m n * (t : ℂ)) with hJ
  have hcont2 : ∀ m n : ℕ, Continuous fun t : ℝ =>
      (if IsUnit (n : ZMod q) ∧ (m : ZMod q) = n then
          a m * (starRingEnd ℂ) (a n) * Complex.exp (c m n * (t : ℂ)) else 0) := by
    intro m n
    split_ifs <;> fun_prop
  have e1 : ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, f χ t =
      ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, f χ t :=
    (intervalIntegral.integral_finsetSum
      (fun χ _ => (hcont χ).intervalIntegrable _ _)).symm
  have e3 : (((∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, f χ t : ℝ)) : ℂ) =
      (q.totient : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        (if IsUnit (n : ZMod q) ∧ (m : ZMod q) = n then
          a m * (starRingEnd ℂ) (a n) * J m n else 0) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [hF]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h : IsUnit (n : ZMod q) ∧ (m : ZMod q) = n
        · simp only [if_pos h]
          rw [intervalIntegral.integral_const_mul]
        · simp [if_neg h]
      · intro n _
        exact (hcont2 m n).intervalIntegrable _ _
    · intro m _
      exact (continuous_finsetSum _ fun n _ => hcont2 m n).intervalIntegrable _ _

  have hterm : ∀ m ∈ I, ∀ n ∈ I,
      ‖(if IsUnit (n : ZMod q) ∧ (m : ZMod q) = n then
          a m * (starRingEnd ℂ) (a n) * J m n else 0)‖ ≤
      (if (m : ZMod q) = (n : ZMod q) then
        ‖a m‖ * ‖a n‖ * ((if m = n then 2 * T else 0) + 4 * (N : ℝ) / |((n : ℝ) - (m : ℝ))|)
        else 0) := by
    intro m hm n hn
    by_cases h : IsUnit (n : ZMod q) ∧ (m : ZMod q) = n
    · rw [if_pos h, if_pos h.2, norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact w4d_Kle N m n hm hn T hT
    · rw [if_neg h]
      simp only [norm_zero]
      by_cases h2 : (m : ZMod q) = (n : ZMod q)
      · rw [if_pos h2]
        have : 0 ≤ (if m = n then 2 * T else 0) := by split_ifs <;> linarith
        positivity
      · rw [if_neg h2]
  have hY : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, f χ t) ≤
      (q.totient : ℝ) * ((2 * T + 8 * N * (1 + Real.log N) / q) *
        ∑ n ∈ I, ‖a n‖ ^ 2) := by
    rw [e1]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e3, norm_mul]
    have hphi : ‖(q.totient : ℂ)‖ = (q.totient : ℝ) := by simp
    rw [hphi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m hm => norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
      hterm m hm n hn) ?_
    exact w4d_comb q N T hT a
  refine le_trans hY ?_
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlog2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log N :=
    Real.log_mul (by norm_num) (by positivity)
  have hl2 := Real.log_two_gt_d9
  have hA : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hφ0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have h1 : (q.totient : ℝ) * (2 * T + 8 * N * (1 + Real.log N) / q) ≤
      2 * q * T + 8 * N * (1 + Real.log N) := by
    have h8 : (q.totient : ℝ) * (8 * N * (1 + Real.log N) / q) ≤ 8 * N * (1 + Real.log N) := by
      calc (q.totient : ℝ) * (8 * N * (1 + Real.log N) / q) ≤ q * (8 * N * (1 + Real.log N) / q) :=
            mul_le_mul_of_nonneg_right hφ (by positivity)
        _ = _ := by field_simp
    nlinarith
  have h2 : 2 * (q : ℝ) * T + 8 * N * (1 + Real.log N) ≤
      24 * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) := by
    rw [hlog2]
    have : 8 * (N : ℝ) * (1 + Real.log N) ≤ 24 * ((N : ℝ) * (Real.log 2 + Real.log N)) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) hL, mul_nonneg (by linarith : (0 : ℝ) ≤ N) (show (0 : ℝ) ≤ 24 * Real.log 2 - 8 by linarith)]
    nlinarith [mul_nonneg hqpos.le hT]
  calc (q.totient : ℝ) * ((2 * T + 8 * N * (1 + Real.log N) / q) * ∑ n ∈ I, ‖a n‖ ^ 2)
      = ((q.totient : ℝ) * (2 * T + 8 * N * (1 + Real.log N) / q)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by ring
    _ ≤ (24 * ((N : ℝ) * Real.log (2 * N) + q * (T + 1))) * ∑ n ∈ I, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans h1 h2) hA
    _ = _ := by ring
end

section
section

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2

def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ U : Finset ℕ,
    d * (k : ℝ) ^ (3 / 4 : ℝ) ≤ U.card ∧
    ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ p w : ℕ, p.Prime ∧ p ≤ k ∧ 2 ≤ w ∧
        (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧ u = w * p ∧ k / p + 1 = w

def SP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)

lemma rpow_le_div {K w : ℝ} (hK : 1 ≤ K) (hw1 : 1 ≤ w) (hw : w ≤ K ^ (1 / 40 : ℝ)) :
    K ^ (39 / 40 : ℝ) ≤ K / w := by
  have hK0 : 0 < K := by linarith
  have h1 : K ^ (39 / 40 : ℝ) = K / K ^ (1 / 40 : ℝ) := by
    rw [show (39 / 40 : ℝ) = 1 - 1 / 40 by norm_num, Real.rpow_sub hK0, Real.rpow_one]
  rw [h1]
  exact div_le_div_of_nonneg_left hK0.le (by linarith) hw

lemma pow_div_le {K w : ℝ} (hK : 1 ≤ K) (hw1 : 1 ≤ w) (hw : w ≤ K ^ (1 / 40 : ℝ)) :
    (K / w) ^ (37 / 50 : ℝ) ≤ K ^ (3 / 4 : ℝ) / w := by
  have hK0 : 0 < K := by linarith
  have hw0 : 0 < w := by linarith
  rw [Real.div_rpow hK0.le hw0.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hw0 _) hw0]

  have hsplit : w = w ^ (37 / 50 : ℝ) * w ^ (13 / 50 : ℝ) := by
    rw [← Real.rpow_add hw0]; norm_num
  have hw13 : w ^ (13 / 50 : ℝ) ≤ K ^ (1 / 100 : ℝ) := by
    calc w ^ (13 / 50 : ℝ) ≤ (K ^ (1 / 40 : ℝ)) ^ (13 / 50 : ℝ) :=
          Real.rpow_le_rpow hw0.le hw (by norm_num)
      _ = K ^ (13 / 2000 : ℝ) := by rw [← Real.rpow_mul hK0.le]; norm_num
      _ ≤ K ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hKs : K ^ (3 / 4 : ℝ) = K ^ (37 / 50 : ℝ) * K ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add hK0]; norm_num
  have hA : 0 ≤ K ^ (37 / 50 : ℝ) := (Real.rpow_pos_of_pos hK0 _).le
  have hB : 0 ≤ w ^ (37 / 50 : ℝ) := (Real.rpow_pos_of_pos hw0 _).le
  calc K ^ (37 / 50 : ℝ) * w = K ^ (37 / 50 : ℝ) * (w ^ (37 / 50 : ℝ) * w ^ (13 / 50 : ℝ)) := by
        rw [← hsplit]
    _ ≤ K ^ (37 / 50 : ℝ) * (w ^ (37 / 50 : ℝ) * K ^ (1 / 100 : ℝ)) := by gcongr
    _ = K ^ (3 / 4 : ℝ) * w ^ (37 / 50 : ℝ) := by rw [hKs]; ring

lemma harmonic_tail {K : ℝ} (hK : 1 ≤ K) (hlog : 80 ≤ Real.log K) :
    Real.log K / 80 ≤ ∑ w ∈ Icc 2 ⌊K ^ (1 / 40 : ℝ)⌋₊, ((w : ℝ))⁻¹ := by
  have hK0 : 0 < K := by linarith
  set W := ⌊K ^ (1 / 40 : ℝ)⌋₊ with hWdef
  have hpos : 0 ≤ K ^ (1 / 40 : ℝ) := (Real.rpow_pos_of_pos hK0 _).le
  have hH : Real.log (K ^ (1 / 40 : ℝ)) ≤ (harmonic W : ℝ) := log_le_harmonic_floor _ hpos
  rw [Real.log_rpow hK0, harmonic_eq_sum_Icc] at hH
  push_cast at hH
  have hW1 : 1 ≤ W := by
    rw [hWdef]; exact Nat.le_floor (by simpa using Real.one_le_rpow hK (by norm_num))
  have hins : Icc 1 W = insert 1 (Icc 2 W) := (Finset.insert_Icc_add_one_left_eq_Icc hW1).symm
  rw [hins, sum_insert (by simp)] at hH
  norm_num at hH
  linarith

theorem H2_of_SP (hSP : SP) : H2 := by
  obtain ⟨c, hc, X, hX⟩ := hSP
  refine ⟨c / 80, by positivity, ?_⟩
  have hev1 : ∀ᶠ k : ℕ in atTop, X ≤ (k : ℝ) ^ (39 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop X
  have hev2 : ∀ᶠ k : ℕ in atTop, Real.exp 80 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2] with k hkX hk80
  set K : ℝ := (k : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_trans (Real.one_le_exp (by norm_num)) hk80
  have hK0 : 0 < K := by linarith
  have hlog : 80 ≤ Real.log K := by
    rw [← Real.log_exp 80]; exact Real.log_le_log (Real.exp_pos _) hk80
  have hK1' : 1 < K := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (80 : ℝ); linarith) hk80
  set h : ℝ := K ^ (3 / 4 : ℝ) with hhdef
  set W : ℕ := ⌊K ^ (1 / 40 : ℝ)⌋₊ with hWdef
  have hh0 : 0 < h := Real.rpow_pos_of_pos hK0 _
  have hhK : h ≤ K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hh39 : h ≤ K ^ (39 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have h140 : K ^ (1 / 40 : ℝ) < K ^ (39 / 40 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hK1' (by norm_num)

  let P : ℕ → Finset ℕ := fun w => (Ioc ⌊K / w⌋₊ ⌊K / w + h / w⌋₊).filter Nat.Prime
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 2 W).sigma P

  have hfact : ∀ w p, w ∈ Icc 2 W → p ∈ P w →
      2 ≤ w ∧ (w : ℝ) ≤ K ^ (1 / 40 : ℝ) ∧ p.Prime ∧ K < (w : ℝ) * p ∧
        (w : ℝ) * p ≤ K + h ∧ K ^ (39 / 40 : ℝ) < p := by
    intro w p hw hp
    obtain ⟨hw2, hwW⟩ := Finset.mem_Icc.mp hw
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have hwK : (w : ℝ) ≤ K ^ (1 / 40 : ℝ) :=
      le_trans (by exact_mod_cast hwW) (Nat.floor_le (Real.rpow_pos_of_pos hK0 _).le)
    have hlo' : K / w < p := (Nat.floor_lt (by positivity)).mp hlo
    have hhi' : (p : ℝ) ≤ K / w + h / w := (Nat.le_floor_iff (by positivity)).mp hhi
    refine ⟨hw2, hwK, hpp, ?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left hlo' hw0
      rwa [mul_div_cancel₀ _ hw0.ne'] at this
    · have := mul_le_mul_of_nonneg_left hhi' hw0.le
      rwa [mul_add, mul_div_cancel₀ _ hw0.ne', mul_div_cancel₀ _ hw0.ne'] at this
    · exact lt_of_le_of_lt (rpow_le_div hK1 hw1 hwK) hlo'

  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => x.1 * x.2) S := by
    rintro ⟨w1, p1⟩ h1 ⟨w2, p2⟩ h2 heq
    obtain ⟨hw1, hp1⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hw2, hp2⟩ := Finset.mem_sigma.mp h2
    obtain ⟨hw12, hw1K, hpp1, -, -, hp1big⟩ := hfact w1 p1 hw1 hp1
    obtain ⟨hw22, hw2K, hpp2, -, -, hp2big⟩ := hfact w2 p2 hw2 hp2
    simp only at heq
    have hbig : ∀ (w : ℕ) (p : ℕ), (w : ℝ) ≤ K ^ (1 / 40 : ℝ) → K ^ (39 / 40 : ℝ) < p → w < p :=
      fun w p hw hp => by exact_mod_cast (lt_of_le_of_lt hw (lt_trans h140 hp))
    have hp12 : p1 = p2 := by
      have hd : p1 ∣ w2 * p2 := ⟨w1, by rw [← heq, mul_comm]⟩
      rcases (Nat.Prime.dvd_mul hpp1).mp hd with hdw | hdp
      · exfalso
        have := Nat.le_of_dvd (by omega) hdw
        have := hbig w2 p1 hw2K hp1big
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hpp1 hpp2).mp hdp
    subst hp12
    have hw : w1 = w2 := Nat.eq_of_mul_eq_mul_right hpp1.pos heq
    subst hw
    rfl
  refine ⟨S.image (fun x => x.1 * x.2), ?_, ?_⟩
  ·
    rw [card_image_of_injOn hinj, card_sigma]
    push_cast
    have hterm : ∀ w ∈ Icc 2 W, c * h / Real.log K * ((w : ℝ))⁻¹ ≤ ((P w).card : ℝ) := by
      intro w hw
      obtain ⟨hw2, hwW⟩ := Finset.mem_Icc.mp hw
      have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
      have hwK : (w : ℝ) ≤ K ^ (1 / 40 : ℝ) :=
        le_trans (by exact_mod_cast hwW) (Nat.floor_le (Real.rpow_pos_of_pos hK0 _).le)
      have hx : K ^ (39 / 40 : ℝ) ≤ K / w := rpow_le_div hK1 hw1 hwK
      have hxX : X ≤ K / w := le_trans hkX hx
      have hy1 : (K / w) ^ (37 / 50 : ℝ) ≤ h / w := pow_div_le hK1 hw1 hwK
      have hy2 : h / w ≤ K / w := div_le_div_of_nonneg_right hhK hw0.le
      have key := hX (K / w) hxX (h / w) hy1 hy2
      have hxgt1 : 1 < K / w := lt_of_lt_of_le
        (Real.one_lt_rpow hK1' (by norm_num)) hx
      have hlogpos : 0 < Real.log (K / w) := Real.log_pos hxgt1
      have hlogle : Real.log (K / w) ≤ Real.log K :=
        Real.log_le_log (by positivity) (div_le_self hK0.le hw1)
      calc c * h / Real.log K * ((w : ℝ))⁻¹ = c * (h / w) / Real.log K := by ring
        _ ≤ c * (h / w) / Real.log (K / w) :=
          div_le_div_of_nonneg_left (by positivity) hlogpos hlogle
        _ ≤ _ := key
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hharm := harmonic_tail hK1 hlog
    have hlogK : 0 < Real.log K := by linarith
    have hcoef : 0 ≤ c * h / Real.log K := by positivity
    calc c / 80 * K ^ (3 / 4 : ℝ) = c * h / Real.log K * (Real.log K / 80) := by
          rw [← hhdef]; field_simp
      _ ≤ c * h / Real.log K * ∑ w ∈ Icc 2 W, ((w : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hharm hcoef
      _ ≤ _ := hsum
  ·
    intro u hu
    obtain ⟨⟨w, p⟩, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hwmem, hpmem⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hw2, hwK, hpp, hlo, hhi, hpbig⟩ := hfact w p hwmem hpmem
    simp only
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hhp : h ≤ (p : ℝ) := le_trans hh39 hpbig.le
    have hloN : k < w * p := by
      have : (k : ℝ) < ((w * p : ℕ) : ℝ) := by push_cast; rw [← hKdef]; exact hlo
      exact_mod_cast this
    refine ⟨hloN, by push_cast; linarith, p, w, hpp, ?_, hw2, hwK, rfl, ?_⟩
    ·
      have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have h2p : (2 : ℝ) * p ≤ K + h := le_trans (mul_le_mul_of_nonneg_right hw2r hp0) hhi
      have hpK : (p : ℝ) ≤ (k : ℝ) := by rw [← hKdef]; linarith
      exact_mod_cast hpK
    ·
      have hdiv : k / p = w - 1 := by
        apply Nat.div_eq_of_lt_le
        ·
          have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have hle : ((w - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) := by
            rw [hcast, ← hKdef]; nlinarith
          exact_mod_cast hle
        · rw [Nat.sub_add_cancel (by omega)]
          exact hloN
      omega

open Chebyshev in

def PsiSP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y ≤ ψ (x + y) - ψ x

open Chebyshev in

lemma theta_split {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Icc 0 b with p.Prime, Real.log p =
      ∑ p ∈ Icc 0 a with p.Prime, Real.log p + ∑ p ∈ Ioc a b with p.Prime, Real.log p := by
  have hU : Icc 0 b = Icc 0 a ∪ Ioc a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hU, Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hx hx' => by
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hx'; omega)

open Chebyshev in
theorem SP_of_PsiSP (hP : PsiSP) : SP := by
  obtain ⟨c, hc, X, hX⟩ := hP
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 25)).bound
    (by positivity : (0 : ℝ) < c / 12)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨c / 4, by positivity, max (max X X1) 2, ?_⟩
  intro x hx y hy1 hy2
  have hxX : X ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := le_trans (Real.rpow_pos_of_pos hx0 _).le hy1
  have key := hX x hxX y hy1 hy2
  have t1 : θ x ≤ ψ x := theta_le_psi x
  have t2 : ψ (x + y) - θ (x + y) ≤ 2 * √(x + y) * Real.log (x + y) :=
    psi_sub_theta_le (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlxy : Real.log (x + y) ≤ 2 * Real.log x := by
    have : Real.log (x + y) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this; linarith
  have hsq : √(x + y) ≤ 3 / 2 * √x := by
    have h1 : √(x + y) ≤ √(2 * x) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(2 * x) = √2 * √x := Real.sqrt_mul (by norm_num) x
    have h3 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : 0 ≤ √x := Real.sqrt_nonneg x
    nlinarith
  have hlogxy0 : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith)
  have hdiff : ψ (x + y) - θ (x + y) ≤ 6 * (√x * Real.log x) := by
    have : 2 * √(x + y) * Real.log (x + y) ≤ 2 * (3 / 2 * √x) * (2 * Real.log x) := by
      have := Real.sqrt_nonneg (x + y)
      gcongr
    linarith
  have hsmall : √x * Real.log x ≤ c / 12 * y := by
    have hb := hX1 x hxX1
    rw [Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx0 _).le] at hb
    have hsx : √x * x ^ (6 / 25 : ℝ) = x ^ (37 / 50 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
    calc √x * Real.log x ≤ √x * (c / 12 * x ^ (6 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg x)
      _ = c / 12 * x ^ (37 / 50 : ℝ) := by rw [← hsx]; ring
      _ ≤ c / 12 * y := by gcongr

  have hfl : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hth : θ (x + y) - θ x = ∑ p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ with p.Prime, Real.log p := by
    rw [theta_eq_sum_Icc, theta_eq_sum_Icc, theta_split hfl]; ring
  have hcard : ∑ p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ with p.Prime, Real.log p ≤
      (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) * Real.log (x + y) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hpb : p ≤ ⌊x + y⌋₊ := (Finset.mem_Ioc.mp hpI).2
    have : (p : ℝ) ≤ x + y := le_trans (by exact_mod_cast hpb) (Nat.floor_le (by linarith))
    exact Real.log_le_log (by exact_mod_cast hpp.pos) this
  set N : ℝ := (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)
  have hN0 : 0 ≤ N := by positivity
  have hmain : c / 2 * y ≤ N * (2 * Real.log x) := by
    have : N * Real.log (x + y) ≤ N * (2 * Real.log x) := mul_le_mul_of_nonneg_left hlxy hN0
    linarith
  rw [div_le_iff₀ hlogx]
  nlinarith

theorem H2_of_PsiSP (hP : PsiSP) : H2 := H2_of_SP (SP_of_PsiSP hP)

section Ingham

def ClassicalInputs : Prop :=
  ∃ (Zf : ℝ → Finset ℂ) (m : ℂ → ℕ),
    (∀ T : ℝ, ∀ ρ ∈ Zf T, 0 < ρ.re ∧ ρ.re < 1) ∧
    (∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 2 ≤ T → T ≤ x →
      ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤
        C * x * Real.log x ^ 2 / T) ∧
    (∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
        C * T ^ (A * (1 - σ)) * Real.log T ^ B) ∧
    (∀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ Zf T,
      ρ.re ≤ 1 - M * Real.log (Real.log T) / Real.log T)

theorem zero_term_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {ρ : ℂ} (hρ0 : 0 < ρ.re)
    (hρ1 : ρ.re ≤ 1) :
    ‖(((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ‖ ≤ y * x ^ (ρ.re - 1) := by
  have hint : ∫ t in x..(x + y), ((t : ℂ) ^ (ρ - 1)) =
      (((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ := by
    have h := integral_cpow (a := x) (b := x + y) (r := ρ - 1) (Or.inl (by simp; linarith))
    simpa using h
  rw [← hint]
  have hbound : ∀ t ∈ Set.uIoc x (x + y), ‖((t : ℂ) ^ (ρ - 1))‖ ≤ x ^ (ρ.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht0 : 0 < t := lt_trans hx ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hx ht.1.le (by linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ t in x..(x + y), ((t : ℂ) ^ (ρ - 1))‖ ≤ x ^ (ρ.re - 1) * |x + y - x| := this
    _ = y * x ^ (ρ.re - 1) := by
      rw [show x + y - x = y by ring, abs_of_nonneg hy]; ring

lemma bucket_le {x β : ℝ} {J : ℕ} (hx : 1 ≤ x) (hJ : 1 ≤ J) (hJx : Real.log x ≤ J)
    (hβ0 : 0 ≤ β) :
    x ^ (β - 1) ≤ Real.exp 1 * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 < x := by linarith
  have hlt : β * J < ⌊β * J⌋₊ + 1 := Nat.lt_floor_add_one _
  have hβ : β ≤ ((⌊β * J⌋₊ : ℝ) + 1) / J := by
    rw [le_div_iff₀ hJ0]; linarith
  have h1 : x ^ (β - 1) ≤ x ^ (((⌊β * J⌋₊ : ℝ) + 1) / J - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ (((⌊β * J⌋₊ : ℝ) + 1) / J - 1) =
      x ^ ((1 : ℝ) / J) * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; field_simp; ring
  have h3 : x ^ ((1 : ℝ) / J) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
    rw [mul_one_div, div_le_one hJ0]; exact hJx
  rw [h2] at h1
  calc x ^ (β - 1) ≤ x ^ ((1 : ℝ) / J) * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := h1
    _ ≤ Real.exp 1 * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
      gcongr

lemma zero_sum_le (Z : Finset ℂ) (m : ℂ → ℕ) {x T A D τ η : ℝ} {J : ℕ}
    (hx : 1 ≤ x) (hJ : 1 ≤ J) (hJx : Real.log x ≤ J) (hT : T = x ^ τ) (hτ : 0 ≤ τ)
    (hD : 0 ≤ D) (hη : 0 ≤ η) (hδ : 0 < 1 - τ * A)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1) (hfree : ∀ ρ ∈ Z, ρ.re ≤ 1 - η)
    (hdens : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤ D * T ^ (A * (1 - σ))) :
    ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤
      (J + 1) * (Real.exp 1 * D * x ^ (-((1 - τ * A) * η))) := by
  have hx0 : 0 < x := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set δ := 1 - τ * A with hδdef
  let g : ℂ → ℕ := fun ρ => ⌊ρ.re * J⌋₊

  have hstep1 : ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) := by
    apply sum_le_sum; intro ρ hρ
    exact mul_le_mul_of_nonneg_left (bucket_le hx hJ hJx (hZ ρ hρ).1.le) (by positivity)

  have hmaps : ∀ ρ ∈ Z, g ρ ∈ range (J + 1) := by
    intro ρ hρ
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    have := (hZ ρ hρ).2
    nlinarith

  have hbucket : ∀ j ∈ range (J + 1),
      ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) ≤
        Real.exp 1 * D * x ^ (-(δ * η)) := by
    intro j _
    have hrw : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) =
        Real.exp 1 * x ^ ((j : ℝ) / J - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro ρ hρ
      rw [(mem_filter.mp hρ).2]; ring
    rw [hrw]
    by_cases hne : (Z.filter (fun ρ => g ρ = j)).Nonempty
    · obtain ⟨ρ0, hρ0⟩ := hne
      obtain ⟨hρ0Z, hgj⟩ := mem_filter.mp hρ0
      set s : ℝ := (j : ℝ) / J with hsdef
      have hs0 : 0 ≤ s := by positivity
      have hsβ : s ≤ ρ0.re := by
        rw [hsdef, div_le_iff₀ hJ0, ← hgj]
        exact Nat.floor_le (by have := (hZ ρ0 hρ0Z).1; positivity)
      have hs1 : s ≤ 1 - η := le_trans hsβ (hfree ρ0 hρ0Z)
      have hs1' : s ≤ 1 := by linarith
      have hsub : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) ≤
          ∑ ρ ∈ Z.filter (fun ρ => s ≤ ρ.re), (m ρ : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          obtain ⟨hρZ, hg⟩ := mem_filter.mp hρ
          refine mem_filter.mpr ⟨hρZ, ?_⟩
          rw [hsdef, div_le_iff₀ hJ0, ← hg]
          exact Nat.floor_le (by have := (hZ ρ hρZ).1; positivity)
        · intros; positivity
      have hN := le_trans hsub (hdens s hs0 hs1')
      have hpow : x ^ (s - 1) * T ^ (A * (1 - s)) = x ^ (-(δ * (1 - s))) := by
        rw [hT, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; rw [hδdef]; ring
      have hmono : x ^ (-(δ * (1 - s))) ≤ x ^ (-(δ * η)) :=
        Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
      calc Real.exp 1 * x ^ (s - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ)
          ≤ Real.exp 1 * x ^ (s - 1) * (D * T ^ (A * (1 - s))) :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = Real.exp 1 * D * (x ^ (s - 1) * T ^ (A * (1 - s))) := by ring
        _ = Real.exp 1 * D * x ^ (-(δ * (1 - s))) := by rw [hpow]
        _ ≤ Real.exp 1 * D * x ^ (-(δ * η)) := by gcongr
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero]
      positivity
  calc ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1)
      ≤ ∑ j ∈ range (J + 1), ∑ ρ ∈ Z with g ρ = j,
          (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) :=
        le_trans hstep1 (le_of_eq (sum_fiberwise_of_maps_to hmaps _).symm)
    _ ≤ ∑ j ∈ range (J + 1), Real.exp 1 * D * x ^ (-(δ * η)) := sum_le_sum hbucket
    _ = (J + 1) * (Real.exp 1 * D * x ^ (-(δ * η))) := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma core_step (Z : Finset ℂ) (m : ℂ → ℕ) {x y E0 E1 : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (h1 : ‖(((ψ (x + y) - (x + y) : ℝ)) : ℂ) +
      ∑ ρ ∈ Z, (m ρ : ℂ) * ((((x + y : ℝ)) : ℂ) ^ ρ / ρ)‖ ≤ E1)
    (h0 : ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Z, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤ E0)
    (hE : E1 + E0 ≤ y / 2) (hS : ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 4) :
    y / 4 ≤ ψ (x + y) - ψ x := by
  set S1 := ∑ ρ ∈ Z, (m ρ : ℂ) * ((((x + y : ℝ)) : ℂ) ^ ρ / ρ) with hS1
  set S0 := ∑ ρ ∈ Z, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ) with hS0
  have hD : ‖S1 - S0‖ ≤ y * ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) := by
    rw [hS1, hS0, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => ?_)
    rw [← mul_sub, ← sub_div, norm_mul, Complex.norm_natCast]
    have := zero_term_le hx hy (hZ ρ hρ).1 (hZ ρ hρ).2.le
    calc (m ρ : ℝ) * ‖(((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ‖
        ≤ (m ρ : ℝ) * (y * x ^ (ρ.re - 1)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = y * ((m ρ : ℝ) * x ^ (ρ.re - 1)) := by ring
  have hid : (((ψ (x + y) - ψ x - y : ℝ)) : ℂ) =
      ((((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1) - ((((ψ x - x : ℝ)) : ℂ) + S0) - (S1 - S0) := by
    push_cast; ring
  have habs : |ψ (x + y) - ψ x - y| ≤ E1 + E0 + y * (1 / 4) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
    have hyS := mul_le_mul_of_nonneg_left hS hy
    calc _ ≤ ‖((((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1) - ((((ψ x - x : ℝ)) : ℂ) + S0)‖ +
          ‖S1 - S0‖ := norm_sub_le _ _
      _ ≤ ‖(((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1‖ + ‖(((ψ x - x : ℝ)) : ℂ) + S0‖ +
          ‖S1 - S0‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ E1 + E0 + y * (1 / 4) := by linarith
  linarith [neg_abs_le (ψ (x + y) - ψ x - y)]

lemma zero_tail_le {L C J' : ℝ} (B : ℕ) (hL : 1 ≤ L) (hC : 0 ≤ C) (hJ : J' ≤ 6 * L)
    (hJ0 : 0 ≤ J') (hLC : 72 * C + 1 ≤ L) :
    J' * (Real.exp 1 * (C * L ^ B) * (L ^ (B + 3))⁻¹) ≤ 1 / 4 := by
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := pow_pos hL0 B
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  have heq : J' * (Real.exp 1 * (C * L ^ B) * (L ^ (B + 3))⁻¹) = J' * Real.exp 1 * C / L ^ 3 := by
    rw [pow_add, mul_inv]
    calc J' * (Real.exp 1 * (C * L ^ B) * ((L ^ B)⁻¹ * (L ^ 3)⁻¹))
        = J' * Real.exp 1 * C * (L ^ 3)⁻¹ * (L ^ B * (L ^ B)⁻¹) := by ring
      _ = J' * Real.exp 1 * C / L ^ 3 := by rw [mul_inv_cancel₀ hLB.ne', mul_one, div_eq_mul_inv]
  rw [heq, div_le_iff₀ (by positivity)]
  have h1 : J' * Real.exp 1 ≤ 6 * L * 3 := mul_le_mul hJ he (Real.exp_pos 1).le (by linarith)
  have h2 : J' * Real.exp 1 * C ≤ 6 * L * 3 * C := mul_le_mul_of_nonneg_right h1 hC
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h3 : 72 * C ≤ L ^ 2 := by linarith
  have h4 : L * (72 * C) ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left h3 hL0.le
  have h5 : L ^ 3 = L * L ^ 2 := by ring
  nlinarith

theorem PsiSP_of_classical (h : ClassicalInputs) : PsiSP := by
  obtain ⟨Zf, m, hZ, ⟨C1, hEF⟩, ⟨A, B, C2, hA, hZD⟩, hZFR⟩ := h
  obtain ⟨C1', hC1'⟩ : ∃ C : ℝ, C = max C1 0 := ⟨_, rfl⟩
  obtain ⟨C2', hC2'⟩ : ∃ C : ℝ, C = max C2 0 := ⟨_, rfl⟩
  have hC1a : C1 ≤ C1' := hC1' ▸ le_max_left _ _
  have hC1b : 0 ≤ C1' := hC1' ▸ le_max_right _ _
  have hC2a : C2 ≤ C2' := hC2' ▸ le_max_left _ _
  have hC2b : 0 ≤ C2' := hC2' ▸ le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 135 * ((B : ℝ) + 3) / 14 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hTt : Tendsto (fun x : ℝ => x ^ (27 / 100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have ev2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (27 / 100 : ℝ) := hTt.eventually_ge_atTop 2
  have ev3 := hTt.eventually (hZFR M)
  have ev4 : ∀ᶠ x : ℝ in atTop, 72 * C2' + 1 ≤ Real.log (x ^ (27 / 100 : ℝ)) :=
    (tendsto_log_atTop.comp hTt).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (2 : ℝ)‖ ≤ (1 / (32 * C1' + 1)) * ‖x ^ (1 / 100 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num)).bound (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨1 / 4, by norm_num, X, ?_⟩
  intro x hxX y hy1 hy2
  obtain ⟨hx2, hT2, hfree, hLbig, hlog2⟩ := hX x hxX
  set T := x ^ (27 / 100 : ℝ) with hTdef
  set L := Real.log T with hLdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by linarith
  have hy0 : 0 ≤ y := le_trans (Real.rpow_pos_of_pos hx0 _).le hy1
  have hTx : T ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (27 / 100 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLx : L = 27 / 100 * Real.log x := by rw [hLdef, hTdef, Real.log_rpow hx0]
  have hL1 : 1 ≤ L := le_trans (by linarith) hLbig

  have hlog2' : Real.log x ^ 2 ≤ 1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx.le _),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx0 _).le, Real.rpow_two] at hlog2
    exact hlog2
  have hxT : x / T = x ^ (73 / 100 : ℝ) := by
    rw [div_eq_iff hT0.ne', hTdef, ← Real.rpow_add hx0]; norm_num
  have hy74 : x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ) ≤ y := by
    have : (73 / 100 : ℝ) + 1 / 100 = 37 / 50 := by norm_num
    rw [← Real.rpow_add hx0, this]; exact hy1
  have hlxy0 : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith)
  have hlxy : Real.log (x + y) ≤ 2 * Real.log x := by
    have : Real.log (x + y) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  have hQ1 : (x + y) * Real.log (x + y) ^ 2 / T ≤ 8 * (x / T) * Real.log x ^ 2 := by
    have hsq : Real.log (x + y) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlxy0 hlxy 2
    have : (x + y) * Real.log (x + y) ^ 2 ≤ 8 * x * Real.log x ^ 2 := by
      calc (x + y) * Real.log (x + y) ^ 2 ≤ (2 * x) * (2 * Real.log x) ^ 2 :=
            mul_le_mul (by linarith) hsq (by positivity) (by linarith)
        _ = 8 * x * Real.log x ^ 2 := by ring
    calc (x + y) * Real.log (x + y) ^ 2 / T ≤ 8 * x * Real.log x ^ 2 / T :=
          div_le_div_of_nonneg_right this hT0.le
      _ = 8 * (x / T) * Real.log x ^ 2 := by ring
  have hQ0 : x * Real.log x ^ 2 / T ≤ 8 * (x / T) * Real.log x ^ 2 := by
    rw [show x * Real.log x ^ 2 / T = (x / T) * Real.log x ^ 2 by ring]
    have : 0 ≤ (x / T) * Real.log x ^ 2 := by positivity
    linarith
  have hE : C1 * (x + y) * Real.log (x + y) ^ 2 / T + C1 * x * Real.log x ^ 2 / T ≤ y / 2 := by
    have e1 : C1 * (x + y) * Real.log (x + y) ^ 2 / T ≤ C1' * (8 * (x / T) * Real.log x ^ 2) := by
      rw [show C1 * (x + y) * Real.log (x + y) ^ 2 / T =
        C1 * ((x + y) * Real.log (x + y) ^ 2 / T) by ring]
      calc _ ≤ C1' * ((x + y) * Real.log (x + y) ^ 2 / T) :=
            mul_le_mul_of_nonneg_right hC1a (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ1 hC1b
    have e0 : C1 * x * Real.log x ^ 2 / T ≤ C1' * (8 * (x / T) * Real.log x ^ 2) := by
      rw [show C1 * x * Real.log x ^ 2 / T = C1 * (x * Real.log x ^ 2 / T) by ring]
      calc _ ≤ C1' * (x * Real.log x ^ 2 / T) := mul_le_mul_of_nonneg_right hC1a (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ0 hC1b
    have key : 16 * C1' * (x / T) * Real.log x ^ 2 ≤ y / 2 := by
      rw [hxT]
      have hpos : 0 < 32 * C1' + 1 := by linarith
      have h1 : 16 * C1' * x ^ (73 / 100 : ℝ) * Real.log x ^ 2 ≤
          16 * C1' * x ^ (73 / 100 : ℝ) * (1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2' (by positivity)
      have h2 : 16 * C1' * (1 / (32 * C1' + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hpos]; linarith
      have h3 : 16 * C1' * x ^ (73 / 100 : ℝ) * (1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ)) =
          (16 * C1' * (1 / (32 * C1' + 1))) * (x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ)) := by ring
      have h4 : (16 * C1' * (1 / (32 * C1' + 1))) * (x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ)) ≤
          1 / 2 * y := mul_le_mul h2 hy74 (by positivity) (by norm_num)
      linarith
    linarith

  set J := ⌈Real.log x⌉₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlogx)
  have hJx : Real.log x ≤ J := Nat.le_ceil _
  have hJlt : (J : ℝ) < Real.log x + 1 := Nat.ceil_lt_add_one hlogx.le
  have hη : 0 ≤ M * Real.log L / L := div_nonneg (mul_nonneg hM0 (Real.log_nonneg hL1)) (by linarith)
  have hδ : 0 < 1 - 27 / 100 * A := by linarith
  have hdens : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤ C2' * L ^ B * T ^ (A * (1 - σ)) := by
    intro σ h0 h1
    have hz := hZD T hT2 σ h0 h1
    have hnn : 0 ≤ T ^ (A * (1 - σ)) * L ^ B :=
      mul_nonneg (Real.rpow_nonneg hT0.le _) (pow_nonneg (by linarith) B)
    have := mul_le_mul_of_nonneg_right hC2a hnn
    calc _ ≤ C2 * T ^ (A * (1 - σ)) * Real.log T ^ B := hz
      _ = C2 * (T ^ (A * (1 - σ)) * L ^ B) := by rw [hLdef]; ring
      _ ≤ C2' * (T ^ (A * (1 - σ)) * L ^ B) := this
      _ = C2' * L ^ B * T ^ (A * (1 - σ)) := by ring
  have hS := zero_sum_le (Zf T) m (x := x) (T := T) (A := A) (D := C2' * L ^ B)
    (τ := 27 / 100) (η := M * Real.log L / L) (J := J) hx1 hJ1 hJx hTdef (by norm_num)
    (mul_nonneg hC2b (pow_nonneg (by linarith) B)) hη hδ (fun ρ hρ => hZ T ρ hρ) hfree hdens
  have hstepa : x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L))) ≤
      x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 27 / 100 * A - 7 / 250) hη
    linarith
  have hstepb : x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) = (L ^ (B + 3))⁻¹ := by
    have hlx : Real.log x = 100 / 27 * L := by linarith
    have hL0 : 0 < L := by linarith
    rw [Real.rpow_def_of_pos hx0]
    have harg : Real.log x * (-((7 / 250 : ℝ) * (M * Real.log L / L))) =
        -(((B + 3 : ℕ) : ℝ) * Real.log L) := by
      rw [hlx, hM]; push_cast; field_simp; ring
    rw [harg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hzero : ∑ ρ ∈ Zf T, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 4 := by
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    have hcoef : 0 ≤ Real.exp 1 * (C2' * L ^ B) :=
      mul_nonneg (Real.exp_pos 1).le (mul_nonneg hC2b (pow_nonneg (by linarith) B))
    calc _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) *
          x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L)))) := hS
      _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) * (L ^ (B + 3))⁻¹) := by
          rw [← hstepb]; gcongr
      _ ≤ 1 / 4 := zero_tail_le B hL1 hC2b (by linarith) hJ0 hLbig
  have hcore := core_step (Zf T) m hx0 hy0 (fun ρ hρ => hZ T ρ hρ)
    (hEF (x + y) (by linarith) T hT2 (by linarith)) (hEF x hx2 T hT2 hTx) hE hzero
  linarith

end Ingham

theorem H2_of_classical (h : ClassicalInputs) : H2 := H2_of_PsiSP (PsiSP_of_classical h)

end OMA.E1095.H2
end

section

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2

def zeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

open Classical in

noncomputable def Zf (T : ℝ) : Finset ℂ :=
  if h : (zeroSet T).Finite then h.toFinset else ∅

noncomputable def zmult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def PieceEF : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 2 ≤ T → T ≤ x →
    ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤
      C * x * Real.log x ^ 2 / T

def PieceNT : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∑ ρ ∈ Zf T, (zmult ρ : ℝ) ≤ C * T * Real.log T

def PieceZD : Prop :=
  ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
    ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
      C * T ^ (A * (1 - σ)) * Real.log T ^ B

def PieceZFR : Prop :=
  ∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
    ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|

lemma mem_zeroSet_of_mem_Zf {T : ℝ} {ρ : ℂ} (h : ρ ∈ Zf T) : ρ ∈ zeroSet T := by
  unfold Zf at h
  split_ifs at h with hf
  · exact hf.mem_toFinset.mp h
  · simp at h

lemma Zf_eq_empty {T : ℝ} (h : ¬ (zeroSet T).Finite) : Zf T = ∅ := by
  unfold Zf; simp [h]

lemma zeroSet_mono {T T' : ℝ} (h : T ≤ T') : zeroSet T ⊆ zeroSet T' := by
  intro ρ ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4.trans h⟩

lemma pow_le_two_pow_mul {L : ℝ} (hL : 1 / 2 ≤ L) {b B : ℕ} (hb : b ≤ B) :
    L ^ b ≤ 2 ^ B * L ^ B := by
  rcases le_or_gt 1 L with h1 | h1
  · calc L ^ b ≤ L ^ B := pow_le_pow_right₀ h1 hb
      _ ≤ 2 ^ B * L ^ B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · have h0 : 0 ≤ L := by linarith
    have hLb : L ^ b ≤ 1 := pow_le_one₀ h0 h1.le
    have : 1 ≤ 2 ^ B * L ^ B := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    linarith

lemma ZD_full (hNT : PieceNT) (hZD : PieceZD) :
    ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C * T ^ (A * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨C1, hC1⟩ := hNT
  obtain ⟨A, B, C, hA, hC⟩ := hZD
  refine ⟨max A 2, max B 1, (|C| + |C1|) * 2 ^ (max B 1), max_le hA (by norm_num), ?_⟩
  intro T hT σ hσ0 hσ1
  set B' := max B 1
  set A' := max A 2
  have hT1 : 1 ≤ T := by linarith
  have hL : 1 / 2 ≤ Real.log T := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hS0 : 0 ≤ ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hP0 : 0 ≤ T ^ (A' * (1 - σ)) := by positivity
  have hQ0 : 0 ≤ 2 ^ B' * Real.log T ^ B' := by positivity
  rcases le_or_gt (1 / 2) σ with hσ | hσ
  · have h1 := hC T hT σ hσ hσ1
    have hpow : T ^ (A * (1 - σ)) ≤ T ^ (A' * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hlog : Real.log T ^ B ≤ 2 ^ B' * Real.log T ^ B' := pow_le_two_pow_mul hL (le_max_left _ _)
    calc _ ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B := h1
      _ ≤ |C| * (T ^ (A * (1 - σ)) * Real.log T ^ B) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) := by
          gcongr
      _ ≤ (|C| + |C1|) * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by
          have : |C| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) =
              |C| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by ring
          rw [this]
          have : 0 ≤ |C1| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by positivity
          nlinarith
  · have hsub : ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        ∑ ρ ∈ Zf T, (zmult ρ : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have h1 := hC1 T hT
    have hpow : T ≤ T ^ (A' * (1 - σ)) := by
      conv_lhs => rw [← Real.rpow_one T]
      apply Real.rpow_le_rpow_of_exponent_le hT1
      have : (2 : ℝ) ≤ A' := le_max_right _ _
      nlinarith
    have hlog : Real.log T ^ 1 ≤ 2 ^ B' * Real.log T ^ B' :=
      pow_le_two_pow_mul hL (le_max_right _ _)
    rw [pow_one] at hlog
    calc _ ≤ C1 * T * Real.log T := hsub.trans h1
      _ ≤ |C1| * (T * Real.log T) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
      _ ≤ |C1| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) := by
          gcongr
      _ ≤ (|C| + |C1|) * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by
          have : |C1| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) =
              |C1| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by ring
          rw [this]
          have : 0 ≤ |C| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by positivity
          nlinarith

lemma loglog_div_antitone {u v : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) (huv : u ≤ v) :
    Real.log (Real.log v) / Real.log v ≤ Real.log (Real.log u) / Real.log u := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : Real.exp 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; exact hu
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  exact Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hlu)
    (Set.mem_Ici.mpr (hlu.trans hlv)) hlv

lemma loglog_div_nonneg {u : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) :
    0 ≤ Real.log (Real.log u) / Real.log u := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : Real.exp 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; exact hu
  have h1 : 1 ≤ Real.log u := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlu
  apply div_nonneg _ (by linarith)
  exact Real.log_nonneg h1

lemma loglog_div_tendsto :
    Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp Real.tendsto_log_atTop

lemma ZFR_family (hZ : PieceZFR) : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ Zf T,
    ρ.re ≤ 1 - M * Real.log (Real.log T) / Real.log T := by
  intro M
  set M' := max M 0
  obtain ⟨T0, hT0⟩ := hZ M'
  set T1 := max T0 (Real.exp (Real.exp 1))
  have hT1e : Real.exp (Real.exp 1) ≤ T1 := le_max_right _ _

  have hMM : ∀ T : ℝ, Real.exp (Real.exp 1) ≤ T →
      1 - M' * Real.log (Real.log T) / Real.log T ≤ 1 - M * Real.log (Real.log T) / Real.log T := by
    intro T hT
    have h0 := loglog_div_nonneg hT
    rw [mul_div_assoc, mul_div_assoc]
    have : M * (Real.log (Real.log T) / Real.log T) ≤ M' * (Real.log (Real.log T) / Real.log T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    linarith
  by_cases hfin : (zeroSet T1).Finite
  ·
    obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ zeroSet T1, ρ.re ≤ 1 - ε := by
      rcases (hfin.toFinset).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun ρ hρ => ?_⟩
        have : ρ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hρ
        rw [he] at this; simp at this
      · obtain ⟨ρ0, hρ0, hmax⟩ := hfin.toFinset.exists_max_image (fun ρ => ρ.re) hne
        have h0 := hfin.mem_toFinset.mp hρ0
        refine ⟨1 - ρ0.re, by linarith [h0.2.2.1], fun ρ hρ => ?_⟩
        have := hmax ρ (hfin.mem_toFinset.mpr hρ)
        linarith
    have hev : ∀ᶠ T : ℝ in atTop, M' * (Real.log (Real.log T) / Real.log T) < ε := by
      have h := loglog_div_tendsto.const_mul M'
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    filter_upwards [hev, eventually_ge_atTop T1] with T hTε hT ρ hρ
    have hTe : Real.exp (Real.exp 1) ≤ T := hT1e.trans hT
    refine le_trans ?_ (hMM T hTe)
    obtain ⟨hz, hre0, hre1, him⟩ := mem_zeroSet_of_mem_Zf hρ
    rcases le_or_gt |ρ.im| T1 with hlow | hhigh
    · have := hεS ρ ⟨hz, hre0, hre1, hlow⟩
      rw [mul_div_assoc]; linarith
    · have hT0' : T0 ≤ |ρ.im| := (le_max_left _ _).trans hhigh.le
      have h1 := hT0 ρ hz hre0 hre1 hT0'
      have hγe : Real.exp (Real.exp 1) ≤ |ρ.im| := hT1e.trans hhigh.le
      have hmono := loglog_div_antitone hγe him
      have hM0 : 0 ≤ M' := le_max_right _ _
      rw [mul_div_assoc] at h1 ⊢
      have : M' * (Real.log (Real.log T) / Real.log T) ≤
          M' * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) :=
        mul_le_mul_of_nonneg_left hmono hM0
      linarith
  ·
    filter_upwards [eventually_ge_atTop T1] with T hT ρ hρ
    have hinf : ¬ (zeroSet T).Finite := fun h => hfin (h.subset (zeroSet_mono hT))
    rw [Zf_eq_empty hinf] at hρ
    simp at hρ

theorem classical_of_pieces (hEF : PieceEF) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) :
    ClassicalInputs := by
  refine ⟨Zf, zmult, ?_, hEF, ZD_full hNT hZD, ZFR_family hZFR⟩
  intro T ρ hρ
  obtain ⟨_, h1, h2, _⟩ := mem_zeroSet_of_mem_Zf hρ
  exact ⟨h1, h2⟩

theorem H2_of_pieces (hEF : PieceEF) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) : H2 :=
  H2_of_classical (classical_of_pieces hEF hNT hZD hZFR)

end OMA.E1095.H2
end

section

section
open scoped BigOperators ArithmeticFunction

open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

structure ZeroConfig where

  carrier : Set ℂ

  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ

  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

end ZeroConfig

namespace Params

end Params

namespace ZeroConfig

end ZeroConfig

end Zeta23

end
end

section
open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂

lemma finsum_mult_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) :
    ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have htf : t.Finite := (Z.window_finite T₁ T₂).subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst

end Zeta23.ZeroConfig

end
end

section
open scoped BigOperators ComplexConjugate

open Complex Set

noncomputable section

namespace Zeta23

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

structure ZetaSeam : Prop where

  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ

  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)

  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ

  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl

variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (zetaZeros hs).carrier = {ρ | IsNontrivialZero ρ} := rfl

@[simp] lemma zetaZeros_mult : (zetaZeros hs).mult = zeroMult := rfl

lemma zetaZeros_window : (zetaZeros hs).window T₁ T₂ = zerosIn T₁ T₂ := by
  ext ρ; simp [ZeroConfig.window, zerosIn]

@[simp] lemma zetaZeros_N : (zetaZeros hs).N T₁ T₂ = Ncount T₁ T₂ := by
  simp [ZeroConfig.N, Ncount, zetaZeros_window]

end seam_rfl

lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2

end Zeta23

end
end

section
open Complex Set Filter Topology

noncomputable section

namespace Zeta23

lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  ·
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩

theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩

theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end
end

section
open Complex

open scoped ComplexConjugate

namespace Zeta23

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp

theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3

theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  ·
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23

end

section
noncomputable section

namespace Zeta23

theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect

def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam

@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl

@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = zeroMult := rfl

@[simp] lemma zetaZeroConfig_N (T₁ T₂ : ℝ) : zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂ :=
  zetaZeros_N _ _ _

theorem zerosIn_finite (T₁ T₂ : ℝ) : (zerosIn T₁ T₂).Finite := by
  simpa [zetaZeros_window] using (zetaZeros zetaSeam).window_finite T₁ T₂

end Zeta23

end
end

section
open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory

lemma AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono analytic
        (Metric.closedBall_subset_closedBall hyp_r))
  · rw [frontier_closedBall']
    exact cond
  · rw [Metric.closure_closedBall]
    exact wInS

def SetOfZeros (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}

lemma finiteSetOfZeros_mono {r : ℝ} {f : ℂ → ℂ}
    (r_lt_one : r < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) :
    (SetOfZeros r f).Finite := by
  apply Set.Finite.subset finiteZeros
  unfold SetOfZeros
  refine setOf_subset_setOf.mpr ?_
  intro z hz
  exact ⟨by linarith, hz.2⟩

open Classical

noncomputable def ZeroFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : AnalyticAt ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0

lemma ZeroFactorization {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (RleOne : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0)
    (hρ : ρ ∈ SetOfZeros R f) :
    ∃ h_ρ : ℂ → ℂ, AnalyticAt ℂ h_ρ ρ ∧ h_ρ ρ ≠ 0 ∧ ZeroFactor f ρ = h_ρ ρ ∧
      f =ᶠ[nhds ρ] fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ * h_ρ z := by
  have zero_mem_closedBall : 0 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero, norm_zero]
    exact zero_le_one
  have ρ_mem_closedBall : ρ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero]
    linarith[hρ.1]
  have orderAtZeroIsZero : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp fun a a_1 ↦ hf_neq_zero_at_zero a)
  have finiteOrder : analyticOrderAt f ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hfAnalytic (Metric.isPreconnected_closedBall) zero_mem_closedBall ρ_mem_closedBall (lt_top_iff_ne_top.mp ?_)
    rw[orderAtZeroIsZero]
    exact ENat.top_pos
  have AnalyticAt_ρ : AnalyticAt ℂ f ρ := by exact (hfAnalytic ρ ρ_mem_closedBall)
  obtain ⟨h_ρ, h_ρ_neq_zero_at_zero, f_eq⟩ := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose_spec
  set g := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose
  refine ⟨g, h_ρ, h_ρ_neq_zero_at_zero, ?_, f_eq⟩
  simp only [ZeroFactor, AnalyticAt_ρ, ↓reduceDIte, ne_eq, finiteOrder, not_false_eq_true,
    smul_eq_mul, g]

noncomputable def Cf (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    if _ : z ∈ SetOfZeros r f then
      ZeroFactor f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (analyticOrderNatAt f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (analyticOrderNatAt f ρ)
  else 1

lemma analyticAt_finset_prod_sub_pow (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun z => ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s' hne ih =>
    have : (fun z => ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) = fun z => (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext fun z => Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul ih

lemma CfAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by
  intro w hw
  unfold Cf
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    by_cases w_in_zeros : w ∈ SetOfZeros r f
    · obtain ⟨h_w, hh_w_analytic, hh_w_w_ne_zero, hh_w_eq⟩ := ZeroFactorization (by linarith) (hfAnalytic.mono (Metric.closedBall_subset_closedBall (by linarith))) hf_neq_zero_at_zero w_in_zeros;
      have h_eq : ∀ᶠ z in nhds w, (if h : z ∈ SetOfZeros r f then ZeroFactor f z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {z}, (z - ρ) ^ analyticOrderNatAt f ρ else f z / ∏ ρ ∈ finite_zeros_mono.toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) = h_w z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {w}, (z - ρ) ^ analyticOrderNatAt f ρ := by
        filter_upwards [ hh_w_eq.2, hh_w_analytic.continuousAt.eventually_ne hh_w_w_ne_zero ] with z hz hz';
        by_cases h : z = w
        · subst h
          rw [dif_pos w_in_zeros]
          congr 1
          exact hh_w_eq.1
        · have z_not_in : z ∉ SetOfZeros r f := by
            intro hmem
            have hfz : f z = 0 := hmem.2
            rw [hz] at hfz
            exact absurd hfz (mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_ne h)) hz')
          rw [dif_neg z_not_in, hz]
          have hw_mem : w ∈ finite_zeros_mono.toFinset := finite_zeros_mono.mem_toFinset.mpr w_in_zeros
          rw [Finset.prod_eq_prod_sdiff_singleton_mul hw_mem (fun ρ => (z - ρ) ^ analyticOrderNatAt f ρ)]
          rw [mul_comm ((z - w) ^ analyticOrderNatAt f w) (h_w z)]
          rw [mul_div_mul_right _ _ (pow_ne_zero _ (sub_ne_zero_of_ne h))]
      apply hh_w_analytic.div _ _ |> fun h => h.congr _;
      · use fun z => ∏ ρ ∈ finite_zeros_mono.toFinset \ { w }, ( z - ρ ) ^ analyticOrderNatAt f ρ;
      · exact analyticAt_finset_prod_sub_pow _ _ _
      · simp only [Finset.prod_eq_zero_iff, ne_eq, pow_eq_zero_iff', Finset.mem_sdiff, Finite.mem_toFinset, Finset.mem_singleton, not_exists, not_and,
          Decidable.not_not, and_imp]
        intro x _ h_ne_w
        exact fun h_eq_w => absurd (sub_eq_zero.mp h_eq_w).symm h_ne_w
      · filter_upwards [ h_eq ] with z hz using hz.symm
    · apply AnalyticAt.congr _ _
      · exact fun z => f z / ∏ ρ ∈ finite_zeros_mono.toFinset, ( z - ρ ) ^ analyticOrderNatAt f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Metric.mem_closedBall.mpr <| le_trans hw.out <| by linarith )
        · exact analyticAt_finset_prod_sub_pow _ _ _
        · simp only [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          sub_eq_zero, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact fun h => absurd h w_in_zeros
      · filter_upwards [ IsOpen.mem_nhds ( isOpen_compl_iff.mpr finite_zeros_mono.isClosed ) w_in_zeros ] with z hz
        split_ifs with h
        · exact absurd h hz
        · rfl
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticAt_const

noncomputable def BlaschkeB (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    (Cf r f) z * (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (analyticOrderNatAt f ρ))
  else 1

lemma BlaschkeAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (BlaschkeB r R f) (Metric.closedBall (0 : ℂ) R) := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  unfold BlaschkeB
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    refine AnalyticOnNhd.mul (CfAnalytic r_lt_R R_lt_one hfAnalytic hf_neq_zero_at_zero) (Finset.analyticOnNhd_fun_prod (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset ?_)
    intro w hw
    refine AnalyticOnNhd.fun_pow (AnalyticOnNhd.sub (analyticOnNhd_const) (AnalyticOnNhd.div (AnalyticOnNhd.mul (analyticOnNhd_id) (analyticOnNhd_const)) (analyticOnNhd_const) ?_)) (analyticOrderAt f w).toNat
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticOnNhd_const

lemma BlaschkeOfZero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ‖BlaschkeB r R f 0‖ =
      ‖f 0‖ * (∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ (analyticOrderNatAt f ρ)) := by
  have zero_not_zero : ¬(0 ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    simp only [norm_zero, not_and]
    intro r
    exact mem_support.mp hf_neq_zero_at_zero
  unfold BlaschkeB Cf
  simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, zero_not_zero, ↓reduceDIte, zero_sub, zero_mul, zero_div, sub_zero,
    Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow, norm_neg, norm_real, norm_eq_abs]
  rw[div_eq_mul_inv, mul_assoc, abs_of_pos (by linarith)]
  refine (mul_right_inj' (norm_ne_zero_iff.mpr hf_neq_zero_at_zero)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp only [div_eq_inv_mul, mul_pow, inv_pow]

lemma DiskBound {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) (fz_bound : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖BlaschkeB r R f z‖ ≤ B := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (Std.IsPreorder.le_refl R) (AnalyticOnNhd.analyticOn (BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic hf_neq_zero_at_zero)) ?_ hz
  intro w hw
  rw[mem_sphere_iff_norm, sub_zero] at hw
  have hw_not_in : ¬(w ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    intro le_r
    linarith
  have Bf_eq_f_at_w : ‖BlaschkeB r R f w‖ = ‖f w‖ := by
    unfold BlaschkeB Cf
    simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, hw_not_in, ↓reduceDIte, Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow]
    rw[div_eq_mul_inv, mul_assoc, mul_right_eq_self₀]
    by_cases fw_normZero : ‖f w‖ = 0
    · exact Or.inr fw_normZero
    · apply Or.inl
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro w' hw'_in
      have hfact : (R : ℂ) - w * starRingEnd ℂ w' / R = (conj w - conj w') * w / R := by
        rw[sub_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw, ofReal_pow]
        field_simp
      rw [hfact, norm_div, norm_mul, ← map_sub, norm_conj, Complex.norm_real, hw, Real.norm_of_nonneg (le_of_lt R_pos)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[Set.Finite.mem_toFinset] at hw'_in
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hw_not_in (h ▸ hw'_in)))
  rw[Bf_eq_f_at_w]
  exact fz_bound w (le_of_eq hw)

theorem ZerosBound {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have hf0_ne_zero : f 0 ≠ 0 := by rw [hf0_eq_one]; exact one_ne_zero
  have blaschke_eq := BlaschkeOfZero r_pos r_lt_one r_lt_R finiteZeros hf0_ne_zero
  rw[hf0_eq_one, norm_one, one_mul] at blaschke_eq
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by simp only [lt_div_iff₀ r_pos, one_mul, r_lt_R])), ← Real.log_pow]
  refine Real.log_le_log (pow_pos (div_pos R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ
      = ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / r) ^ analyticOrderNatAt f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ analyticOrderNatAt f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) _
      · intro ρ hρ
        have hρ_mem := (finiteSetOfZeros_mono r_lt_one finiteZeros).mem_toFinset.mp hρ
        refine pow_le_pow_left₀ (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) ?_ _
        refine div_le_div_of_nonneg_left (le_of_lt R_pos) (norm_pos_iff.mpr ?_) (hρ_mem.1)
        rintro rfl
        exact hf0_ne_zero hρ_mem.2
    _ ≤ B := by
      rw[← blaschke_eq]
      exact DiskBound r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
        hf0_ne_zero fz_bound (Metric.mem_closedBall_self (le_of_lt R_pos))

end

section
namespace Complex

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

end

abbrev HolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s

section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end

section
open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory

lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory

lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory

lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

end

section
open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23

namespace RvM

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

theorem zeta_growth_right_at (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have h := norm_riemannZeta_le_of_re_pos hσpos hs1
  have h1' : 1 / ‖1 - s‖ ≤ 1 := by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ' : (3 : ℝ) / 20 ≤ s.re := by
    have := hσ; norm_num at this ⊢; linarith
  have h2 : ‖s‖ / s.re ≤ 1 + 20 / 3 * |s.im| := by
    have hn : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at hn
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := by gcongr
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (3 / 20) := by gcongr
      _ = 1 + 20 / 3 * |s.im| := by ring
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith [h, h1', h2, ht]

theorem zeta_growth_right :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A :=
  ⟨1, 20 / 3, by norm_num, zeta_growth_right_at⟩

theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith

  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring

  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

theorem norm_riemannZeta_ge_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - riemannZeta s‖ ≤ ‖riemannZeta s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith

lemma one_third_lt_two_sub_pi_sq_div_six : (1 / 3 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem zeta_lower_bound_two : ∀ t : ℝ, (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := by
  intro t
  have h := norm_riemannZeta_ge_of_two_le_re (s := 2 + t * I) (by simp)
  linarith [one_third_lt_two_sub_pi_sq_div_six]

end RvM

end Zeta23

end
end

section
open Set

noncomputable section

namespace Zeta23

@[simp] lemma reflect_re (ρ : ℂ) : (reflect ρ).re = 1 - ρ.re := by simp [reflect]

@[simp] lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]

@[simp] lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by
  simp [reflect]

lemma reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_reflect

namespace ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma reflect_mem_window {ρ : ℂ} (h : ρ ∈ Z.window T₁ T₂) : reflect ρ ∈ Z.window T₁ T₂ :=
  ⟨Z.reflect_mem ρ h.1, by simpa [reflect_im] using h.2⟩

theorem N_le_two_mul_half :
    (Z.N T₁ T₂ : ℝ) ≤ 2 * ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ) := by
  have hW : (Z.window T₁ T₂).Finite := Z.window_finite T₁ T₂
  set A := Z.window T₁ T₂ ∩ {ρ | ρ.re < 1 / 2} with hAdef
  set B := Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re} with hBdef
  have hA : A.Finite := hW.subset inter_subset_left
  have hB : B.Finite := hW.subset inter_subset_left
  have hWAB : Z.window T₁ T₂ = A ∪ B := by
    ext ρ
    simp only [hAdef, hBdef, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_ge ρ.re (1 / 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_setOf_eq] at h1 h2
    linarith
  have hN : Z.N T₁ T₂ = ∑ᶠ ρ ∈ A, Z.mult ρ + ∑ᶠ ρ ∈ B, Z.mult ρ := by
    unfold ZeroConfig.N
    rw [hWAB, finsum_mem_union hdisj hA hB]
  have himage : reflect '' A ⊆ B := by
    rintro _ ⟨ρ, ⟨hρW, hlt⟩, rfl⟩
    refine ⟨Z.reflect_mem_window T₁ T₂ hρW, ?_⟩
    simp only [mem_setOf_eq, reflect_re] at hlt ⊢
    linarith
  have hAB : ∑ᶠ ρ ∈ A, Z.mult ρ ≤ ∑ᶠ ρ ∈ B, Z.mult ρ := by
    calc ∑ᶠ ρ ∈ A, Z.mult ρ = ∑ᶠ ρ ∈ A, Z.mult (reflect ρ) :=
          finsum_mem_congr rfl (fun ρ hρ => (Z.mult_reflect ρ hρ.1.1).symm)
      _ = ∑ᶠ σ ∈ reflect '' A, Z.mult σ := (finsum_mem_image reflect_injective.injOn).symm
      _ ≤ ∑ᶠ σ ∈ B, Z.mult σ := Z.finsum_mult_mono T₁ T₂ himage inter_subset_left
  have hcast : (∑ᶠ ρ ∈ B, (Z.mult ρ : ℝ)) = ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
      Nat.cast_sum]
  rw [hcast, hN]
  have hAB' : ((∑ᶠ ρ ∈ A, Z.mult ρ : ℕ) : ℝ) ≤ ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    exact_mod_cast hAB
  push_cast
  linarith

end ZeroConfig

end Zeta23

end
end

section
open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM

theorem riemannZeta_zeros_finite_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hK.elim_nhds_subcover t (fun z _ => ht z)
  refine (I.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  rintro ρ ⟨hρK, hρ⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ⟩

def gfun (s₀ c u : ℂ) (z : ℂ) : ℂ := riemannZeta (s₀ + c * z) * u

lemma comp_affine_analyticAt {s₀ c z : ℂ} (h : s₀ + c * z ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (s₀ + c * z)) z := by
  have hζ : AnalyticAt ℂ riemannZeta (s₀ + c * z) := riemannZeta_analyticOnNhd_compl_one _ h
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) z := by fun_prop
  exact hζ.comp_of_eq haff rfl

lemma gfun_analyticAt {s₀ c u z : ℂ} (h : s₀ + c * z ≠ 1) : AnalyticAt ℂ (gfun s₀ c u) z := by
  have h1 := comp_affine_analyticAt h
  have h2 : AnalyticAt ℂ (fun _ : ℂ => u) z := analyticAt_const
  have := h1.mul h2
  exact this

lemma analyticOrderNatAt_gfun {s₀ c u w : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) (h : s₀ + c * w ≠ 1) :
    analyticOrderNatAt (gfun s₀ c u) w = zeroMult (s₀ + c * w) := by
  unfold analyticOrderNatAt zeroMult gfun
  congr 1
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => riemannZeta (s₀ + c * z)) w := comp_affine_analyticAt h
  have hmul : (fun z ↦ riemannZeta (s₀ + c * z) * u) =
      (fun z => riemannZeta (s₀ + c * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const]
  have hconst : analyticOrderAt (fun _ : ℂ => u) w = 0 :=
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu
  rw [hconst, add_zero]
  have hderiv : deriv (fun z : ℂ => s₀ + c * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hc
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) haff hderiv
  simpa [Function.comp_def] using this

def NhalfR (t : ℝ) : ℝ := ∑ᶠ ρ ∈ zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re}, (zeroMult ρ : ℝ)

theorem half_count_large :
    ∃ A₁ : ℝ, ∀ t : ℝ, 4 ≤ |t| → NhalfR t ≤ A₁ * Real.log (|t| + 3) := by
  obtain ⟨A, C, hC, hgrowth⟩ := zeta_growth_right
  have hL := zeta_lower_bound_two
  set A' : ℝ := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _

  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  refine ⟨1 / Real.log (R / r) * (|Real.log (3 * C)| + 2 * A'), fun t ht => ?_⟩

  set c₀ : ℂ := 2 + (t + 1/2 : ℝ) * I with hc₀
  set κ : ℂ := ((19/10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hζc₀ : (1/3 : ℝ) ≤ ‖riemannZeta c₀‖ := by simpa [hc₀] using hL (t + 1/2)
  have hζc₀ne : riemannZeta c₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc₀; norm_num at hζc₀
  set u : ℂ := (riemannZeta c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hζc₀ne
  have hnu : ‖u‖ ≤ 3 := by
    rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  set g : ℂ → ℂ := gfun c₀ κ u with hg

  have hc₀1 : |t + 1/2| ≤ ‖c₀ - 1‖ := by
    have : (c₀ - 1).im = t + 1/2 := by simp [hc₀]
    rw [← this]; exact Complex.abs_im_le_norm _
  have ht' : 3.5 ≤ |t + 1/2| := by
    rcases le_abs'.mp ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → |t + 1/2| - 1.9 * ‖z‖ ≤ ‖c₀ + κ * z - 1‖ := by
    intro z hz
    have h1 : ‖c₀ - 1‖ - ‖κ * z‖ ≤ ‖c₀ + κ * z - 1‖ := by
      have := norm_sub_norm_le (c₀ - 1) (-(κ * z))
      rw [norm_neg] at this
      have e : c₀ - 1 - -(κ * z) = c₀ + κ * z - 1 := by ring
      rw [e] at this; linarith
    rw [norm_mul, hnormκ] at h1; linarith
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 1 → c₀ + κ * z ≠ 1 := by
    intro z hz h
    have := hdist z hz
    rw [h, sub_self, norm_zero] at this
    nlinarith

  have hfAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact gfun_analyticAt (hne1 z hz)
  have hg0 : g 0 = 1 := by simp [hg, gfun, hu, hζc₀ne]
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall c₀ (1.9 : ℝ))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    refine ⟨c₀ + κ * z, ⟨?_, hne1 z hz, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; nlinarith [norm_nonneg z]
    · simpa [hg, gfun, hu0] using hgz
    · show (c₀ + κ * z - c₀) / κ = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hκ0]
  set B : ℝ := 3 * C * (|t| + 6) ^ A' with hB
  have hBpos : 0 < B := by positivity
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num [hR])
    set s : ℂ := c₀ + κ * z with hs
    have hsre : (0.15:ℝ) ≤ s.re := by
      have : s.re = 2 + 1.9 * z.re := by norm_num [hs, hc₀, hκ]
      rw [this]
      obtain ⟨h1, -⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
      rw [hR] at h1; nlinarith
    have hs1 : 1 ≤ ‖s - 1‖ := by have := hdist z hz1; rw [hR] at hz; nlinarith
    have hsim : |s.im| + 3 ≤ |t| + 6 := by
      have : s.im = t + 1/2 + 1.9 * z.im := by norm_num [hs, hc₀, hκ]
      rw [this]
      have hzi := (abs_im_le_norm z).trans hz; rw [hR] at hzi
      have h1 := abs_add_le (t + 1/2) (1.9 * z.im)
      have h2 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]; nlinarith
      have h3 : |t + 1/2| ≤ |t| + 1/2 := by simpa using abs_add_le t (1/2)
      linarith
    have h1 : ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A := hgrowth s hsre hs1
    have hbase : 1 ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    have h2 : (|s.im| + 3) ^ A ≤ (|s.im| + 3) ^ A' := Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)
    have h3 : (|s.im| + 3) ^ A' ≤ (|t| + 6) ^ A' := Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) hsim hA'0
    calc ‖g z‖ = ‖riemannZeta s‖ * ‖u‖ := by simp [hg, gfun, hs]
      _ ≤ (C * (|t| + 6) ^ A') * 3 := by
          apply mul_le_mul (h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hC.le))) hnu (norm_nonneg _)
          positivity
      _ = B := by rw [hB]; ring
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz

  set W : Set ℂ := zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re} with hW
  have hWfin : W.Finite := (zetaZeroConfig.window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀) / κ with hφ
  have hφinj : Function.Injective φ := by
    intro a b h; simp only [hφ] at h
    have := congrArg (fun w => c₀ + κ * w) h
    simpa [mul_div_cancel₀ _ hκ0] using this
  have hφinv : ∀ ρ, c₀ + κ * φ ρ = ρ := by intro ρ; simp only [hφ]; field_simp; ring
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    simp only [Set.Finite.mem_toFinset]
    have hρ : IsNontrivialZero ρ := hρZ
    refine ⟨?_, ?_⟩
    ·
      simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ (by norm_num), hr]
      have hre : (ρ - c₀).re = ρ.re - 2 := by simp [hc₀]
      have him : (ρ - c₀).im = ρ.im - (t + 1/2) := by simp [hc₀]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have := hρ.2.2; have := hρre.out
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
    · show g (φ ρ) = 0
      simp only [hg, gfun, hφinv]; rw [hρ.1, zero_mul]
  have hmult : ∀ ρ ∈ W, (zeroMult ρ : ℝ) = (analyticOrderNatAt g (φ ρ) : ℝ) := by
    rintro ρ ⟨⟨hρZ, -, -⟩, -⟩
    have hρ : IsNontrivialZero ρ := hρZ
    rw [analyticOrderNatAt_gfun hκ0 hu0 (by rw [hφinv]; exact hρ.not_trivial.2), hφinv]

  have hsum : NhalfR t ≤ ((∑ ρ' ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset,
      analyticOrderNatAt g ρ' : ℕ) : ℝ) := by
    unfold NhalfR
    rw [← hW, finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt g w : ℝ))
        (fun a _ b _ h => hφinj h)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity

  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hlog6 : Real.log (|t| + 6) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity); nlinarith [abs_nonneg t]
  have hlogB : Real.log B ≤ (|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3) := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have h1 := le_abs_self (Real.log (3 * C))
    have h2 : |Real.log (3 * C)| ≤ |Real.log (3 * C)| * Real.log (|t| + 3) :=
      le_mul_of_one_le_right (abs_nonneg _) hlog3
    have h3 : A' * Real.log (|t| + 6) ≤ A' * (2 * Real.log (|t| + 3)) :=
      mul_le_mul_of_nonneg_left hlog6 hA'0
    linarith
  calc NhalfR t ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3)) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
    _ = _ := by ring

theorem count_small (t : ℝ) (ht : |t| ≤ 4) : (Ncount t (t + 1) : ℝ) ≤ Ncount (-4) 5 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hsub : zetaZeroConfig.window t (t + 1) ⊆ zetaZeroConfig.window (-4) 5 := by
    rintro ρ ⟨hρ, ha, hb⟩; exact ⟨hρ, by linarith, by linarith⟩
  have h' : zetaZeroConfig.N t (t + 1) ≤ zetaZeroConfig.N (-4) 5 :=
    zetaZeroConfig.finsum_mult_mono (-4) 5 hsub subset_rfl
  rw [zetaZeroConfig_N, zetaZeroConfig_N] at h'
  exact_mod_cast h'

theorem zeta_local_zero_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₁, hA₁⟩ := half_count_large
  set K : ℝ := (Ncount (-4) 5 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (max (2 * A₁) K), le_max_left _ _, fun t => ?_⟩
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hhalf : (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := by
    have := zetaZeroConfig.N_le_two_mul_half t (t + 1)
    simpa [NhalfR, zetaZeroConfig_N] using this
  rcases le_or_gt 4 |t| with ht | ht
  · calc (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := hhalf
      _ ≤ 2 * (A₁ * Real.log (|t| + 3)) := by
          have := hA₁ t ht; nlinarith
      _ = (2 * A₁) * Real.log (|t| + 3) := by ring
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_left _ _) (le_max_right _ _)
  · calc (Ncount t (t + 1) : ℝ) ≤ K := count_small t ht.le
      _ ≤ K * Real.log (|t| + 3) := le_mul_of_one_le_right hK0 hlog3
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_right _ _) (le_max_right _ _)

end Zeta23.RvM

end
end

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2

lemma zeroSet_subset_windows (T : ℝ) :
    zeroSet T ⊆ ⋃ k ∈ Finset.Ico (-⌈T⌉ - 1) ⌈T⌉, Zeta23.zerosIn (k : ℝ) ((k : ℝ) + 1) := by
  intro ρ ⟨hz, h0, h1, him⟩
  obtain ⟨hl, hu⟩ := abs_le.mp him
  simp only [Set.mem_iUnion]
  refine ⟨⌈ρ.im⌉ - 1, ?_, ⟨⟨hz, h0, h1⟩, ?_, ?_⟩⟩
  · rw [Finset.mem_Ico]
    constructor
    · have h2 : ((-⌈T⌉ : ℤ) : ℝ) ≤ ρ.im := by
        push_cast; linarith [Int.le_ceil T]
      have h3 := Int.ceil_le_ceil h2
      rw [Int.ceil_intCast] at h3
      omega
    · have : ⌈ρ.im⌉ ≤ ⌈T⌉ := Int.ceil_le_ceil hu
      omega
  · push_cast; linarith [Int.ceil_lt_add_one ρ.im, Int.le_ceil ρ.im]
  · push_cast; linarith [Int.le_ceil ρ.im]

lemma zeroSet_finite (T : ℝ) : (zeroSet T).Finite :=
  (Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => Zeta23.zerosIn_finite _ _)).subset
    (zeroSet_subset_windows T)

lemma fiber_le (T : ℝ) (k : ℤ) :
    ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) ≤
      (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) := by
  have hfin := Zeta23.zerosIn_finite (k : ℝ) ((k : ℝ) + 1)
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρ, hk⟩ := hρ
    obtain ⟨hz, h0, h1, _⟩ := mem_zeroSet_of_mem_Zf hρ
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨hz, h0, h1⟩, ?_, ?_⟩
    · have := Int.ceil_lt_add_one ρ.im
      have h : ((⌈ρ.im⌉ - 1 : ℤ) : ℝ) = k := by rw [hk]
      push_cast at h; linarith
    · have := Int.le_ceil ρ.im
      have h : ((⌈ρ.im⌉ - 1 : ℤ) : ℝ) = k := by rw [hk]
      push_cast at h; linarith
  · intros; positivity

theorem pieceNT_proof : PieceNT := by
  obtain ⟨A, hA1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨12 * A, fun T hT => ?_⟩
  have hfin := zeroSet_finite T
  have hZf : Zf T = hfin.toFinset := by unfold Zf; rw [dif_pos hfin]
  set N : ℤ := ⌈T⌉ with hN
  have hNT : (N : ℝ) < T + 1 := Int.ceil_lt_add_one T
  have hTN : T ≤ N := Int.le_ceil T
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hstep : ∑ ρ ∈ Zf T, (zmult ρ : ℝ) =
      ∑ k ∈ Finset.Ico (-N - 1) N, ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ => ⌈ρ.im⌉ - 1) (t := Finset.Ico (-N - 1) N)]
    intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := mem_zeroSet_of_mem_Zf hρ
    have := zeroSet_subset_windows T ⟨hz, h0, h1, him⟩
    simp only [Set.mem_iUnion] at this
    obtain ⟨k, hk, ⟨_, hk1, hk2⟩⟩ := this
    have e : ⌈ρ.im⌉ - 1 = k := by
      have a : ⌈ρ.im⌉ ≤ k + 1 := Int.ceil_le.mpr (by push_cast; linarith)
      have b : k < ⌈ρ.im⌉ := Int.lt_ceil.mpr hk1
      omega
    rw [e]; exact hk
  have hbound : ∀ k ∈ Finset.Ico (-N - 1) N,
      ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) ≤ A * (3 * Real.log T) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine (fiber_le T k).trans ((hA k).trans ?_)
    have hkabs : |(k : ℝ)| + 3 ≤ T ^ 3 := by
      have h1 : (-(N : ℝ)) - 1 ≤ k := by exact_mod_cast hk.1
      have h2 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk.2
      have : |(k : ℝ)| ≤ T + 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_nonneg (T - 2), sq_nonneg T]
    have hl : Real.log (|(k : ℝ)| + 3) ≤ 3 * Real.log T := by
      have e3 : Real.log (T ^ 3) = 3 * Real.log T := by simpa using Real.log_pow 3 T
      rw [← e3]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkabs)
    exact mul_le_mul_of_nonneg_left hl (by linarith)
  rw [hstep]
  refine (Finset.sum_le_card_nsmul _ _ _ hbound).trans ?_
  rw [Int.card_Ico, nsmul_eq_mul]
  have hc : (((N - (-N - 1)).toNat : ℕ) : ℝ) ≤ 4 * T := by
    have hN0 : 0 ≤ N := by have : (0:ℝ) ≤ N := by linarith
                           exact_mod_cast this
    have : ((N - (-N - 1)).toNat : ℤ) = 2 * N + 1 := by omega
    have h : (((N - (-N - 1)).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast this
    rw [h]; linarith
  have hAl : 0 ≤ A * (3 * Real.log T) := by positivity
  calc _ ≤ 4 * T * (A * (3 * Real.log T)) := mul_le_mul_of_nonneg_right hc hAl
    _ = 12 * A * T * Real.log T := by ring

end OMA.E1095.H2
end

section

open Finset Complex

namespace OMA.E1095.ZD

noncomputable def ph (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(((t * Real.log n : ℝ)) : ℂ) * Complex.I)

lemma norm_ph (n : ℕ) (t : ℝ) : ‖ph n t‖ = 1 := by
  unfold ph
  rw [show -(((t * Real.log n : ℝ)) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ph_mul_conj (n : ℕ) (t s : ℝ) : ph n t * (starRingEnd ℂ) (ph n s) = ph n (t - s) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

lemma ph_zero (n : ℕ) : ph n 0 = 1 := by simp [ph]

lemma ph_neg (n : ℕ) (d : ℝ) : ph n (-d) = (starRingEnd ℂ) (ph n d) := by
  have := ph_mul_conj n 0 d
  rw [ph_zero, one_mul, zero_sub] at this
  exact this.symm

lemma wsq_le {s : Finset ℕ} (ω x : ℕ → ℝ) (hω : ∀ i ∈ s, 0 ≤ ω i) (h1 : ∑ i ∈ s, ω i ≤ 1) :
    (∑ i ∈ s, ω i * x i) ^ 2 ≤ ∑ i ∈ s, ω i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ω i)) (fun i => Real.sqrt (ω i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (ω i) * (Real.sqrt (ω i) * x i) = ω i * x i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hω i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (ω i) ^ 2 = ω i := fun i hi => Real.sq_sqrt (hω i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (ω i) * x i) ^ 2 = ω i * x i ^ 2 := by
    intro i hi; rw [mul_pow, e2 i hi]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  have hn : 0 ≤ ∑ i ∈ s, ω i * x i ^ 2 := sum_nonneg (fun i hi => mul_nonneg (hω i hi) (sq_nonneg _))
  calc _ ≤ _ := h
    _ ≤ 1 * ∑ i ∈ s, ω i * x i ^ 2 := mul_le_mul_of_nonneg_right h1 hn
    _ = _ := one_mul _

theorem halasz_dual {ι : Type*} (R : Finset ι) (t : ι → ℝ) (I J : Finset ℕ) (hIJ : I ⊆ J)
    (b : ℕ → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ J, ph n (t r - t s)‖ ≤ M) :
    ∑ r ∈ R, ‖∑ n ∈ I, b n * ph n (t r)‖ ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * M := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ι → ℂ, B = fun r => ∑ n ∈ I, b n * ph n (t r) := ⟨_, rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : ι → ℂ, xi = fun r => (starRingEnd ℂ) (B r) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℂ, C = fun n => ∑ r ∈ R, xi r * ph n (t r) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ r ∈ R, ‖B r‖ ^ 2 := ⟨_, rfl⟩
  have goal_eq : ∑ r ∈ R, ‖∑ n ∈ I, b n * ph n (t r)‖ ^ 2 = S := by
    rw [hS, hB]
  rw [goal_eq]
  have hS0 : 0 ≤ S := by rw [hS]; exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hxn : ∀ r, ‖xi r‖ = ‖B r‖ := fun r => by rw [hxi]; simp
  have h1 : (S : ℂ) = ∑ n ∈ I, b n * C n := by
    calc (S : ℂ) = ∑ r ∈ R, xi r * B r := by
          rw [hS]; push_cast
          apply sum_congr rfl; intro r _
          rw [hxi]; simp only
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      _ = ∑ r ∈ R, ∑ n ∈ I, b n * (xi r * ph n (t r)) := by
          apply sum_congr rfl; intro r _
          rw [hB]; simp only
          rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ = ∑ n ∈ I, ∑ r ∈ R, b n * (xi r * ph n (t r)) := sum_comm
      _ = _ := by
          apply sum_congr rfl; intro n _
          rw [hC]; simp only
          rw [mul_sum]
  have h2 : S ≤ ∑ n ∈ I, ‖b n‖ * ‖C n‖ := by
    have : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [← this, h1]
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq; apply sum_congr rfl; intros; rw [norm_mul]
  have h3 : S ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖C n‖ ^ 2 := by
    calc S ^ 2 ≤ (∑ n ∈ I, ‖b n‖ * ‖C n‖) ^ 2 := pow_le_pow_left₀ hS0 h2 2
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ n ∈ I, ‖C n‖ ^ 2 ≤ ∑ n ∈ J, ‖C n‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hIJ (fun _ _ _ => sq_nonneg _)

  set K : ι → ι → ℂ := fun r s => ∑ n ∈ J, ph n (t r - t s) with hK
  have h5 : ((∑ n ∈ J, ‖C n‖ ^ 2 : ℝ) : ℂ) = ∑ r ∈ R, ∑ s ∈ R, xi r * (starRingEnd ℂ) (xi s) * K r s := by
    push_cast
    have e : ∀ n, ((‖C n‖ : ℝ) : ℂ) ^ 2 = ∑ r ∈ R, ∑ s ∈ R, xi r * (starRingEnd ℂ) (xi s) * ph n (t r - t s) := by
      intro n
      rw [← Complex.mul_conj', hC]; simp only
      rw [map_sum, sum_mul_sum]
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro s _
      rw [map_mul, ← ph_mul_conj]; ring
    rw [sum_congr rfl (fun n _ => e n), sum_comm]
    apply sum_congr rfl; intro r _
    rw [sum_comm]
    apply sum_congr rfl; intro s _
    rw [hK]; simp only
    rw [mul_sum]
  have hKsym : ∀ r s, ‖K s r‖ = ‖K r s‖ := by
    intro r s
    rw [hK]; simp only
    have : ∑ n ∈ J, ph n (t s - t r) = (starRingEnd ℂ) (∑ n ∈ J, ph n (t r - t s)) := by
      rw [map_sum]; apply sum_congr rfl; intro n _
      rw [← ph_neg]; congr 1; ring
    rw [this, Complex.norm_conj]
  have h6 : ∑ n ∈ J, ‖C n‖ ^ 2 ≤ S * M := by
    have hq : 0 ≤ ∑ n ∈ J, ‖C n‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have : ∑ n ∈ J, ‖C n‖ ^ 2 = ‖((∑ n ∈ J, ‖C n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq]
    rw [this, h5]
    calc _ ≤ ∑ r ∈ R, ∑ s ∈ R, ‖xi r * (starRingEnd ℂ) (xi s) * K r s‖ := by
          refine (norm_sum_le _ _).trans ?_
          apply sum_le_sum; intro r _; exact norm_sum_le _ _
      _ ≤ ∑ r ∈ R, ∑ s ∈ R, ((‖xi r‖ ^ 2 / 2) * ‖K r s‖ + (‖xi s‖ ^ 2 / 2) * ‖K r s‖) := by
          apply sum_le_sum; intro r _; apply sum_le_sum; intro s _
          rw [norm_mul, norm_mul, Complex.norm_conj, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          nlinarith [sq_nonneg (‖xi r‖ - ‖xi s‖)]
      _ = ∑ r ∈ R, ∑ s ∈ R, (‖xi r‖ ^ 2 / 2) * ‖K r s‖ + ∑ r ∈ R, ∑ s ∈ R, (‖xi s‖ ^ 2 / 2) * ‖K r s‖ := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intros; rw [← sum_add_distrib]
      _ ≤ ∑ r ∈ R, (‖xi r‖ ^ 2 / 2) * M + ∑ s ∈ R, (‖xi s‖ ^ 2 / 2) * M := by
          apply add_le_add
          · apply sum_le_sum; intro r hr
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hM r hr) (by positivity)
          · rw [sum_comm]
            apply sum_le_sum; intro s hs
            rw [← mul_sum]
            have : ∑ r ∈ R, ‖K r s‖ = ∑ r ∈ R, ‖K s r‖ := sum_congr rfl (fun r _ => (hKsym r s).symm)
            rw [this]
            exact mul_le_mul_of_nonneg_left (hM s hs) (by positivity)
      _ = S * M := by
          rw [← sum_mul, ← add_mul, ← mul_two]
          have : ∑ r ∈ R, ‖xi r‖ ^ 2 / 2 = S / 2 := by
            rw [hS, ← sum_div]; congr 1; apply sum_congr rfl; intro r _; rw [hxn]
          rw [this]; ring
  have h7 : S ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (S * M) :=
    h3.trans (mul_le_mul_of_nonneg_left (h4.trans h6) (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hBn : 0 ≤ ∑ n ∈ I, ‖b n‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg hBn hM0
  · have : S * S ≤ S * ((∑ n ∈ I, ‖b n‖ ^ 2) * M) := by nlinarith
    exact le_of_mul_le_mul_left this h

lemma gdiff_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-u) - ((m + 1 : ℕ) : ℝ) ^ (-u) ≤ 1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := (m : ℝ) ^ u with ha
  set c : ℝ := ((m + 1 : ℕ) : ℝ) ^ u with hc
  have ha1 : 1 ≤ a := Real.one_le_rpow hm1 hu0
  have hac : a ≤ c := Real.rpow_le_rpow hm0.le (by push_cast; linarith) hu0
  have hc1 : 1 ≤ c := ha1.trans hac
  have hcc : c ≤ a + a / m := by
    have : c = a * (1 + 1 / (m : ℝ)) ^ u := by
      rw [hc, ha, ← Real.mul_rpow hm0.le (by positivity)]
      congr 1; push_cast; field_simp
    have hb := rpow_one_add_le_one_add_mul_self (s := 1 / (m : ℝ)) (by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith) hu0 hu1
    have hb2 : 1 + u * (1 / (m : ℝ)) ≤ 1 + 1 / (m : ℝ) := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      nlinarith
    rw [this]
    have : a * (1 + 1 / (m : ℝ)) ^ u ≤ a * (1 + 1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (hb.trans hb2) (by linarith)
    calc _ ≤ _ := this
      _ = a + a / m := by ring
  rw [Real.rpow_neg hm0.le, Real.rpow_neg (by positivity)]
  rw [← ha, ← hc]
  have hapos : 0 < a := by linarith
  have hcpos : 0 < c := by linarith
  rw [inv_sub_inv hapos.ne' hcpos.ne', div_le_div_iff₀ (by positivity) hm0]
  have h1 : (c - a) * m ≤ a := by
    have : (c - a) ≤ a / m := by linarith
    calc (c - a) * m ≤ a / m * m := mul_le_mul_of_nonneg_right this hm0.le
      _ = a := by field_simp
  nlinarith

lemma g_anti (u : ℝ) (hu0 : 0 ≤ u) (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-u) ≤ (m : ℝ) ^ (-u) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  apply Real.rpow_le_rpow_of_nonpos hm0 (by push_cast; linarith) (by linarith)

lemma abel_id (N : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) (M : ℕ) (hM : N ≤ M) :
    ∑ n ∈ Ioc N M, a n * (g n : ℂ) =
      (g M : ℂ) * ∑ n ∈ Ioc N M, a n +
        ∑ m ∈ Ico N M, ((g m - g (m + 1) : ℝ) : ℂ) * ∑ n ∈ Ioc N m, a n := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ioc_succ_top hM, sum_Ioc_succ_top hM, sum_Ico_succ_top hM, ih]
    push_cast
    ring

lemma tele (N : ℕ) (g : ℕ → ℝ) (M : ℕ) (hM : N ≤ M) :
    ∑ m ∈ Ico N M, (g m - g (m + 1)) = g N - g M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring

theorem abel_shift (N M : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖∑ n ∈ Ioc N M, a n * (((n : ℝ) ^ (-u) : ℝ) : ℂ)‖ ^ 2 ≤
      ‖∑ n ∈ Ioc N M, a n‖ ^ 2 + (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖∑ n ∈ Ioc N m, a n‖ ^ 2 := by
  rcases le_or_gt M N with hMN | hMN
  · have : Ioc N M = ∅ := Ioc_eq_empty (by omega)
    simp [this]
  have hMN : N ≤ M := hMN.le
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-u) with hg
  set A : ℕ → ℂ := fun m => ∑ n ∈ Ioc N m, a n with hA
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hAN : A N = 0 := by simp [hA]
  have e1 := abel_id N a g M hMN
  have gpos : ∀ m, 0 ≤ g m := fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have g1 : ∀ m, 1 ≤ m → g m ≤ 1 := fun m hm =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)
  have wnn : ∀ m ∈ Ico N M, 0 ≤ g m - g (m + 1) := by
    intro m hm
    have := g_anti u hu0 m (by have := (mem_Ico.mp hm).1; omega)
    simp only [hg]; linarith
  have wle : ∀ m ∈ Ico N M, g m - g (m + 1) ≤ 1 / (N : ℝ) := by
    intro m hm
    have hm1 : N ≤ m := (mem_Ico.mp hm).1
    have := gdiff_le u hu0 hu1 m (by omega)
    refine this.trans ?_
    apply one_div_le_one_div_of_le hN0
    exact_mod_cast hm1

  set ω : ℕ → ℝ := fun m => if m = M then g M else g m - g (m + 1) with hω
  have E : ∀ f : ℕ → ℝ, ∑ m ∈ Ico N (M + 1), ω m * f m =
      ∑ m ∈ Ico N M, (g m - g (m + 1)) * f m + g M * f M := by
    intro f
    rw [sum_Ico_succ_top hMN]
    congr 1
    · apply sum_congr rfl; intro m hm
      have : m ≠ M := (mem_Ico.mp hm).2.ne
      simp [hω, this]
    · simp [hω]
  have ωnn : ∀ m ∈ Ico N (M + 1), 0 ≤ ω m := by
    intro m hm
    by_cases h : m = M
    · simp [hω, h, gpos]
    · have : m ∈ Ico N M := by
        have := mem_Ico.mp hm; exact mem_Ico.mpr ⟨this.1, by omega⟩
      simp only [hω, h, if_false]; exact wnn m this
  have ωsum : ∑ m ∈ Ico N (M + 1), ω m ≤ 1 := by
    have := E (fun _ => 1)
    simp only [mul_one] at this
    rw [this, tele N g M hMN]
    have := g1 N hN
    linarith
  have hX : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ≤ ∑ m ∈ Ico N (M + 1), ω m * ‖A m‖ := by
    rw [e1, E (fun m => ‖A m‖)]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    apply add_le_add
    · refine (norm_sum_le _ _).trans ?_
      apply le_of_eq; apply sum_congr rfl; intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wnn m hm)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gpos M)]
  have hP := wsq_le ω (fun m => ‖A m‖) ωnn ωsum
  rw [E (fun m => ‖A m‖ ^ 2)] at hP
  have hsq : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ^ 2 ≤ (∑ m ∈ Ico N (M + 1), ω m * ‖A m‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hs2 : ∑ m ∈ Ico N M, (g m - g (m + 1)) * ‖A m‖ ^ 2 ≤ (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖A m‖ ^ 2 := by
    calc _ ≤ ∑ m ∈ Ico N M, (1 / (N : ℝ)) * ‖A m‖ ^ 2 :=
          sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (wle m hm) (sq_nonneg _))
      _ = (1 / (N : ℝ)) * ∑ m ∈ Ico N M, ‖A m‖ ^ 2 := by rw [mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases eq_or_lt_of_le hMN with h | h
          · subst h; simp
          rw [sum_eq_sum_Ico_succ_bot h, hAN]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm; have := mem_Ico.mp hm; exact mem_Ioc.mpr ⟨by omega, by omega⟩
          · intros; exact sq_nonneg _
  have hM1 : g M * ‖A M‖ ^ 2 ≤ ‖A M‖ ^ 2 := by
    have := g1 M (by omega)
    nlinarith [sq_nonneg ‖A M‖]
  have : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ^ 2 ≤ ‖A M‖ ^ 2 + (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖A m‖ ^ 2 := by
    linarith
  simpa [hg, hA] using this

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

lemma pdiv_sum_le (y g : ℕ) (hg : 1 ≤ g) :
    ∑ a ∈ Icc 1 y, (if g ∣ a then ((a : ℝ))⁻¹ else 0) ≤ (g : ℝ)⁻¹ * ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ := by
  rw [← sum_filter]
  set F := (Icc 1 y).filter (fun a => g ∣ a) with hF
  have h1 : ∀ a ∈ F, ((a : ℕ) : ℝ)⁻¹ = (g : ℝ)⁻¹ * (((a / g : ℕ)) : ℝ)⁻¹ := by
    intro a ha
    have ha' := mem_filter.mp ha
    have hdv := ha'.2
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) = g * ((a / g : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdv]
    rw [← mul_inv]
    rw [← this]
  rw [sum_congr rfl h1, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have himg : ∑ a ∈ F, (((a / g : ℕ)) : ℝ)⁻¹ = ∑ k ∈ F.image (fun a => a / g), (k : ℝ)⁻¹ := by
    rw [sum_image]
    intro a ha b hb hab
    have := (Nat.div_left_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2).mp hab
    exact this
  rw [himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    have ha' := mem_filter.mp ha
    have hamem := mem_Icc.mp ha'.1
    have hd := ha'.2
    rw [mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
    · exact le_trans (Nat.div_le_self _ _) hamem.2
  · intros; positivity

lemma lcm_inv_sum (y : ℕ) :
    ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹ ≤ (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) ^ 3 := by
  set p : ℕ → ℕ → ℝ := fun g a => if g ∣ a then ((a : ℝ))⁻¹ else 0 with hp
  set H : ℝ := ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ with hH
  have hH0 : 0 ≤ H := sum_nonneg (fun _ _ => by positivity)
  have key : ∀ a ∈ Icc 1 y, ∀ b ∈ Icc 1 y,
      ((Nat.lcm a b : ℕ) : ℝ)⁻¹ = ∑ g ∈ Icc 1 y, (Nat.totient g : ℝ) * (p g a * p g b) := by
    intro a ha b hb
    obtain ⟨ha1, hay⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hby⟩ := mem_Icc.mp hb
    have hgl : ((Nat.gcd a b : ℕ) : ℝ) * ((Nat.lcm a b : ℕ) : ℝ) = (a : ℝ) * b := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    have hl0 : (0 : ℝ) < ((Nat.lcm a b : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    have h1 : ((Nat.lcm a b : ℕ) : ℝ)⁻¹ = ((Nat.gcd a b : ℕ) : ℝ) / ((a : ℝ) * b) := by
      field_simp
      linarith
    have h2 : ((Nat.gcd a b : ℕ) : ℝ) = ∑ g ∈ Icc 1 y, if g ∣ Nat.gcd a b then (Nat.totient g : ℝ) else 0 := by
      rw [← sum_filter]
      have : (Icc 1 y).filter (fun g => g ∣ Nat.gcd a b) = (Nat.gcd a b).divisors := by
        ext g
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩
          exact ⟨h, Nat.gcd_pos_of_pos_left _ (by omega) |>.ne'⟩
        · rintro ⟨h, _⟩
          have hga : g ∣ a := h.trans (Nat.gcd_dvd_left a b)
          have := Nat.le_of_dvd (by omega) hga
          exact ⟨⟨Nat.pos_of_dvd_of_pos hga (by omega), by omega⟩, h⟩
      rw [this]
      exact_mod_cast (Nat.sum_totient _).symm
    rw [h1, h2, sum_div]
    apply sum_congr rfl
    intro g _
    simp only [hp, Nat.dvd_gcd_iff]
    by_cases hga : g ∣ a <;> by_cases hgb : g ∣ b <;> simp [hga, hgb]
    field_simp
  have step1 : ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹
      = ∑ g ∈ Icc 1 y, (Nat.totient g : ℝ) * (∑ a ∈ Icc 1 y, p g a) ^ 2 := by
    rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => key a ha b hb))]
    rw [sum_congr rfl (fun a _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sq, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
  rw [step1]
  calc _ ≤ ∑ g ∈ Icc 1 y, H ^ 2 * (g : ℝ)⁻¹ := by
        apply sum_le_sum
        intro g hg
        have hg1 := (mem_Icc.mp hg).1
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
        have hphi : (Nat.totient g : ℝ) ≤ g := by exact_mod_cast Nat.totient_le g
        have hb := pdiv_sum_le y g hg1
        have hnn : 0 ≤ ∑ a ∈ Icc 1 y, p g a := sum_nonneg (fun a _ => by simp only [hp]; split_ifs <;> positivity)
        have hsq : (∑ a ∈ Icc 1 y, p g a) ^ 2 ≤ ((g : ℝ)⁻¹ * H) ^ 2 := pow_le_pow_left₀ hnn hb 2
        calc (Nat.totient g : ℝ) * (∑ a ∈ Icc 1 y, p g a) ^ 2 ≤ g * ((g : ℝ)⁻¹ * H) ^ 2 := by
              apply mul_le_mul hphi hsq (by positivity) hg0.le
          _ = H ^ 2 * (g : ℝ)⁻¹ := by field_simp
    _ = H ^ 3 := by rw [← mul_sum]; ring

theorem sum_divisors_card_sq_le (y : ℕ) :
    ∑ n ∈ Icc 1 y, ((n.divisors.card : ℝ)) ^ 2 ≤ y * (1 + Real.log y) ^ 3 := by
  have hd : ∀ n ∈ Icc 1 y, (n.divisors.card : ℝ) = ∑ a ∈ Icc 1 y, if a ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, hny⟩ := mem_Icc.mp hn
    rw [sum_boole]
    congr 1
    have : (Icc 1 y).filter (fun a => a ∣ n) = n.divisors := by
      ext g
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hny⟩, h⟩
    rw [this]
  have step : ∑ n ∈ Icc 1 y, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, (((Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℝ) := by
    rw [sum_congr rfl (fun n hn => by rw [sq, hd n hn, sum_mul_sum])]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_boole]
    apply sum_congr rfl
    intro n _
    by_cases h1 : a ∣ n <;> by_cases h2 : b ∣ n <;> simp [h1, h2]
  rw [step]
  have hcard : ∀ a ∈ Icc 1 y, ∀ b ∈ Icc 1 y,
      (((Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℝ) ≤ y * ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
    intro a ha b hb
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hl0 : (0 : ℝ) < ((Nat.lcm a b : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have : (Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n) = (Ioc 0 y).filter (fun n => Nat.lcm a b ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ioc, Nat.lcm_dvd_iff]
      omega
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  calc _ ≤ ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, (y : ℝ) * ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum; intro a ha
        apply sum_le_sum; intro b hb
        exact hcard a ha b hb
    _ = y * ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intros; rw [mul_sum]
    _ ≤ y * (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) ^ 3 := by
        apply mul_le_mul_of_nonneg_left (lcm_inv_sum y) (by positivity)
    _ ≤ y * (1 + Real.log y) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh := harmonic_le_one_add_log y
        have hc : (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) = ((harmonic y : ℚ) : ℝ) := by
          simp [harmonic_eq_sum_Icc]
        have hn : 0 ≤ ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
        rw [hc] at hn ⊢
        exact pow_le_pow_left₀ hn hh 3

noncomputable def cf (X x n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), (ArithmeticFunction.moebius m : ℂ)

theorem cf_norm_le (X x n : ℕ) : ‖cf X x n‖ ≤ n.divisors.card := by
  unfold cf
  calc _ ≤ ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), ‖(ArithmeticFunction.moebius m : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x), (1 : ℝ) := by
        apply sum_le_sum
        intro m _
        have := ArithmeticFunction.abs_moebius_le_one (n := m)
        have h2 : ‖(ArithmeticFunction.moebius m : ℂ)‖ = |((ArithmeticFunction.moebius m : ℤ) : ℝ)| := by
          simp
        rw [h2]
        exact_mod_cast this
    _ ≤ n.divisors.card := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _

lemma cf_small (X x n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) (hXx : X ≤ x) :
    cf X x n = if n = 1 then 1 else 0 := by
  unfold cf
  have : n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ x) = n.divisors := by
    apply filter_true_of_mem
    intro m hm
    have hm' := Nat.mem_divisors.mp hm
    have h1 : m ≤ n := Nat.le_of_dvd (by omega) hm'.1
    exact ⟨by omega, le_trans (Nat.div_le_self _ _) (by omega)⟩
  rw [this]
  have h := ArithmeticFunction.coe_mul_zeta_apply (R := ℤ) (f := ArithmeticFunction.moebius) (x := n)
  have h2 : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ArithmeticFunction.one_apply]
  rw [h2] at h
  have h3 : (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℂ)) = (((∑ m ∈ n.divisors, ArithmeticFunction.moebius m : ℤ)) : ℂ) := by
    push_cast; rfl
  rw [h3, ← h]
  split_ifs <;> simp

theorem mollify_identity (X x : ℕ) (hX : 1 ≤ X) (hXx : X ≤ x) (s : ℂ) :
    (∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)) *
        (∑ k ∈ Icc 1 x, (k : ℂ) ^ (-s)) =
      1 + ∑ n ∈ Ioc X (X * x), cf X x n * (n : ℂ) ^ (-s) := by
  have hmain : (∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)) *
        (∑ k ∈ Icc 1 x, (k : ℂ) ^ (-s)) = ∑ n ∈ Icc 1 (X * x), cf X x n * (n : ℂ) ^ (-s) := by
    rw [sum_mul_sum, ← sum_product']
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Icc 1 (X * x))]
    · apply sum_congr rfl
      intro n hn
      unfold cf
      rw [sum_mul]
      symm
      apply sum_nbij' (fun m => (m, n / m)) (fun p => p.1)
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hm ⊢
        obtain ⟨⟨hmn, hn0⟩, hmX, hnx⟩ := hm
        have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
        refine ⟨⟨⟨?_, hmX⟩, ?_, ?_⟩, ?_⟩
        · omega
        · have := Nat.div_pos (Nat.le_of_dvd (by omega) hmn) hm0
          omega
        · exact hnx
        · exact Nat.mul_div_cancel' hmn
      · intro p hp
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hp ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
        try simp only at h5
        have hn0 : n ≠ 0 := by
          have := mem_Icc.mp hn
          omega
        refine ⟨⟨⟨p.2, by rw [← h5]⟩, hn0⟩, h2, ?_⟩
        have : n / p.1 = p.2 := by
          rw [← h5]
          exact Nat.mul_div_cancel_left _ (by omega : 0 < p.1)
        rw [this]; exact h4
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors] at hm
        rfl
      · intro p hp
        simp only [mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
        try simp only at h5 ⊢
        ext
        · rfl
        · simp only
          rw [← h5]
          exact (Nat.mul_div_cancel_left _ (by omega : 0 < p.1))
      · intro m hm
        simp only [mem_filter, Nat.mem_divisors, mem_Icc, mem_product] at hm
        obtain ⟨⟨hmn, hn0⟩, hmX, hnx⟩ := hm
        simp only
        have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
        have hk : ((n : ℕ) : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hmn]
        rw [mul_assoc, ← Complex.natCast_mul_natCast_cpow]
        rw [← hk]
    · intro p hp
      simp only [mem_product, mem_Icc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), Nat.mul_le_mul h2 h4⟩
  rw [hmain]
  have hsplit : Icc 1 (X * x) = Icc 1 X ∪ Ioc X (X * x) := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]
    have : x ≥ 1 := by omega
    have : X ≤ X * x := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsplit, sum_union]
  · congr 1
    rw [sum_congr rfl (fun n hn => by rw [cf_small X x n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hXx])]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq' (Icc 1 X) 1]
    simp [hX]
  · rw [disjoint_left]
    intro n h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2
    omega

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

namespace VdC

open Real Finset

open Real Finset

noncomputable def eK (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

@[simp] lemma eK_norm (x : ℝ) : ‖eK x‖ = 1 := by
  simp only [eK]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eK_add (x y : ℝ) : eK (x + y) = eK x * eK y := by
  simp only [eK, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma eK_add_intCast (x : ℝ) (k : ℤ) : eK (x + (k : ℝ)) = eK x := by
  have h : (((2 * π * (x + (k : ℝ))) : ℝ) : ℂ) * Complex.I
      = (((2 * π * x : ℝ)) : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [eK, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eK_eq (s : ℝ) :
    eK s = (Real.cos (2 * π * s) : ℂ) + (Real.sin (2 * π * s) : ℂ) * Complex.I := by
  simp only [eK, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma eK_re (s : ℝ) : (eK s).re = Real.cos (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma eK_im (s : ℝ) : (eK s).im = Real.sin (2 * π * s) := by
  rw [eK_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

lemma one_sub_eK_re (s : ℝ) : (1 - eK s).re = 2 * Real.sin (π * s) ^ 2 := by
  have h1 : (1 - eK s).re = 1 - Real.cos (2 * π * s) := by simp [eK_re]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

lemma one_sub_eK_im (s : ℝ) : (1 - eK s).im = -(2 * Real.sin (π * s) * Real.cos (π * s)) := by
  have h1 : (1 - eK s).im = -Real.sin (2 * π * s) := by simp [eK_im]
  rw [h1, show (2 : ℝ) * π * s = 2 * (π * s) by ring, Real.sin_two_mul]

lemma normSq_one_sub_eK (s : ℝ) : Complex.normSq (1 - eK s) = 4 * Real.sin (π * s) ^ 2 := by
  rw [Complex.normSq_apply, one_sub_eK_re, one_sub_eK_im]
  nlinarith [Real.sin_sq_add_cos_sq (π * s)]

lemma norm_one_sub_eK (s : ℝ) : ‖1 - eK s‖ = 2 * |Real.sin (π * s)| := by
  rw [Complex.norm_def, normSq_one_sub_eK]
  rw [show (4 : ℝ) * Real.sin (π * s) ^ 2 = (2 * |Real.sin (π * s)|) ^ 2 by
        rw [mul_pow]; rw [sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

noncomputable def wK (s : ℝ) : ℂ := (1 - eK s)⁻¹

lemma wK_re (s : ℝ) (hs : Real.sin (π * s) ≠ 0) : (wK s).re = 1 / 2 := by
  rw [wK, Complex.inv_re, normSq_one_sub_eK, one_sub_eK_re]
  have : Real.sin (π * s) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  ring

lemma wK_im (s : ℝ) (hs : Real.sin (π * s) ≠ 0) :
    (wK s).im = Real.cos (π * s) / (2 * Real.sin (π * s)) := by
  rw [wK, Complex.inv_im, normSq_one_sub_eK, one_sub_eK_im]
  field_simp
  ring

lemma norm_wK (s : ℝ) : ‖wK s‖ = 1 / (2 * |Real.sin (π * s)|) := by
  rw [wK, norm_inv, norm_one_sub_eK, inv_eq_one_div]

lemma sin_pi_mul_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < Real.sin (π * s) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith only [h1, Real.pi_pos]

lemma sin_pi_mul_ge {δ s : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hs1 : δ ≤ s)
    (hs2 : s ≤ 1 - δ) : 2 * δ ≤ Real.sin (π * s) := by
  have hkey : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (π * t) := by
    intro t ht0 ht1
    have hj := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
    have hid : 2 / π * (π * t) = 2 * t := by field_simp
    linarith [hid ▸ hj]
  by_cases h : s ≤ 1 / 2
  · exact le_trans (by linarith) (hkey s (by linarith) h)
  · replace h := not_le.mp h
    have hsym : Real.sin (π * s) = Real.sin (π * (1 - s)) := by
      rw [show π * (1 - s) = π - π * s by ring, Real.sin_pi_sub]
    rw [hsym]
    exact le_trans (by linarith) (hkey (1 - s) (by linarith) (by linarith))

lemma wK_im_antitone {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1) :
    Real.cos (π * s₂) / (2 * Real.sin (π * s₂))
      ≤ Real.cos (π * s₁) / (2 * Real.sin (π * s₁)) := by
  have hs1 : 0 < Real.sin (π * s₁) := sin_pi_mul_pos h1 (lt_of_le_of_lt h12 h2)
  have hs2 : 0 < Real.sin (π * s₂) := sin_pi_mul_pos (lt_of_lt_of_le h1 h12) h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsin : 0 ≤ Real.sin (π * s₂ - π * s₁) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith only [h12, Real.pi_pos]
    · nlinarith only [h2, h12, h1, Real.pi_pos, mul_pos Real.pi_pos h1]
  rw [Real.sin_sub] at hsin
  linarith only [hsin]

lemma norm_eq_abs_im_of_re_eq_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  rw [Complex.norm_def, Complex.normSq_apply, h, zero_mul, zero_add, ← sq,
    Real.sqrt_sq_eq_abs]

lemma abel_range (C B : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), C k * (B k - B (k + 1))
      = C 0 * B 0 - C N * B (N + 1) + ∑ k ∈ range N, (C (k + 1) - C k) * B (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

theorem kusmin_landau {f : ℕ → ℝ} {a b : ℕ} {δ : ℝ} {m : ℤ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hg_lb : ∀ n, a < n → n ≤ b → (m : ℝ) + δ ≤ f (n + 1) - f n)
    (hg_ub : ∀ n, a < n → n ≤ b → f (n + 1) - f n ≤ (m : ℝ) + 1 - δ)
    (hmono : ∀ n, a < n → n < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ 1 / δ := by
  rcases Nat.lt_or_ge a b with hab | hab
  ·
    set N : ℕ := b - a - 1 with hNdef
    have hbN : b = a + 1 + N := by omega

    have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range, show b + 1 - (a + 1) = N + 1 by omega]

    set σ : ℕ → ℝ := fun k => f (a + 1 + k + 1) - f (a + 1 + k) - (m : ℝ) with hσdef
    set B : ℕ → ℂ := fun k => eK (f (a + 1 + k)) with hBdef
    set W : ℕ → ℂ := fun k => wK (σ k) with hWdef

    have hσ_range : ∀ k, k ≤ N → δ ≤ σ k ∧ σ k ≤ 1 - δ := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k ≤ b := by omega
      have hlb := hg_lb (a + 1 + k) h1 h2
      have hub := hg_ub (a + 1 + k) h1 h2
      simp only [hσdef]; constructor <;> [linarith; linarith]
    have hsin_pos : ∀ k, k ≤ N → 0 < Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_pos (by linarith) (by linarith)
    have hsin_ge : ∀ k, k ≤ N → 2 * δ ≤ Real.sin (π * σ k) := by
      intro k hk
      obtain ⟨hl, hu⟩ := hσ_range k hk
      exact sin_pi_mul_ge hδ0 hδ hl hu
    have hσ_mono : ∀ k, k < N → σ k ≤ σ (k + 1) := by
      intro k hk
      have h1 : a < a + 1 + k := by omega
      have h2 : a + 1 + k < b := by omega
      have := hmono (a + 1 + k) h1 h2
      simp only [hσdef]
      have he : a + 1 + (k + 1) = a + 1 + k + 1 := by ring
      have he2 : a + 1 + k + 1 + 1 = a + 1 + k + 2 := by ring
      rw [he, he2]; linarith

    have hWre : ∀ k, k ≤ N → (W k).re = 1 / 2 := by
      intro k hk; simp only [hWdef]; exact wK_re _ (ne_of_gt (hsin_pos k hk))
    have hWim : ∀ k, k ≤ N →
        (W k).im = Real.cos (π * σ k) / (2 * Real.sin (π * σ k)) := by
      intro k hk; simp only [hWdef]; exact wK_im _ (ne_of_gt (hsin_pos k hk))
    have hWmono : ∀ k, k < N → (W (k + 1)).im ≤ (W k).im := by
      intro k hk
      rw [hWim (k + 1) (by omega), hWim k (by omega)]
      obtain ⟨hl, _⟩ := hσ_range k (by omega)
      obtain ⟨_, hu⟩ := hσ_range (k + 1) (by omega)
      exact wK_im_antitone (by linarith) (hσ_mono k hk) (by linarith)
    have hWimabs : ∀ k, k ≤ N → |(W k).im| ≤ 1 / (4 * δ) := by
      intro k hk
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [hWim k hk, abs_div, abs_of_pos (mul_pos (by norm_num) hs)]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hs) (by positivity)]
      have hcos : |Real.cos (π * σ k)| ≤ 1 := Real.abs_cos_le_one _
      linarith only [hsg,
          mul_le_mul_of_nonneg_right hcos (by positivity : (0 : ℝ) ≤ 4 * δ)]
    have hWnorm : ∀ k, k ≤ N → ‖W k‖ ≤ 1 / (4 * δ) := by
      intro k hk
      simp only [hWdef, norm_wK]
      have hs := hsin_pos k hk
      have hsg := hsin_ge k hk
      rw [abs_of_pos hs]
      apply one_div_le_one_div_of_le (by positivity)
      linarith

    have hid : ∀ k, k ≤ N → W k * (B k - B (k + 1)) = B k := by
      intro k hk
      have hne : 1 - eK (σ k) ≠ 0 := by
        intro hzero
        rw [← norm_eq_zero, norm_one_sub_eK] at hzero
        have hs := hsin_pos k hk
        have : |Real.sin (π * σ k)| = 0 := by linarith [abs_nonneg (Real.sin (π * σ k))]
        rw [abs_eq_zero] at this; linarith
      have hBrec : B (k + 1) = B k * eK (σ k) := by
        simp only [hBdef]
        rw [show f (a + 1 + (k + 1)) = f (a + 1 + k) + (σ k + (m : ℝ)) by
              simp only [hσdef]; ring]
        rw [eK_add, eK_add_intCast]
      rw [hBrec]
      have hfac : B k - B k * eK (σ k) = B k * (1 - eK (σ k)) := by ring
      rw [hfac]
      simp only [hWdef, wK]
      rw [mul_comm (B k) (1 - eK (σ k)), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

    have hsumeq : ∑ k ∈ Finset.range (N + 1), B k
        = ∑ k ∈ Finset.range (N + 1), W k * (B k - B (k + 1)) :=
      Finset.sum_congr rfl fun k hk => (hid k (by simpa using Finset.mem_range.mp hk)).symm
    have hBnorm : ∀ k, ‖B k‖ = 1 := fun k => by simp only [hBdef]; exact eK_norm _
    rw [hsumeq, abel_range W B N]

    have hvar : ∀ k, k < N → ‖W (k + 1) - W k‖ = (W k).im - (W (k + 1)).im := by
      intro k hk
      have hre : (W (k + 1) - W k).re = 0 := by
        rw [Complex.sub_re, hWre (k + 1) (by omega), hWre k (by omega)]; ring
      rw [norm_eq_abs_im_of_re_eq_zero hre, Complex.sub_im,
        abs_of_nonpos (by linarith [hWmono k hk])]; ring
    have hvarsum : ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ = (W 0).im - (W N).im := by
      rw [Finset.sum_congr rfl fun k hk => hvar k (Finset.mem_range.mp hk)]
      exact Finset.sum_range_sub' (fun k => (W k).im) N
    calc ‖W 0 * B 0 - W N * B (N + 1)
              + ∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖
        ≤ ‖W 0 * B 0 - W N * B (N + 1)‖
            + ‖∑ k ∈ Finset.range N, (W (k + 1) - W k) * B (k + 1)‖ := norm_add_le _ _
      _ ≤ (‖W 0 * B 0‖ + ‖W N * B (N + 1)‖)
            + ∑ k ∈ Finset.range N, ‖(W (k + 1) - W k) * B (k + 1)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = (‖W 0‖ + ‖W N‖) + ∑ k ∈ Finset.range N, ‖W (k + 1) - W k‖ := by
          simp only [norm_mul, hBnorm, mul_one]
      _ = (‖W 0‖ + ‖W N‖) + ((W 0).im - (W N).im) := by rw [hvarsum]
      _ ≤ (1 / (4 * δ) + 1 / (4 * δ)) + (1 / (4 * δ) + 1 / (4 * δ)) := by
          gcongr
          · exact hWnorm 0 (by omega)
          · exact hWnorm N (by omega)
          · have h0 := le_trans (le_abs_self (W 0).im) (hWimabs 0 (by omega))
            have hN := le_trans (neg_le_abs (W N).im) (hWimabs N (by omega))
            linarith
      _ = 1 / δ := by field_simp; ring
  ·
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

open Real Finset

lemma step_accum {g : ℕ → ℝ} {a b : ℕ} {β : ℝ}
    (hstep : ∀ n, a < n → n < b → g (n + 1) - g n ≤ β)
    (p : ℕ) (hp : a < p) :
    ∀ q, p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * β := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base => intro _; simp
  | succ q hpq ih =>
      intro hqb
      have h1 := ih (by omega)
      have h2 := hstep q (by omega) (by omega)
      have hexp : ((q + 1 : ℕ) : ℝ) - p = ((q : ℝ) - p) + 1 := by push_cast; ring
      rw [hexp, add_mul, one_mul]
      linarith

lemma fibre_is_interval {g : ℕ → ℝ} {a b : ℕ}
    (hmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q) (u v : ℝ) :
    ∃ a' b' : ℕ, a ≤ a' ∧ b' ≤ b ∧
      (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) = Finset.Ioc a' b' := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n ≤ v) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · exact ⟨a, 0, le_refl a, Nat.zero_le b, by rw [he, Finset.Ioc_eq_empty (by omega)]⟩
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    refine ⟨n0 - 1, n1, by omega, hb1, ?_⟩
    ext x
    simp only [Finset.mem_Ioc]
    constructor
    · intro hx
      have hx0 : n0 ≤ x := Finset.min'_le T x hx
      have hx1 : x ≤ n1 := Finset.le_max' T x hx
      omega
    · rintro ⟨hlt, hle⟩
      have hx0 : n0 ≤ x := by omega
      have hxa : a < x := by omega
      have hxb : x ≤ b := le_trans hle hb1
      have hgx_lb : u ≤ g x := by
        rcases eq_or_lt_of_le hx0 with h | h
        · rw [← h]; exact hn0lb
        · exact le_trans hn0lb (le_of_lt (hmono n0 x ha0 h hxb))
      have hgx_ub : g x ≤ v := by
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]; exact hn1ub
        · exact le_trans (le_of_lt (hmono x n1 hxa h hb1)) hn1ub
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxa, hxb⟩, hgx_lb, hgx_ub⟩

lemma count_window {g : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hacc : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p)
    (u w : ℝ) (hw : 0 ≤ w) :
    (((Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w)).card : ℝ)
      ≤ w / lam + 1 := by
  set T := (Finset.Ioc a b).filter (fun n => u ≤ g n ∧ g n < u + w) with hTdef
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ w / lam := div_nonneg hw (le_of_lt hlam)
    linarith
  · have hn0mem : T.min' hne ∈ T := T.min'_mem hne
    have hn1mem : T.max' hne ∈ T := T.max'_mem hne
    set n0 := T.min' hne with hn0def
    set n1 := T.max' hne with hn1def
    obtain ⟨hn0Ioc, hn0lb, hn0ub⟩ := Finset.mem_filter.mp hn0mem
    obtain ⟨hn1Ioc, hn1lb, hn1ub⟩ := Finset.mem_filter.mp hn1mem
    obtain ⟨ha0, hb0⟩ := Finset.mem_Ioc.mp hn0Ioc
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hn1Ioc
    have hn01 : n0 ≤ n1 := T.min'_le_max' hne
    have hsub : T ⊆ Finset.Icc n0 n1 := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hcard : T.card ≤ (Finset.Icc n0 n1).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcardR : (T.card : ℝ) ≤ (n1 : ℝ) - n0 + 1 := by
      calc (T.card : ℝ) ≤ ((n1 + 1 - n0 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (n1 : ℝ) - n0 + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hspread : ((n1 : ℝ) - n0) * lam ≤ g n1 - g n0 := hacc n0 n1 ha0 hn01 hb1
    have hgdiff : g n1 - g n0 < w := by linarith
    have hn1n0 : (n1 : ℝ) - n0 ≤ w / lam := by
      rw [le_div_iff₀ hlam]; linarith
    linarith

theorem vdC_second_derivative {f : ℕ → ℝ} {a b : ℕ} {lam c : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hc : 1 ≤ c)
    (h2nd_lb : ∀ n, a < n → n < b →
        lam ≤ (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n))
    (h2nd_ub : ∀ n, a < n → n < b →
        (f (n + 1 + 1) - f (n + 1)) - (f (n + 1) - f n) ≤ c * lam) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
      ≤ 8 * (c * ((b : ℝ) - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  set g : ℕ → ℝ := fun n => f (n + 1) - f n with hgdef
  set δ := Real.sqrt lam with hδdef
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hlam
  have hne : δ ≠ 0 := ne_of_gt hδpos

  have hstep_lb : ∀ n, a < n → n < b → lam ≤ g (n + 1) - g n := by
    intro n h1 h2; have := h2nd_lb n h1 h2; simpa only [hgdef] using this
  have hstep_ub : ∀ n, a < n → n < b → g (n + 1) - g n ≤ c * lam := by
    intro n h1 h2; have := h2nd_ub n h1 h2; simpa only [hgdef] using this

  have hacc_hi : ∀ p q, a < p → p ≤ q → q ≤ b → g q - g p ≤ ((q : ℝ) - p) * (c * lam) := by
    intro p q hp hpq hqb; exact step_accum hstep_ub p hp q hpq hqb
  have hacc_lo : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p := by
    intro p q hp hpq hqb
    have hstep' : ∀ n, a < n → n < b → (fun m => -g m) (n + 1) - (fun m => -g m) n ≤ -lam := by
      intro n hn1 hn2; dsimp only; linarith [hstep_lb n hn1 hn2]
    have key : -g q - -g p ≤ ((q : ℝ) - p) * (-lam) :=
      step_accum (g := fun m => -g m) hstep' p hp q hpq hqb
    rw [mul_neg] at key; linarith
  have hstrictmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q := by
    intro p q hp hpq hqb
    have h := hacc_lo p q hp (le_of_lt hpq) hqb
    have hpos : (0 : ℝ) < ((q : ℝ) - p) * lam := by
      apply mul_pos _ hlam
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    linarith
  by_cases hsmall : lam ≤ 1 / 4
  ·
    have hδhalf : δ ≤ 1 / 2 := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hsmall
    have hδsq : lam = δ ^ 2 := by rw [hδdef]; exact (Real.sq_sqrt (le_of_lt hlam)).symm
    have hδlam : δ / lam = 1 / δ := by rw [hδsq, sq]; field_simp
    rcases eq_or_lt_of_le hab with hEq | haltb
    ·
      have hEq2 : b = a := hEq.symm
      subst hEq2
      rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]
      simp only [sub_self, mul_zero, zero_mul, zero_add]
      positivity
    ·
      have hLpos : (0 : ℝ) < (b : ℝ) - a := by
        have : (a : ℝ) < b := by exact_mod_cast haltb
        linarith
      have hLnn : (0 : ℝ) ≤ (b : ℝ) - a := le_of_lt hLpos
      set φ : ℕ → ℤ := fun n => ⌊g n⌋ with hφdef
      set K := (Finset.Ioc a b).image φ with hKdef
      have hmaps : ∀ n ∈ Finset.Ioc a b, φ n ∈ K := fun n hn => Finset.mem_image_of_mem φ hn

      have hStep1 : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => eK (f n))]
        exact norm_sum_le _ _

      have hfibre : ∀ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ ≤ 3 / δ + 2 := by
        intro k _
        set Fk := (Finset.Ioc a b).filter (fun n => φ n = k) with hFkdef
        set Gk := (Finset.Ioc a b).filter
          (fun n => (k : ℝ) + δ ≤ g n ∧ g n ≤ (k : ℝ) + 1 - δ) with hGkdef
        have hGsub : Gk ⊆ Fk := by
          intro n hn
          rw [hGkdef, Finset.mem_filter] at hn
          obtain ⟨hnIoc, hlb, hub⟩ := hn
          rw [hFkdef, Finset.mem_filter]
          refine ⟨hnIoc, ?_⟩
          rw [hφdef]
          exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        have hsplit : ∑ n ∈ Fk, eK (f n)
            = (∑ n ∈ Fk \ Gk, eK (f n)) + (∑ n ∈ Gk, eK (f n)) :=
          (Finset.sum_sdiff hGsub).symm
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_

        have hgood : ‖∑ n ∈ Gk, eK (f n)‖ ≤ 1 / δ := by
          obtain ⟨a', b', ha', hb', hGeq⟩ :=
            fibre_is_interval hstrictmono ((k : ℝ) + δ) ((k : ℝ) + 1 - δ)
          have hGkeq : Gk = Finset.Ioc a' b' := by rw [hGkdef]; exact hGeq
          rw [hGkeq]
          apply kusmin_landau hδpos hδhalf
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.1
          · intro n hn1 hn2
            have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
            rw [hGkdef, Finset.mem_filter] at hnmem
            exact hnmem.2.2
          · intro n hn1 hn2
            exact le_of_lt (hstrictmono n (n + 1) (by omega) (by omega) (by omega))

        have hbad : ‖∑ n ∈ Fk \ Gk, eK (f n)‖ ≤ 2 / δ + 2 := by
          have hcardbound : ((Fk \ Gk).card : ℝ) ≤ 2 / δ + 2 := by
            set Left := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) ≤ g n ∧ g n < (k : ℝ) + δ) with hLeftdef
            set Right := (Finset.Ioc a b).filter
              (fun n => (k : ℝ) + 1 - δ ≤ g n ∧ g n < (k : ℝ) + 1 - δ + δ) with hRightdef
            have hsubLR : Fk \ Gk ⊆ Left ∪ Right := by
              intro n hn
              rw [Finset.mem_sdiff] at hn
              obtain ⟨hnFk, hnGk⟩ := hn
              rw [hFkdef, Finset.mem_filter] at hnFk
              obtain ⟨hnIoc, hφk⟩ := hnFk
              rw [hφdef] at hφk
              obtain ⟨hgk1, hgk2⟩ := Int.floor_eq_iff.mp hφk
              rw [hGkdef, Finset.mem_filter, not_and] at hnGk
              have hnotpred := hnGk hnIoc
              rw [not_and_or] at hnotpred
              rw [Finset.mem_union]
              rcases hnotpred with h | h
              · left
                rw [hLeftdef, Finset.mem_filter]
                rw [not_le] at h
                exact ⟨hnIoc, hgk1, h⟩
              · right
                rw [hRightdef, Finset.mem_filter]
                rw [not_le] at h
                refine ⟨hnIoc, le_of_lt h, ?_⟩
                have he : (k : ℝ) + 1 - δ + δ = (k : ℝ) + 1 := by ring
                rw [he]; exact hgk2
            have hcLR : (Fk \ Gk).card ≤ Left.card + Right.card :=
              le_trans (Finset.card_le_card hsubLR) (Finset.card_union_le Left Right)
            have hLeftC : (Left.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo (k : ℝ) δ (le_of_lt hδpos)
            have hRightC : (Right.card : ℝ) ≤ δ / lam + 1 :=
              count_window hlam hacc_lo ((k : ℝ) + 1 - δ) δ (le_of_lt hδpos)
            rw [hδlam] at hLeftC hRightC
            have hcast : ((Fk \ Gk).card : ℝ) ≤ (Left.card : ℝ) + (Right.card : ℝ) := by
              exact_mod_cast hcLR
            have hbridge : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
            linarith [hcast, hLeftC, hRightC, hbridge]
          calc ‖∑ n ∈ Fk \ Gk, eK (f n)‖
              ≤ ∑ n ∈ Fk \ Gk, ‖eK (f n)‖ := norm_sum_le _ _
            _ = ∑ n ∈ Fk \ Gk, (1 : ℝ) := by simp [eK_norm]
            _ = ((Fk \ Gk).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 / δ + 2 := hcardbound
        have hbridge : (3 : ℝ) / δ = 2 / δ + 1 / δ := by ring
        linarith [hgood, hbad, hbridge]

      have hStep2 : ∑ k ∈ K,
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
          ≤ (K.card : ℝ) * (3 / δ + 2) := by
        calc ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
            ≤ ∑ _k ∈ K, (3 / δ + 2) := Finset.sum_le_sum hfibre
          _ = (K.card : ℝ) * (3 / δ + 2) := by rw [Finset.sum_const, nsmul_eq_mul]

      have hKcard : (K.card : ℝ) ≤ c * lam * ((b : ℝ) - a) + 2 := by
        have hφmono : ∀ n ∈ Finset.Ioc a b, φ (a + 1) ≤ φ n ∧ φ n ≤ φ b := by
          intro n hn
          obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
          simp only [hφdef]
          refine ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hna) with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono (a + 1) n (by omega) h hnb)
          · rcases eq_or_lt_of_le hnb with h | h
            · exact le_of_eq (congrArg g h)
            · exact le_of_lt (hstrictmono n b hna h (le_refl b))
        have hKsub : K ⊆ Finset.Icc (φ (a + 1)) (φ b) := by
          intro z hz
          rw [hKdef, Finset.mem_image] at hz
          obtain ⟨n, hn, rfl⟩ := hz
          rw [Finset.mem_Icc]
          exact hφmono n hn
        have hmemA : a + 1 ∈ Finset.Ioc a b :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hφab : φ (a + 1) ≤ φ b := (hφmono (a + 1) hmemA).2
        have hcardZ : (K.card : ℤ) ≤ φ b + 1 - φ (a + 1) := by
          have h1 : K.card ≤ (Finset.Icc (φ (a + 1)) (φ b)).card := Finset.card_le_card hKsub
          have h2 : ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) = φ b + 1 - φ (a + 1) := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (show (0 : ℤ) ≤ φ b + 1 - φ (a + 1) by omega)]
          calc (K.card : ℤ) ≤ ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) := by exact_mod_cast h1
            _ = φ b + 1 - φ (a + 1) := h2
        have hKR : (K.card : ℝ) ≤ (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by
          calc (K.card : ℝ) = ((K.card : ℤ) : ℝ) := by push_cast; ring
            _ ≤ ((φ b + 1 - φ (a + 1) : ℤ) : ℝ) := by exact_mod_cast hcardZ
            _ = (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by push_cast; ring
        have hfb : (φ b : ℝ) ≤ g b := by rw [hφdef]; exact Int.floor_le (g b)
        have hfa : g (a + 1) - 1 < (φ (a + 1) : ℝ) := by
          rw [hφdef]; exact Int.sub_one_lt_floor (g (a + 1))
        have hgub := hacc_hi (a + 1) b (by omega) (by omega) (le_refl b)
        have hclam : (0 : ℝ) ≤ c * lam := mul_nonneg (by linarith) (le_of_lt hlam)
        have hgub2 : g b - g (a + 1) ≤ c * lam * ((b : ℝ) - a) := by
          have hstep : ((b : ℝ) - (a + 1)) * (c * lam) ≤ c * lam * ((b : ℝ) - a) := by
            linarith only [hclam]
          push_cast at hgub
          linarith [hgub, hstep]
        linarith [hKR, hfb, hfa, hgub2]

      have hfinal : (K.card : ℝ) * (3 / δ + 2) ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by
        have hcleared : (c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)
            ≤ 8 * (c * ((b : ℝ) - a) * δ) * δ + 8 := by
          rw [hδsq]
          linarith only
              [hδhalf, mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c) hLnn) (sq_nonneg δ))
              (by linarith : (0 : ℝ) ≤ 5 - 2 * δ)]
        have e1 : (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2)
            = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := by field_simp
        have e2 : 8 * (c * ((b : ℝ) - a) * δ + 1 / δ)
            = (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ := by field_simp
        calc (K.card : ℝ) * (3 / δ + 2)
            ≤ (c * lam * ((b : ℝ) - a) + 2) * (3 / δ + 2) :=
              mul_le_mul_of_nonneg_right hKcard (by positivity)
          _ = ((c * lam * ((b : ℝ) - a) + 2) * (3 + 2 * δ)) / δ := e1
          _ ≤ (8 * (c * ((b : ℝ) - a) * δ) * δ + 8) / δ :=
              (div_le_div_iff_of_pos_right hδpos).mpr hcleared
          _ = 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := e2.symm
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := hStep1
        _ ≤ (K.card : ℝ) * (3 / δ + 2) := hStep2
        _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := hfinal
  ·
    have hbig : (1 : ℝ) / 4 < lam := not_le.mp hsmall
    have hδhalf : (1 : ℝ) / 2 < δ := by
      rw [hδdef, show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hbig
    have hL : (0 : ℝ) ≤ (b : ℝ) - a := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    have hnorm : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := by
      calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
          ≤ ∑ n ∈ Finset.Ioc a b, ‖eK (f n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc a b, (1 : ℝ) := by simp [eK_norm]
        _ = ((Finset.Ioc a b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (b : ℝ) - a := by rw [Nat.card_Ioc, Nat.cast_sub hab]
    have hcδ : (1 : ℝ) / 2 ≤ c * δ := by
      linarith only [hδhalf, mul_nonneg (sub_nonneg.mpr hc) (le_of_lt hδpos)]
    have hbound : (b : ℝ) - a ≤ 8 * (c * ((b : ℝ) - a) * δ) := by
      linarith only [hL, mul_nonneg hL (by linarith [hcδ] : (0 : ℝ) ≤ c * δ - 1 / 2)]
    have h1δ : (0 : ℝ) ≤ 1 / δ := by positivity
    calc ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖ ≤ (b : ℝ) - a := hnorm
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ) := hbound
      _ ≤ 8 * (c * ((b : ℝ) - a) * δ + 1 / δ) := by linarith

end VdC

lemma ph_eq (n : ℕ) (D : ℝ) : ph n D = VdC.eK (-D * Real.log n / (2 * Real.pi)) := by
  unfold ph VdC.eK
  congr 1
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

lemma ph_conj (n : ℕ) (D : ℝ) : (starRingEnd ℂ) (ph n D) = ph n (-D) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_sum_ph_neg (N : ℕ) (D : ℝ) :
    ‖∑ n ∈ Ioc N (2 * N), ph n (-D)‖ = ‖∑ n ∈ Ioc N (2 * N), ph n D‖ := by
  rw [← RCLike.norm_conj (K := ℂ) (∑ n ∈ Ioc N (2 * N), ph n D), map_sum]
  simp only [ph_conj]

lemma norm_sum_ph_le (N : ℕ) (D : ℝ) : ‖∑ n ∈ Ioc N (2 * N), ph n D‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ph, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have : 2 * N - N = N := by omega
  rw [this]

lemma logp_real (x : ℝ) (hx : 0 < x) :
    -1 / (x * (x + 2)) ≤ Real.log x + Real.log (x + 2) - 2 * Real.log (x + 1) ∧
    Real.log x + Real.log (x + 2) - 2 * Real.log (x + 1) ≤ -1 / (x + 1) ^ 2 := by
  have h1 : x ≠ 0 := ne_of_gt hx
  have h2 : x + 2 ≠ 0 := by positivity
  have h3 : x + 1 ≠ 0 := by positivity
  have hp : Real.log (x * (x + 2) / (x + 1) ^ 2)
      = Real.log x + Real.log (x + 2) - 2 * Real.log (x + 1) := by
    rw [Real.log_div (mul_ne_zero h1 h2) (pow_ne_zero 2 h3), Real.log_mul h1 h2, Real.log_pow]
    push_cast; ring
  have hppos : 0 < x * (x + 2) / (x + 1) ^ 2 := by positivity
  rw [← hp]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hppos
    have e : 1 - (x * (x + 2) / (x + 1) ^ 2)⁻¹ = -1 / (x * (x + 2)) := by
      field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hppos
    have e : x * (x + 2) / (x + 1) ^ 2 - 1 = -1 / (x + 1) ^ 2 := by
      field_simp; ring
    linarith

lemma logp_bounds (n : ℕ) (hn : 0 < n) :
    -1 / ((n : ℝ) * (n + 2)) ≤ Real.log n + Real.log (n + 2) - 2 * Real.log (n + 1) ∧
    Real.log n + Real.log (n + 2) - 2 * Real.log (n + 1) ≤ -1 / ((n : ℝ) + 1) ^ 2 :=
  logp_real (n : ℝ) (by exact_mod_cast hn)

lemma log_succ_bounds (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ Real.log (n + 1) - Real.log n ∧
    Real.log (n + 1) - Real.log n ≤ 1 / n := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : Real.log (n + 1) - Real.log n = Real.log ((n + 1) / n) := by
    rw [Real.log_div (by positivity) (ne_of_gt hx)]
  rw [hd]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by
      field_simp; ring
    linarith

theorem kernel_small : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ D : ℝ, 1 ≤ |D| → |D| ≤ N →
    ‖∑ n ∈ Ioc N (2 * N), ph n D‖ ≤ C * N / |D| := by
  have key : ∀ N : ℕ, 1 ≤ N → ∀ D : ℝ, 1 ≤ D → D ≤ N →
      ‖∑ n ∈ Ioc N (2 * N), ph n D‖ ≤ 19 * N / D := by
    intro N hN D hD1 hDN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpi := Real.pi_gt_three
    have hDpos : 0 < D := by linarith
    set δ : ℝ := D / (6 * Real.pi * N) with hδ
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ 1 / 6 / Real.pi := by
      rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hδhalf : δ ≤ 1 / 2 := by
      have : 1 / 6 / Real.pi ≤ 1 / 6 / 3 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      linarith
    have hmain := VdC.kusmin_landau (f := fun n : ℕ => -D * Real.log n / (2 * Real.pi))
      (a := N) (b := 2 * N) (δ := δ) (m := -1) hδpos hδhalf ?_ ?_ ?_
    · simp only [ph_eq]
      refine hmain.trans ?_
      rw [hδ]
      have : 1 / (D / (6 * Real.pi * N)) = 6 * Real.pi * N / D := by
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hDpos.le
      nlinarith [Real.pi_lt_d2]
    · intro n h1 h2
      have hn : 0 < n := by omega
      obtain ⟨hl, hu⟩ := log_succ_bounds n hn
      have hnr : (N : ℝ) + 1 ≤ n := by exact_mod_cast h1
      have hnr' : (n : ℝ) ≤ 2 * N := by exact_mod_cast h2
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) n
          = -(D / (2 * Real.pi)) * (Real.log (n + 1) - Real.log n) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [e]
      have : D * (Real.log (n + 1) - Real.log n) ≤ 1 := by
        calc D * (Real.log (n + 1) - Real.log n) ≤ D * (1 / n) :=
              mul_le_mul_of_nonneg_left hu hDpos.le
          _ = D / n := by ring
          _ ≤ 1 := by rw [div_le_one hnpos]; linarith
      have h6 : D / (2 * Real.pi) * (Real.log (n + 1) - Real.log n) ≤ 1 / 6 := by
        have : D / (2 * Real.pi) * (Real.log (n + 1) - Real.log n)
            = D * (Real.log (n + 1) - Real.log n) / (2 * Real.pi) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith
      push_cast
      nlinarith
    · intro n h1 h2
      have hn : 0 < n := by omega
      obtain ⟨hl, hu⟩ := log_succ_bounds n hn
      have hnr' : (n : ℝ) ≤ 2 * N := by exact_mod_cast h2
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) n
          = -(D / (2 * Real.pi)) * (Real.log (n + 1) - Real.log n) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [e]
      have h1' : 1 / (3 * (N : ℝ)) ≤ Real.log (n + 1) - Real.log n := by
        refine le_trans ?_ hl
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      have : δ ≤ D / (2 * Real.pi) * (Real.log (n + 1) - Real.log n) := by
        calc δ = D / (2 * Real.pi) * (1 / (3 * (N : ℝ))) := by
              rw [hδ]; field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
      push_cast
      nlinarith
    · intro n h1 h2
      have hn : 0 < n := by omega
      obtain ⟨hp1, hp2⟩ := logp_bounds n hn
      have e : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) n
          = -(D / (2 * Real.pi)) * (Real.log (n + 1) - Real.log n) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      have e2 : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 2)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          = -(D / (2 * Real.pi)) * (Real.log (n + 2) - Real.log (n + 1)) := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring_nf
      rw [e, e2]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hq : 0 ≤ D / (2 * Real.pi) := by positivity
      have hneg : Real.log n + Real.log (n + 2) - 2 * Real.log (n + 1) ≤ 0 := by
        refine hp2.trans ?_
        have : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        have : 0 < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        have : -1 / ((n : ℝ) + 1) ^ 2 = -(1 / ((n : ℝ) + 1) ^ 2) := by ring
        linarith
      nlinarith
  refine ⟨19, by norm_num, fun N hN D hD1 hDN => ?_⟩
  rcases le_or_gt 0 D with hD | hD
  · rw [abs_of_nonneg hD] at hD1 hDN ⊢
    exact key N hN D hD1 hDN
  · rw [abs_of_neg hD] at hD1 hDN ⊢
    rw [← norm_sum_ph_neg]
    exact key N hN (-D) hD1 hDN

theorem kernel_large : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ D : ℝ, (N : ℝ) ≤ |D| →
    ‖∑ n ∈ Ioc N (2 * N), ph n D‖ ≤ C * Real.sqrt |D| := by
  have key : ∀ N : ℕ, 1 ≤ N → ∀ D : ℝ, (N : ℝ) ≤ D →
      ‖∑ n ∈ Ioc N (2 * N), ph n D‖ ≤ 80 * Real.sqrt D := by
    intro N hN D hDN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpi := Real.pi_gt_three
    have hDpos : 0 < D := by linarith
    set lam : ℝ := D / (8 * Real.pi * (N : ℝ) ^ 2) with hlam
    have hlampos : 0 < lam := by positivity
    have hmain := VdC.vdC_second_derivative (f := fun n : ℕ => -D * Real.log n / (2 * Real.pi))
      (a := N) (b := 2 * N) (lam := lam) (c := 4) (by omega) hlampos (by norm_num) ?_ ?_
    · simp only [ph_eq]
      refine hmain.trans ?_
      set s := Real.sqrt lam with hs
      have hspos : 0 < s := Real.sqrt_pos.mpr hlampos
      have hs2 : s ^ 2 = lam := Real.sq_sqrt hlampos.le
      have hsD : Real.sqrt D ≥ 0 := Real.sqrt_nonneg _
      have hD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
      have hb : (2 * N : ℕ) = 2 * (N : ℕ) := rfl
      have hba : ((2 * N : ℕ) : ℝ) - (N : ℝ) = N := by push_cast; ring
      rw [hba]
      have hNs : (N : ℝ) * s ≤ Real.sqrt D := by
        by_contra hcon
        push_neg at hcon
        have : (Real.sqrt D) ^ 2 < ((N : ℝ) * s) ^ 2 := by
          exact pow_lt_pow_left₀ hcon hsD (by norm_num)
        have e : ((N : ℝ) * s) ^ 2 = D / (8 * Real.pi) := by
          rw [mul_pow, hs2, hlam]; field_simp
        have : D / (8 * Real.pi) ≤ D := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      have hinv : 1 / s ≤ 6 * Real.sqrt D := by
        by_contra hcon
        push_neg at hcon
        have hu : 0 < 1 / s := by positivity
        have h1 : (6 * Real.sqrt D) ^ 2 < (1 / s) ^ 2 :=
          pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
        have e : (1 / s) ^ 2 = 8 * Real.pi * (N : ℝ) ^ 2 / D := by
          rw [one_div, inv_pow, hs2, hlam]; field_simp
        have h2 : 8 * Real.pi * (N : ℝ) ^ 2 / D ≤ 8 * Real.pi * D := by
          rw [div_le_iff₀ hDpos]
          have : (N : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hDN 2
          nlinarith [Real.pi_pos]
        have : 8 * Real.pi * D ≤ 36 * D := by
          nlinarith [Real.pi_lt_d2]
        nlinarith
      nlinarith
    · intro n h1 h2
      have hn : 0 < n := by omega
      obtain ⟨hp1, hp2⟩ := logp_bounds n hn
      have hnr : (N : ℝ) + 1 ≤ n := by exact_mod_cast h1
      have hnr' : (n : ℝ) + 1 ≤ 2 * N := by
        have : n + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1 + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - ((fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) n)
          = -(D / (2 * Real.pi)) * (Real.log n + Real.log (n + 2) - 2 * Real.log (n + 1)) := by
        simp only [Nat.cast_add, Nat.cast_one]
        have : (n : ℝ) + 1 + 1 = n + 2 := by ring
        rw [this]; ring
      rw [e]
      have h3 : (1 : ℝ) / (4 * (N : ℝ) ^ 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h4 : -1 / ((n : ℝ) + 1) ^ 2 = -(1 / ((n : ℝ) + 1) ^ 2) := by ring
      have hq : 0 ≤ D / (2 * Real.pi) := by positivity
      have : lam = D / (2 * Real.pi) * (1 / (4 * (N : ℝ) ^ 2)) := by
        rw [hlam]; field_simp; ring
      have h5 : D / (2 * Real.pi) * (1 / (4 * (N : ℝ) ^ 2))
          ≤ D / (2 * Real.pi) * (1 / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hq
      nlinarith
    · intro n h1 h2
      have hn : 0 < n := by omega
      obtain ⟨hp1, hp2⟩ := logp_bounds n hn
      have hnr : (N : ℝ) + 1 ≤ n := by exact_mod_cast h1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1 + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - ((fun n : ℕ => -D * Real.log n / (2 * Real.pi)) (n + 1)
          - (fun n : ℕ => -D * Real.log n / (2 * Real.pi)) n)
          = -(D / (2 * Real.pi)) * (Real.log n + Real.log (n + 2) - 2 * Real.log (n + 1)) := by
        simp only [Nat.cast_add, Nat.cast_one]
        have : (n : ℝ) + 1 + 1 = n + 2 := by ring
        rw [this]; ring
      rw [e]
      have h3 : 1 / ((n : ℝ) * (n + 2)) ≤ 1 / ((N : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h4 : -1 / ((n : ℝ) * (n + 2)) = -(1 / ((n : ℝ) * (n + 2))) := by ring
      have hq : 0 ≤ D / (2 * Real.pi) := by positivity
      have : 4 * lam = D / (2 * Real.pi) * (1 / (N : ℝ) ^ 2) := by
        rw [hlam]; field_simp; ring
      have h5 : D / (2 * Real.pi) * (1 / ((n : ℝ) * (n + 2)))
          ≤ D / (2 * Real.pi) * (1 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hq
      nlinarith
  refine ⟨80, by norm_num, fun N hN D hDN => ?_⟩
  rcases le_or_gt 0 D with hD | hD
  · rw [abs_of_nonneg hD] at hDN ⊢
    exact key N hN D hDN
  · rw [abs_of_neg hD] at hDN ⊢
    rw [← norm_sum_ph_neg]
    exact key N hN (-D) hDN

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

lemma harmonic_real_le (N : ℕ) : ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  exact this

lemma fibre_card_le_two {ι : Type} (R : Finset ι) (t : ι → ℝ)
    (hsp : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) (r : ι) (k : ℕ) :
    (R.filter (fun s => ⌊|t r - t s|⌋₊ = k)).card ≤ 2 := by
  set F := R.filter (fun s => ⌊|t r - t s|⌋₊ = k) with hF
  have hmem : ∀ s ∈ F, s ∈ R ∧ (k : ℝ) ≤ |t r - t s| ∧ |t r - t s| < k + 1 := by
    intro s hs
    rw [hF, Finset.mem_filter] at hs
    obtain ⟨hsR, hk⟩ := hs
    refine ⟨hsR, ?_, ?_⟩
    · rw [← hk]; exact Nat.floor_le (abs_nonneg _)
    · rw [← hk]; exact Nat.lt_floor_add_one _
  have hup : (F.filter (fun s => t r < t s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨haR, hak1, hak2⟩ := hmem a ha1
    obtain ⟨hbR, hbk1, hbk2⟩ := hmem b hb1
    by_contra hne
    have h1 := hsp a haR b hbR hne
    have da : |t r - t a| = t a - t r := by rw [abs_of_neg (by linarith)]; ring
    have db : |t r - t b| = t b - t r := by rw [abs_of_neg (by linarith)]; ring
    have : |t a - t b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hlow : (F.filter (fun s => ¬ t r < t s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨haR, hak1, hak2⟩ := hmem a ha1
    obtain ⟨hbR, hbk1, hbk2⟩ := hmem b hb1
    by_contra hne
    have h1 := hsp a haR b hbR hne
    have da : |t r - t a| = t r - t a := abs_of_nonneg (by linarith)
    have db : |t r - t b| = t r - t b := abs_of_nonneg (by linarith)
    have : |t a - t b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have := Finset.card_filter_add_card_filter_not (s := F) (fun s => t r < t s)
  omega

theorem spaced_kernel_sum : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ {ι : Type} (R : Finset ι) (t : ι → ℝ),
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) → ∀ T0 : ℝ,
    (∀ r ∈ R, ∀ s ∈ R, |t r - t s| ≤ T0) → ∀ r ∈ R,
    ∑ s ∈ R, ‖∑ n ∈ Ioc N (2 * N), ph n (t r - t s)‖ ≤
      C * (N * Real.log (N + 2) + R.card * Real.sqrt T0) := by
  obtain ⟨C1, hC1, hs⟩ := kernel_small
  obtain ⟨C2, hC2, hl⟩ := kernel_large
  refine ⟨1 + 4 * C1 + C2, by positivity, ?_⟩
  intro N hN ι R t hsp T0 hT r hr
  classical
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set K : ι → ℝ := fun s => ‖∑ n ∈ Ioc N (2 * N), ph n (t r - t s)‖ with hK
  set S := (R.erase r).filter (fun s => |t r - t s| ≤ N) with hS

  have hpt : ∀ s ∈ R.erase r, K s ≤ (if |t r - t s| ≤ N then C1 * N / |t r - t s| else 0)
      + C2 * Real.sqrt T0 := by
    intro s hs'
    obtain ⟨hsr, hsR⟩ := Finset.mem_erase.mp hs'
    have hd1 : 1 ≤ |t r - t s| := hsp r hr s hsR (Ne.symm hsr)
    have hdT : |t r - t s| ≤ T0 := hT r hr s hsR
    have hnn : 0 ≤ C2 * Real.sqrt T0 := by positivity
    by_cases hc : |t r - t s| ≤ N
    · rw [if_pos hc]
      have := hs N hN (t r - t s) hd1 hc
      simp only [hK]
      linarith
    · rw [if_neg hc]
      push Not at hc
      have := hl N hN (t r - t s) hc.le
      have h2 : Real.sqrt |t r - t s| ≤ Real.sqrt T0 := Real.sqrt_le_sqrt hdT
      simp only [hK]
      nlinarith

  have hsmall : ∑ s ∈ S, C1 * N / |t r - t s| ≤ 2 * C1 * N * (1 + Real.log N) := by
    have hmaps : ∀ s ∈ S, ⌊|t r - t s|⌋₊ ∈ Icc 1 N := by
      intro s hs'
      rw [hS, Finset.mem_filter, Finset.mem_erase] at hs'
      obtain ⟨⟨hsr, hsR⟩, hle⟩ := hs'
      have hd1 : 1 ≤ |t r - t s| := hsp r hr s hsR (Ne.symm hsr)
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.le_floor (by simpa using hd1)
      · exact Nat.floor_le_of_le hle
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k ∈ Icc 1 N,
        ∑ s ∈ S.filter (fun s => ⌊|t r - t s|⌋₊ = k), C1 * N / |t r - t s|
          ≤ 2 * (C1 * N * ((k : ℝ))⁻¹) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hcard : (S.filter (fun s => ⌊|t r - t s|⌋₊ = k)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card ?_) (fibre_card_le_two R t hsp r k)
        intro s hs'
        rw [Finset.mem_filter] at hs' ⊢
        rw [hS, Finset.mem_filter, Finset.mem_erase] at hs'
        exact ⟨hs'.1.1.2, hs'.2⟩
      have hbd : ∀ s ∈ S.filter (fun s => ⌊|t r - t s|⌋₊ = k),
          C1 * N / |t r - t s| ≤ C1 * N * ((k : ℝ))⁻¹ := by
        intro s hs'
        rw [Finset.mem_filter] at hs'
        have hge : (k : ℝ) ≤ |t r - t s| := by
          rw [← hs'.2]; exact Nat.floor_le (abs_nonneg _)
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (by linarith) hge
      calc _ ≤ (S.filter (fun s => ⌊|t r - t s|⌋₊ = k)).card • (C1 * N * ((k : ℝ))⁻¹) :=
            Finset.sum_le_card_nsmul _ _ _ hbd
        _ ≤ 2 • (C1 * N * ((k : ℝ))⁻¹) :=
            nsmul_le_nsmul_left (by positivity) hcard
        _ = _ := by simp
    calc _ ≤ ∑ k ∈ Icc 1 N, 2 * (C1 * N * ((k : ℝ))⁻¹) := Finset.sum_le_sum hfib
      _ = 2 * C1 * N * ∑ k ∈ Icc 1 N, ((k : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring
      _ ≤ 2 * C1 * N * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_real_le N) (by positivity)

  have hsum : ∑ s ∈ R.erase r, K s ≤ 2 * C1 * N * (1 + Real.log N) + R.card * (C2 * Real.sqrt T0) := by
    calc ∑ s ∈ R.erase r, K s
        ≤ ∑ s ∈ R.erase r, ((if |t r - t s| ≤ N then C1 * N / |t r - t s| else 0)
            + C2 * Real.sqrt T0) := Finset.sum_le_sum hpt
      _ = ∑ s ∈ S, C1 * N / |t r - t s| + (R.erase r).card * (C2 * Real.sqrt T0) := by
          rw [Finset.sum_add_distrib, hS, Finset.sum_filter]
          simp
      _ ≤ _ := by
          have : ((R.erase r).card : ℝ) ≤ R.card := by exact_mod_cast Finset.card_erase_le
          have hnn : 0 ≤ C2 * Real.sqrt T0 := by positivity
          nlinarith
  have hKr : K r ≤ N := norm_sum_ph_le N _
  have hsplit : ∑ s ∈ R, K s = K r + ∑ s ∈ R.erase r, K s :=
    (Finset.add_sum_erase R K hr).symm
  have hL1 : 1 ≤ Real.log (N + 2) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) + 2 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N + 2) := Real.log_le_log (Real.exp_pos 1) h3
  have hlogN : Real.log N ≤ Real.log (N + 2) := Real.log_le_log hNpos (by linarith)
  have hcardnn : 0 ≤ (R.card : ℝ) * Real.sqrt T0 := by positivity
  show ∑ s ∈ R, K s ≤ _
  rw [hsplit]
  nlinarith [mul_nonneg hC1.le hNpos.le, mul_nonneg (mul_nonneg hC1.le hNpos.le) (sub_nonneg.mpr hL1),
    mul_nonneg hNpos.le (sub_nonneg.mpr hL1), mul_nonneg hC2.le hcardnn,
    mul_nonneg (mul_nonneg hC1.le hNpos.le) (sub_nonneg.mpr hlogN)]

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

theorem large_values_window : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ {ι : Type} (R : Finset ι)
    (t u : ι → ℝ), (∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) → ∀ T0 : ℝ,
    (∀ r ∈ R, ∀ s ∈ R, |t r - t s| ≤ T0) → (∀ r ∈ R, 0 ≤ u r ∧ u r ≤ 1) →
    ∀ (b : ℕ → ℂ) (V : ℝ),
    (∀ r ∈ R, V ≤ ‖∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ)‖) →
    0 ≤ V →
    R.card * V ^ 2 ≤ 2 * (∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2) *
      (C * (N * Real.log (N + 2) + R.card * Real.sqrt T0)) := by
  obtain ⟨C, hC, hsp⟩ := spaced_kernel_sum
  refine ⟨C, hC, fun N hN ι R t u hsep T0 hT0 hu b V hV hV0 => ?_⟩
  set M : ℝ := C * (N * Real.log (N + 2) + R.card * Real.sqrt T0) with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  set G : ℝ := ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 with hGdef
  have hG0 : 0 ≤ G := sum_nonneg (fun _ _ => by positivity)
  have hK : ∀ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ Ioc N (2 * N), ph n (t r - t s)‖ ≤ M :=
    fun r hr => hsp N hN R t hsep T0 hT0 r hr

  set A : ℕ → ι → ℂ := fun m r => ∑ n ∈ Ioc N m, b n * ph n (t r) with hA
  have hHal : ∀ m ∈ Ioc N (2 * N), ∑ r ∈ R, ‖A m r‖ ^ 2 ≤ G * M := by
    intro m hm
    have hsub : Ioc N m ⊆ Ioc N (2 * N) := Finset.Ioc_subset_Ioc_right (Finset.mem_Ioc.mp hm).2
    have h1 := halasz_dual R t (Ioc N m) (Ioc N (2 * N)) hsub b M hM0 hK
    have h2 : ∑ n ∈ Ioc N m, ‖b n‖ ^ 2 ≤ G :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    calc ∑ r ∈ R, ‖A m r‖ ^ 2 = ∑ r ∈ R, ‖∑ n ∈ Ioc N m, b n * ph n (t r)‖ ^ 2 := rfl
      _ ≤ (∑ n ∈ Ioc N m, ‖b n‖ ^ 2) * M := h1
      _ ≤ G * M := mul_le_mul_of_nonneg_right h2 hM0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : 2 * N ∈ Ioc N (2 * N) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩

  have hpt : ∀ r ∈ R, V ^ 2 ≤ ‖A (2 * N) r‖ ^ 2 +
      (1 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N), ‖A m r‖ ^ 2 := by
    intro r hr
    have hab := abel_shift N (2 * N) hN (fun n => b n * ph n (t r)) (u r) (hu r hr).1 (hu r hr).2
    have hV' := hV r hr
    calc V ^ 2 ≤ ‖∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ hV0 hV' 2
      _ ≤ _ := hab
  have hsum : (R.card : ℝ) * V ^ 2 ≤ ∑ r ∈ R, (‖A (2 * N) r‖ ^ 2 +
      (1 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N), ‖A m r‖ ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, sum_comm] at hsum
  have hB : ∑ m ∈ Ioc N (2 * N), ∑ r ∈ R, ‖A m r‖ ^ 2 ≤ N * (G * M) := by
    calc ∑ m ∈ Ioc N (2 * N), ∑ r ∈ R, ‖A m r‖ ^ 2 ≤ ∑ m ∈ Ioc N (2 * N), G * M :=
          sum_le_sum hHal
      _ = N * (G * M) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
          congr 1
          push_cast [show 2 * N - N = N by omega]
          ring
  have h1 := hHal (2 * N) h2N
  have h3 : (1 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N), ∑ r ∈ R, ‖A m r‖ ^ 2 ≤ G * M := by
    calc (1 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N), ∑ r ∈ R, ‖A m r‖ ^ 2 ≤ (1 / (N : ℝ)) * (N * (G * M)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = G * M := by field_simp
  calc (R.card : ℝ) * V ^ 2 ≤ G * M + G * M := hsum.trans (add_le_add h1 h3)
    _ = 2 * G * M := by ring

theorem large_values_count : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ {ι : Type} (R : Finset ι)
    (t u : ι → ℝ), (∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) → ∀ T' : ℝ, 1 ≤ T' →
    (∀ r ∈ R, |t r| ≤ T') → (∀ r ∈ R, 0 ≤ u r ∧ u r ≤ 1) →
    ∀ (b : ℕ → ℂ) (V : ℝ), 0 < V →
    (∀ r ∈ R, V ≤ ‖∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ)‖) →
    (R.card : ℝ) ≤ C * (1 + (∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2) ^ 2 * T' / V ^ 4) *
      ((∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2) * N * Real.log (N + 2) / V ^ 2) := by
  obtain ⟨C, hC, hW⟩ := large_values_window
  refine ⟨512 * (C + 1) ^ 3, by positivity, fun N hN ι R t u hsep T' hT' ht hu b V hV hlarge => ?_⟩
  set G : ℝ := ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 with hGdef
  have hG0 : 0 ≤ G := sum_nonneg (fun _ _ => by positivity)
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hL1 : Real.log 2 ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rcases eq_or_lt_of_le hG0 with hG | hGpos
  ·
    have hR : R = ∅ := by
      by_contra hne
      obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hb : ∀ n ∈ Ioc N (2 * N), b n = 0 := by
        intro n hn
        have := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hG.symm n hn
        simpa using this
      have := hlarge r hr
      rw [sum_eq_zero (fun n hn => by rw [hb n hn]; ring), norm_zero] at this
      linarith
    subst hR
    simp only [card_empty, Nat.cast_zero]
    rw [← hG]; simp

  set T0 : ℝ := (V ^ 2 / (8 * G * C)) ^ 2 with hT0def
  have hT0pos : 0 < T0 := by positivity
  have hsqrt : Real.sqrt T0 = V ^ 2 / (8 * G * C) := Real.sqrt_sq (by positivity)

  set w : ι → ℤ := fun r => ⌊t r / T0⌋ with hw
  set K : Finset ℤ := Icc ⌊-(T' / T0)⌋ ⌊T' / T0⌋ with hK
  have hmaps : ∀ r ∈ R, w r ∈ K := by
    intro r hr
    have h1 := ht r hr
    rw [abs_le] at h1
    refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
    · rw [← neg_div]; exact div_le_div_of_nonneg_right h1.1 hT0pos.le
    · exact div_le_div_of_nonneg_right h1.2 hT0pos.le
  have hcardK : (K.card : ℝ) ≤ 2 * T' / T0 + 2 := by
    rw [hK, Int.card_Icc]
    have a1 := Int.floor_le (T' / T0)
    have a2 := Int.lt_floor_add_one (-(T' / T0))
    have hle : ⌊-(T' / T0)⌋ ≤ ⌊T' / T0⌋ :=
      Int.floor_mono (by have : 0 ≤ T' / T0 := by positivity
                         linarith)
    have hz0 : 0 ≤ ⌊T' / T0⌋ + 1 - ⌊-(T' / T0)⌋ := by omega
    have hc : (((⌊T' / T0⌋ + 1 - ⌊-(T' / T0)⌋).toNat : ℕ) : ℝ) =
        ((⌊T' / T0⌋ + 1 - ⌊-(T' / T0)⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
    rw [hc]
    push_cast
    have : 2 * T' / T0 = 2 * (T' / T0) := by ring
    rw [this]; linarith
  have hwin : ∀ k ∈ K, ((R.filter (fun r => w r = k)).card : ℝ) ≤
      4 * G * C * N * Real.log (N + 2) / V ^ 2 := by
    intro k _
    set Rk := R.filter (fun r => w r = k)
    have hsep' : ∀ r ∈ Rk, ∀ s ∈ Rk, r ≠ s → 1 ≤ |t r - t s| := fun r hr s hs =>
      hsep r (mem_filter.mp hr).1 s (mem_filter.mp hs).1
    have hT0' : ∀ r ∈ Rk, ∀ s ∈ Rk, |t r - t s| ≤ T0 := by
      intro r hr s hs
      have er := (mem_filter.mp hr).2
      have es := (mem_filter.mp hs).2
      have hr1 := Int.floor_le (t r / T0)
      have hr2 := Int.lt_floor_add_one (t r / T0)
      have hs1 := Int.floor_le (t s / T0)
      have hs2 := Int.lt_floor_add_one (t s / T0)
      simp only [hw] at er es
      rw [er] at hr1 hr2; rw [es] at hs1 hs2
      have : |t r / T0 - t s / T0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hT0pos, div_le_one hT0pos] at this
      exact this
    have hu' : ∀ r ∈ Rk, 0 ≤ u r ∧ u r ≤ 1 := fun r hr => hu r (mem_filter.mp hr).1
    have hl' : ∀ r ∈ Rk, V ≤ ‖∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ)‖ :=
      fun r hr => hlarge r (mem_filter.mp hr).1
    have h := hW N hN Rk t u hsep' T0 hT0' hu' b V hl' hV.le
    rw [hsqrt, ← hGdef] at h
    have hkey : (Rk.card : ℝ) * V ^ 2 ≤ 2 * G * (C * (N * Real.log (N + 2))) + (Rk.card : ℝ) * V ^ 2 / 4 := by
      have : 2 * G * (C * (N * Real.log (N + 2) + Rk.card * (V ^ 2 / (8 * G * C)))) =
          2 * G * (C * (N * Real.log (N + 2))) + (Rk.card : ℝ) * V ^ 2 / 4 := by
        field_simp; ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith

  have hcard : (R.card : ℝ) = ∑ k ∈ K, ((R.filter (fun r => w r = k)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
  rw [hcard]
  calc ∑ k ∈ K, ((R.filter (fun r => w r = k)).card : ℝ) ≤ ∑ k ∈ K, 4 * G * C * N * Real.log (N + 2) / V ^ 2 :=
        sum_le_sum hwin
    _ = K.card * (4 * G * C * N * Real.log (N + 2) / V ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * T' / T0 + 2) * (4 * G * C * N * Real.log (N + 2) / V ^ 2) :=
        mul_le_mul_of_nonneg_right hcardK (by positivity)
    _ = (2 + 2 * T' * (64 * G ^ 2 * C ^ 2) / V ^ 4) * (4 * C) * (G * N * Real.log (N + 2) / V ^ 2) := by
        rw [hT0def]; field_simp; ring
    _ ≤ 512 * (C + 1) ^ 3 * (1 + G ^ 2 * T' / V ^ 4) * (G * N * Real.log (N + 2) / V ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hx : 0 ≤ G ^ 2 * T' / V ^ 4 := by positivity
        have e : 2 * T' * (64 * G ^ 2 * C ^ 2) / V ^ 4 = 128 * C ^ 2 * (G ^ 2 * T' / V ^ 4) := by ring
        rw [e]
        have c1 : 8 * C ≤ 512 * (C + 1) ^ 3 := by nlinarith [sq_nonneg C, pow_pos hC 3]
        have c2 : 512 * C ^ 3 ≤ 512 * (C + 1) ^ 3 := by
          have := pow_le_pow_left₀ hC.le (show C ≤ C + 1 by linarith) 3; linarith
        nlinarith [mul_le_mul_of_nonneg_right c2 hx]
    _ = _ := by ring

end OMA.E1095.ZD
end

section

open Finset

namespace OMA.E1095.ZD

noncomputable def aE (σ : ℝ) : ℝ := 9 * σ / 5 - 1
noncomputable def Xp (σ T : ℝ) : ℕ := ⌊T ^ aE σ⌋₊
noncomputable def Sp (σ T : ℝ) : ℝ := ∑ m ∈ Icc 1 (Xp σ T), (m : ℝ) ^ (-σ)
noncomputable def xp (σ T : ℝ) : ℕ := ⌈(20 * Sp σ T * T) ^ (1 / σ)⌉₊

lemma T4_ge (T : ℝ) (hT : (10 : ℝ) ^ 40 ≤ T) : (10 : ℝ) ^ 10 ≤ T ^ (1 / 4 : ℝ) := by
  have hT0 : 0 < T := by linarith [show (0:ℝ) < 10 ^ 40 by positivity]
  by_contra h
  push_neg at h
  have h4 : (T ^ (1 / 4 : ℝ)) ^ 4 < ((10 : ℝ) ^ 10) ^ 4 :=
    pow_lt_pow_left₀ h (Real.rpow_nonneg hT0.le _) (by norm_num)
  have : (T ^ (1 / 4 : ℝ)) ^ 4 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  rw [this] at h4
  norm_num at h4
  linarith

lemma l_le (T : ℝ) (hT : 1 ≤ T) : 1 + Real.log T ≤ 9 * T ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_rpow_div (x := T) (ε := 1 / 8) (by linarith) (by norm_num)
  have h1 : 1 ≤ T ^ (1 / 8 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have : T ^ (1 / 8 : ℝ) / (1 / 8) = 8 * T ^ (1 / 8 : ℝ) := by field_simp
  rw [this] at h
  linarith

lemma l_sq (T : ℝ) (hT : 1 ≤ T) : (1 + Real.log T) ^ 2 ≤ 81 * T ^ (1 / 4 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have h0 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have h := l_le T hT
  have h2 : (1 + Real.log T) ^ 2 ≤ (9 * T ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have : (T ^ (1 / 8 : ℝ)) ^ 2 = T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  calc _ ≤ _ := h2
    _ = 81 * (T ^ (1 / 8 : ℝ)) ^ 2 := by ring
    _ = _ := by rw [this]

lemma ineqA (T : ℝ) (hT : (10 : ℝ) ^ 40 ≤ T) :
    320 * (1 + Real.log T) ^ 2 * T ^ (1 / 2 : ℝ) ≤ T := by
  have hT1 : 1 ≤ T := by linarith [show (1:ℝ) ≤ 10 ^ 40 by norm_num]
  have hT0 : 0 < T := by linarith
  have h4 := T4_ge T hT
  have hl := l_sq T hT1
  have hp : (0:ℝ) < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have e1 : T ^ (1 / 4 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hT0]; norm_num
  have e2 : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hp34 : (0:ℝ) < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT0 _
  calc 320 * (1 + Real.log T) ^ 2 * T ^ (1 / 2 : ℝ) ≤ 320 * (81 * T ^ (1 / 4 : ℝ)) * T ^ (1 / 2 : ℝ) := by
        gcongr
    _ = 25920 * T ^ (3 / 4 : ℝ) := by rw [← e1]; ring
    _ ≤ T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by nlinarith
    _ = T := e2

lemma ineqB (T : ℝ) (hT : (10 : ℝ) ^ 40 ≤ T) :
    3200 * (1 + Real.log T) ^ 2 * T ^ (9 / 5 : ℝ) ≤ T ^ (3 : ℕ) := by
  have hT1 : 1 ≤ T := by linarith [show (1:ℝ) ≤ 10 ^ 40 by norm_num]
  have hT0 : 0 < T := by linarith
  have h4 := T4_ge T hT
  have hl := l_sq T hT1
  have hp : (0:ℝ) < T ^ (9 / 5 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have e1 : T ^ (1 / 4 : ℝ) * T ^ (9 / 5 : ℝ) = T ^ (41 / 20 : ℝ) := by
    rw [← Real.rpow_add hT0]; norm_num
  have e2 : T ^ (41 / 20 : ℝ) * T ^ (19 / 20 : ℝ) = T ^ (3 : ℕ) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_natCast]; norm_num
  have hp2 : (0:ℝ) < T ^ (41 / 20 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have h19 : T ^ (1 / 4 : ℝ) ≤ T ^ (19 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  calc 3200 * (1 + Real.log T) ^ 2 * T ^ (9 / 5 : ℝ) ≤ 3200 * (81 * T ^ (1 / 4 : ℝ)) * T ^ (9 / 5 : ℝ) := by
        gcongr
    _ = 259200 * T ^ (41 / 20 : ℝ) := by rw [← e1]; ring
    _ ≤ T ^ (41 / 20 : ℝ) * T ^ (19 / 20 : ℝ) := by nlinarith
    _ = _ := e2

theorem params_spec : ∃ T1 : ℝ, 2 ≤ T1 ∧ ∀ σ T : ℝ, 13 / 18 ≤ σ → σ < 1 → T1 ≤ T →
    1 ≤ Xp σ T ∧ Xp σ T ≤ xp σ T ∧ T ^ aE σ ≤ 2 * (Xp σ T : ℝ) ∧
    ((Xp σ T * xp σ T : ℕ) : ℝ) ≤ 3200 * (1 + Real.log T) ^ 2 * T ^ (9 / 5 : ℝ) ∧
    ((Xp σ T * xp σ T : ℕ) : ℝ) ≤ T ^ (3 : ℕ) ∧
    20 * Sp σ T * T ≤ (xp σ T : ℝ) ^ σ ∧
    8 * Sp σ T * (xp σ T : ℝ) ^ (1 - σ) ≤ T ∧ 1 ≤ Sp σ T := by
  refine ⟨10 ^ 40, by norm_num, ?_⟩
  intro σ T hσ1 hσ2 hT
  have hT1 : 1 ≤ T := by linarith [show (1:ℝ) ≤ 10 ^ 40 by norm_num]
  have hT0 : 0 < T := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = aE σ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - σ := ⟨_, rfl⟩
  have ha0 : 3 / 10 ≤ a := by rw [ha]; unfold aE; linarith
  have ha1 : a ≤ 4 / 5 := by rw [ha]; unfold aE; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 5 / 18 := by rw [hd]; linarith
  rw [← ha]
  obtain ⟨X, hXd⟩ : ∃ X, X = Xp σ T := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = Sp σ T := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = xp σ T := ⟨_, rfl⟩
  rw [← hXd, ← hSd, ← hxd]
  have hXdef : X = ⌊T ^ a⌋₊ := by rw [hXd, ha]; rfl
  have hSdef : S = ∑ m ∈ Icc 1 X, (m : ℝ) ^ (-σ) := by rw [hSd, hXd]; rfl
  have hxdef : x = ⌈(20 * S * T) ^ (1 / σ)⌉₊ := by rw [hxd, hSd]; rfl
  have hTa1 : 1 ≤ T ^ a := Real.one_le_rpow hT1 (by linarith)
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Nat.le_floor (by simpa using hTa1)
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXle : (X : ℝ) ≤ T ^ a := by rw [hXdef]; exact Nat.floor_le (by positivity)
  have hXlt : T ^ a < X + 1 := by rw [hXdef]; exact Nat.lt_floor_add_one _
  have h2X : T ^ a ≤ 2 * (X : ℝ) := by linarith
  have hTaT : T ^ a ≤ T := by
    calc T ^ a ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hXT : (X : ℝ) ≤ T := hXle.trans hTaT

  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ^ (-σ) ≤ S := by
      rw [hSdef]
      have := Finset.single_le_sum (f := fun m : ℕ => (m : ℝ) ^ (-σ))
        (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (show 1 ∈ Icc 1 X by simp [hX1])
      simpa using this
    simpa using this
  have hl0 : 1 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
  have hSle : S ≤ (X : ℝ) ^ d * (1 + Real.log X) := by
    rw [hSdef]
    calc ∑ m ∈ Icc 1 X, (m : ℝ) ^ (-σ) ≤ ∑ m ∈ Icc 1 X, (X : ℝ) ^ d * (m : ℝ)⁻¹ := by
          apply sum_le_sum; intro m hm
          have hm1 := (mem_Icc.mp hm)
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1.1
          have : (m : ℝ) ^ (-σ) = (m : ℝ) ^ d * (m : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hm0]; congr 1; rw [hd]; ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_rpow hm0.le (by exact_mod_cast hm1.2) hd0.le
      _ = (X : ℝ) ^ d * ∑ m ∈ Icc 1 X, (m : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hh := harmonic_le_one_add_log X
          have hc : (∑ k ∈ Icc 1 X, (k : ℝ)⁻¹) = ((harmonic X : ℚ) : ℝ) := by
            simp [harmonic_eq_sum_Icc]
          rw [hc]; exact hh
  have hlogX : Real.log X ≤ Real.log T := Real.log_le_log (by linarith) hXT
  have hXd_le : (X : ℝ) ^ d ≤ T ^ (a * d) := by
    rw [Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow (by linarith) hXle hd0.le
  have hSle2 : S ≤ T ^ (a * d) * (1 + Real.log T) := by
    refine hSle.trans ?_
    apply mul_le_mul hXd_le (by linarith) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ X from hXr1)]) (by positivity)
  set l : ℝ := 1 + Real.log T with hl

  have h20ST : 20 * T ≤ 20 * S * T := by nlinarith
  have h20ST1 : 1 ≤ 20 * S * T := by nlinarith
  have hσ1' : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (20 * S * T) ^ (1 / σ) := ⟨_, rfl⟩
  have hyge : 20 * S * T ≤ y := by rw [hy]; exact Real.self_le_rpow_of_one_le h20ST1 hσ1'
  have hy20 : 20 * T ≤ y := h20ST.trans hyge
  have hxy : y ≤ x := by rw [hxdef, ← hy]; exact Nat.le_ceil _
  have hxy2 : (x : ℝ) ≤ y + 1 := by rw [hxdef, ← hy]; exact (Nat.ceil_lt_add_one (by linarith)).le
  have hx2 : (x : ℝ) ≤ 2 * y := by linarith
  have hXx : X ≤ x := by
    have : (X : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have hxσ : 20 * S * T ≤ (x : ℝ) ^ σ := by
    calc 20 * S * T = y ^ σ := by
          rw [hy, ← Real.rpow_mul (by linarith), one_div_mul_cancel hσ0.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by linarith) hxy hσ0.le
  have hS0 : 0 ≤ S := by linarith
  have hST_le : 20 * S * T ≤ (20 * l) * T ^ (1 + a * d) := by
    have : T ^ (1 + a * d) = T * T ^ (a * d) := by
      rw [Real.rpow_add hT0, Real.rpow_one]
    rw [this]
    have := mul_le_mul_of_nonneg_right hSle2 (show (0:ℝ) ≤ 20 * T by linarith)
    nlinarith
  have hl20 : 1 ≤ 20 * l := by linarith
  have hy_le : y ≤ (20 * l) ^ (1 / σ) * T ^ ((1 + a * d) / σ) := by
    rw [hy]
    calc (20 * S * T) ^ (1 / σ) ≤ ((20 * l) * T ^ (1 + a * d)) ^ (1 / σ) :=
          Real.rpow_le_rpow (by linarith) hST_le (by linarith)
      _ = _ := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hT0.le]
          congr 2; ring
  have hσ2' : 1 / σ ≤ 2 := by rw [div_le_iff₀ hσ0]; linarith
  have hexp1 : a + (1 + a * d) / σ = 9 / 5 := by
    rw [ha, hd]; unfold aE; field_simp; ring
  have hexp2 : a * d + (1 + a * d) * d / σ = 9 * d / 5 := by
    rw [ha, hd]; unfold aE; field_simp; ring
  have hTpos : ∀ r : ℝ, 0 < T ^ r := fun r => Real.rpow_pos_of_pos hT0 r
  have h1 : (20 * l) ^ (1 / σ) ≤ (20 * l) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl20 hσ2'
  have h2 : (20 * l) ^ (2 : ℝ) = (20 * l) ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  have hp95 := hTpos (9 / 5 : ℝ)
  have hprod : (X : ℝ) * x ≤ 3200 * l ^ 2 * T ^ (9 / 5 : ℝ) := by
    have e : T ^ a * T ^ ((1 + a * d) / σ) = T ^ (9 / 5 : ℝ) := by
      rw [← Real.rpow_add hT0, hexp1]
    have : (X : ℝ) * x ≤ 2 * (20 * l) ^ 2 * T ^ (9 / 5 : ℝ) := by
      calc (X : ℝ) * x ≤ T ^ a * (2 * y) :=
            mul_le_mul hXle hx2 (Nat.cast_nonneg _) (by positivity)
        _ ≤ T ^ a * (2 * ((20 * l) ^ (1 / σ) * T ^ ((1 + a * d) / σ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ ≤ T ^ a * (2 * ((20 * l) ^ 2 * T ^ ((1 + a * d) / σ))) := by
            rw [← h2]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (hTpos _).le
        _ = 2 * (20 * l) ^ 2 * (T ^ a * T ^ ((1 + a * d) / σ)) := by ring
        _ = _ := by rw [e]
    have hn : 0 ≤ l ^ 2 * T ^ (9 / 5 : ℝ) := by positivity
    have e1 : 2 * (20 * l) ^ 2 * T ^ (9 / 5 : ℝ) = 800 * (l ^ 2 * T ^ (9 / 5 : ℝ)) := by ring
    have e2 : 3200 * l ^ 2 * T ^ (9 / 5 : ℝ) = 3200 * (l ^ 2 * T ^ (9 / 5 : ℝ)) := by ring
    rw [e1] at this; rw [e2]; linarith
  have hyd : y ^ d ≤ (20 * l) * T ^ ((1 + a * d) * d / σ) := by
    calc y ^ d ≤ ((20 * l) ^ (1 / σ) * T ^ ((1 + a * d) / σ)) ^ d :=
          Real.rpow_le_rpow (by linarith) hy_le hd0.le
      _ = (20 * l) ^ (1 / σ * d) * T ^ ((1 + a * d) * d / σ) := by
          rw [Real.mul_rpow (by positivity) (hTpos _).le, ← Real.rpow_mul (by linarith),
            ← Real.rpow_mul hT0.le]
          congr 2; ring
      _ ≤ (20 * l) ^ (1 : ℝ) * T ^ ((1 + a * d) * d / σ) := by
          apply mul_le_mul_of_nonneg_right _ (hTpos _).le
          apply Real.rpow_le_rpow_of_exponent_le hl20
          have : 1 / σ * d = d / σ := by ring
          rw [this, div_le_one hσ0]; linarith
      _ = _ := by rw [Real.rpow_one]
  have hxd2 : (x : ℝ) ^ d ≤ 2 * ((20 * l) * T ^ ((1 + a * d) * d / σ)) := by
    calc (x : ℝ) ^ d ≤ (2 * y) ^ d := Real.rpow_le_rpow (Nat.cast_nonneg _) hx2 hd0.le
      _ = 2 ^ d * y ^ d := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * ((20 * l) * T ^ ((1 + a * d) * d / σ)) := by
          have h2d : (2 : ℝ) ^ d ≤ 2 := by
            calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul h2d hyd (Real.rpow_nonneg (by linarith) _) (by norm_num)
  refine ⟨hX1, hXx, h2X, ?_, ?_, hxσ, ?_, hS1⟩
  · push_cast; exact hprod
  · push_cast; exact hprod.trans (ineqB T hT)
  · rw [← hd]
    have hTe := hTpos (a * d)
    have hTe2 := hTpos ((1 + a * d) * d / σ)
    have hxd0 : 0 ≤ (x : ℝ) ^ d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc 8 * S * (x : ℝ) ^ d ≤ 8 * (T ^ (a * d) * l) * (2 * ((20 * l) * T ^ ((1 + a * d) * d / σ))) := by
          apply mul_le_mul _ hxd2 hxd0 (by positivity)
          linarith
      _ = 320 * l ^ 2 * (T ^ (a * d) * T ^ ((1 + a * d) * d / σ)) := by ring
      _ = 320 * l ^ 2 * T ^ (9 * d / 5) := by rw [← Real.rpow_add hT0, hexp2]
      _ ≤ 320 * l ^ 2 * T ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ ≤ T := ineqA T hT

theorem expo_ineq (σ : ℝ) (h1 : 13 / 18 ≤ σ) (h2 : σ ≤ 1) :
    1 + aE σ * (4 - 6 * σ) ≤ 18 / 5 * (1 - σ) := by
  unfold aE
  nlinarith [sq_nonneg (σ - 7 / 9)]

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

lemma norm_moll_le (X : ℕ) (σ : ℝ) (s : ℂ) (hs : σ ≤ s.re) :
    ‖∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)‖ ≤
      ∑ m ∈ Icc 1 X, (m : ℝ) ^ (-σ) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  rw [norm_mul]
  have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖(m : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-s).re := Complex.norm_natCast_cpow_of_pos (by omega) _
  rw [h2]
  calc _ ≤ 1 * (m : ℝ) ^ (-s).re := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (m : ℝ) ^ (-σ) := by
        rw [one_mul, Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)

theorem detect_core (ρ : ℂ) (σ : ℝ) (X x : ℕ) (hX : 1 ≤ X) (hXx : X ≤ x) (hβ : σ ≤ ρ.re) (E : ℝ)
    (hE : ‖∑ k ∈ Icc 1 x, (k : ℂ) ^ (-ρ)‖ ≤ E)
    (hsmall : (∑ m ∈ Icc 1 X, (m : ℝ) ^ (-σ)) * E ≤ 1 / 2) :
    1 / 2 ≤ ‖∑ n ∈ Ioc X (X * x), cf X x n * (n : ℂ) ^ (-ρ)‖ := by
  have hid := mollify_identity X x hX hXx ρ
  have hM := norm_moll_le X σ ρ hβ
  set P := ∑ n ∈ Ioc X (X * x), cf X x n * (n : ℂ) ^ (-ρ)
  have h1 : ‖1 + P‖ ≤ 1 / 2 := by
    rw [← hid, norm_mul]
    calc _ ≤ (∑ m ∈ Icc 1 X, (m : ℝ) ^ (-σ)) * E :=
          mul_le_mul hM hE (norm_nonneg _) (le_trans (norm_nonneg _) hM)
      _ ≤ 1 / 2 := hsmall
  have h2 : (1 : ℝ) ≤ ‖1 + P‖ + ‖P‖ := by
    calc (1 : ℝ) = ‖(1 + P) - P‖ := by simp
      _ ≤ ‖1 + P‖ + ‖P‖ := norm_sub_le _ _
  linarith

lemma sum_dyadic (f : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ Ioc 1 (2 ^ K), f n = ∑ k ∈ range K, ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih, Finset.sum_Ioc_consecutive _ Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))]

lemma cpow_split (n : ℕ) (hn : 1 ≤ n) (σ u t : ℝ) :
    (n : ℂ) ^ (-(((σ + u : ℝ) : ℂ) + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ph n t * (((n : ℝ) ^ (-u) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
    Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
  unfold ph
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
  ring

noncomputable def ac (X x n : ℕ) : ℂ := if n ∈ Ioc X (X * x) then cf X x n else 0

lemma norm_ac_le (X x n : ℕ) : ‖ac X x n‖ ≤ n.divisors.card := by
  unfold ac; split_ifs
  · exact cf_norm_le X x n
  · simp

theorem block_count : ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → ∀ X x N : ℕ, 1 ≤ N →
    ∀ {ι : Type} (R : Finset ι) (t u : ι → ℝ),
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) → ∀ T' : ℝ, 1 ≤ T' →
    (∀ r ∈ R, |t r| ≤ T') → (∀ r ∈ R, 0 ≤ u r ∧ u r ≤ 1) → ∀ V : ℝ, 0 < V →
    (∀ r ∈ R, V ≤ ‖∑ n ∈ Ioc N (2 * N),
        ac X x n * (n : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I))‖) →
    (R.card : ℝ) ≤ C * (1 + (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) ^ 2 * T' / V ^ 4) *
      ((2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) * N * Real.log (N + 2) / V ^ 2) := by
  obtain ⟨C, hC, hLV⟩ := large_values_count
  refine ⟨C, hC, fun σ hσ X x N hN ι R t u hsep T' hT' ht hu V hV hlarge => ?_⟩
  set b : ℕ → ℂ := fun n => ac X x n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) with hb
  have hu' : ∀ r ∈ R, 0 ≤ u r ∧ u r ≤ 1 := hu
  have hl' : ∀ r ∈ R, V ≤ ‖∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ)‖ := by
    intro r hr
    have := hlarge r hr
    have e : ∑ n ∈ Ioc N (2 * N), ac X x n * (n : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I)) =
        ∑ n ∈ Ioc N (2 * N), b n * ph n (t r) * (((n : ℝ) ^ (-u r) : ℝ) : ℂ) :=
      sum_congr rfl (fun n hn => by
        rw [cpow_split n (by have := (mem_Ioc.mp hn).1; omega) σ (u r) (t r)]
        simp only [hb]; ring)
    rwa [e] at this
  have h := hLV N hN R t u hsep T' hT' ht hu' b V hV hl'
  set G := ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 with hG
  set G' := 2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3 with hG'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hG0 : 0 ≤ G := sum_nonneg (fun _ _ => by positivity)
  have hGle : G ≤ G' := by
    have e1 : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 ≤ ((n.divisors.card : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * σ) := by
      intro n hn
      have hn1 : N < n := (mem_Ioc.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [hb, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ac_le X x n) 2) _ (by positivity)
        (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      have : (-σ) * ((2 : ℕ) : ℝ) = -2 * σ := by push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos hNpos (by exact_mod_cast hn1.le) (by linarith)
    have e2 : ∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2 ≤
        ∑ n ∈ Icc 1 (2 * N), ((n.divisors.card : ℝ)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (fun n hn => by
        have := mem_Ioc.mp hn; exact mem_Icc.mpr ⟨by omega, this.2⟩) (fun _ _ _ => by positivity)
    have e3 := sum_divisors_card_sq_le (2 * N)
    calc G ≤ ∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * σ) := sum_le_sum e1
      _ = (∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2) * (N : ℝ) ^ (-2 * σ) := by rw [sum_mul]
      _ ≤ ((2 * N : ℕ) * (1 + Real.log ((2 * N : ℕ) : ℝ)) ^ 3) * (N : ℝ) ^ (-2 * σ) :=
          mul_le_mul_of_nonneg_right (e2.trans e3) (by positivity)
      _ = G' := by
          rw [hG']; push_cast
          have : (N : ℝ) ^ (1 - 2 * σ) = N * (N : ℝ) ^ (-2 * σ) := by
            rw [show 1 - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add hNpos, Real.rpow_one]
          rw [this]; ring
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc (R.card : ℝ) ≤ C * (1 + G ^ 2 * T' / V ^ 4) * (G * N * Real.log (N + 2) / V ^ 2) := h
    _ ≤ C * (1 + G' ^ 2 * T' / V ^ 4) * (G' * N * Real.log (N + 2) / V ^ 2) := by
        have hG'0 : 0 ≤ G' := hG0.trans hGle
        gcongr

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.ZD

lemma rpow_block1 {σ T ℓ : ℝ} {N P : ℕ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hN : 1 ≤ N) (hNP : N ≤ P)
    (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ) (hP : (P : ℝ) ≤ 3200 * ℓ ^ 2 * T ^ (9 / 5 : ℝ)) :
    (N : ℝ) ^ (1 - 2 * σ) * N ≤ 3200 * ℓ ^ 2 * T ^ (18 / 5 * (1 - σ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_add_one hNpos.ne']
  have e0 : (0 : ℝ) ≤ 1 - 2 * σ + 1 := by linarith
  calc (N : ℝ) ^ (1 - 2 * σ + 1) ≤ (P : ℝ) ^ (1 - 2 * σ + 1) :=
        Real.rpow_le_rpow hNpos.le (by exact_mod_cast hNP) e0
    _ ≤ (3200 * ℓ ^ 2 * T ^ (9 / 5 : ℝ)) ^ (1 - 2 * σ + 1) :=
        Real.rpow_le_rpow (by positivity) hP e0
    _ = (3200 * ℓ ^ 2) ^ (1 - 2 * σ + 1) * T ^ (18 / 5 * (1 - σ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
        congr 2; ring
    _ ≤ (3200 * ℓ ^ 2) ^ (1 : ℝ) * T ^ (18 / 5 * (1 - σ)) := by
        gcongr
        · nlinarith
        · linarith
    _ = 3200 * ℓ ^ 2 * T ^ (18 / 5 * (1 - σ)) := by rw [Real.rpow_one]

lemma rpow_block2 {σ T : ℝ} {N X : ℕ} (hσ : 13 / 18 ≤ σ) (hσ1 : σ < 1) (hT : 1 ≤ T)
    (hX : T ^ aE σ ≤ 2 * (X : ℝ)) (hXN : X ≤ 2 * N) (hN : 1 ≤ N) :
    T * ((N : ℝ) ^ (1 - 2 * σ)) ^ 3 * N ≤ 16 * T ^ (18 / 5 * (1 - σ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < T := by linarith
  have e1 : ((N : ℝ) ^ (1 - 2 * σ)) ^ 3 * N = (N : ℝ) ^ (4 - 6 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add_one hNpos.ne']
    congr 1; push_cast; ring
  have hTa0 : 0 < T ^ aE σ / 4 := by positivity
  have hTaN : T ^ aE σ / 4 ≤ N := by
    have : (X : ℝ) ≤ 2 * N := by exact_mod_cast hXN
    linarith
  have e2 : (N : ℝ) ^ (4 - 6 * σ) ≤ (T ^ aE σ / 4) ^ (4 - 6 * σ) :=
    Real.rpow_le_rpow_of_nonpos hTa0 hTaN (by linarith)
  have e3 : (T ^ aE σ / 4) ^ (4 - 6 * σ) ≤ 16 * T ^ (aE σ * (4 - 6 * σ)) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hTpos.le]
    have h4 : (4 : ℝ) ^ (-2 : ℝ) ≤ (4 : ℝ) ^ (4 - 6 * σ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h16 : (4 : ℝ) ^ (-2 : ℝ) = 1 / 16 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h16] at h4
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ T ^ (aE σ * (4 - 6 * σ)) := by positivity
    nlinarith
  have e4 : T * T ^ (aE σ * (4 - 6 * σ)) ≤ T ^ (18 / 5 * (1 - σ)) := by
    rw [show T * T ^ (aE σ * (4 - 6 * σ)) = T ^ (1 + aE σ * (4 - 6 * σ)) by
      rw [Real.rpow_add hTpos, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hT (expo_ineq σ hσ hσ1.le)
  calc T * ((N : ℝ) ^ (1 - 2 * σ)) ^ 3 * N = T * (N : ℝ) ^ (4 - 6 * σ) := by rw [mul_assoc, e1]
    _ ≤ T * (16 * T ^ (aE σ * (4 - 6 * σ))) := mul_le_mul_of_nonneg_left (e2.trans e3) hTpos.le
    _ = 16 * (T * T ^ (aE σ * (4 - 6 * σ))) := by ring
    _ ≤ 16 * T ^ (18 / 5 * (1 - σ)) := by linarith

lemma final_arith {Cb g N T' lam lg K ℓ E : ℝ} (hCb : 0 ≤ Cb) (hg : 0 ≤ g) (hN : 0 ≤ N) (hT : 0 ≤ T')
    (hlam : 0 ≤ lam) (hlg : 0 ≤ lg) (hK1 : 1 ≤ K) (hE : 0 ≤ E) (hℓ : 1 ≤ ℓ)
    (hK : K ≤ 5 * ℓ) (hlam5 : lam ≤ 5 * ℓ) (hlg5 : lg ≤ 5 * ℓ)
    (hgN : g * N ≤ 3200 * ℓ ^ 2 * E) (hg3 : T' * g ^ 3 * N ≤ 16 * E) :
    Cb * (1 + (2 * g * lam ^ 3) ^ 2 * T' / (1 / (2 * K)) ^ 4) *
      ((2 * g * lam ^ 3) * N * lg / (1 / (2 * K)) ^ 2) ≤
      Cb * 8 * 5 ^ 6 * (3200 + 1024 * 5 ^ 10) * ℓ ^ 16 * E := by
  have hK0 : 0 < K := by linarith
  have e : Cb * (1 + (2 * g * lam ^ 3) ^ 2 * T' / (1 / (2 * K)) ^ 4) *
      ((2 * g * lam ^ 3) * N * lg / (1 / (2 * K)) ^ 2) =
      Cb * (8 * K ^ 2 * lam ^ 3 * lg) * (g * N + 64 * K ^ 4 * lam ^ 6 * (T' * g ^ 3 * N)) := by
    field_simp; ring
  rw [e]
  have hℓ0 : 0 ≤ ℓ := by linarith
  calc Cb * (8 * K ^ 2 * lam ^ 3 * lg) * (g * N + 64 * K ^ 4 * lam ^ 6 * (T' * g ^ 3 * N)) ≤
      Cb * (8 * (5 * ℓ) ^ 2 * (5 * ℓ) ^ 3 * (5 * ℓ)) *
        (3200 * ℓ ^ 2 * E + 64 * (5 * ℓ) ^ 4 * (5 * ℓ) ^ 6 * (16 * E)) := by
        gcongr
    _ ≤ Cb * (8 * (5 * ℓ) ^ 2 * (5 * ℓ) ^ 3 * (5 * ℓ)) *
        (3200 * ℓ ^ 10 * E + 64 * (5 * ℓ) ^ 4 * (5 * ℓ) ^ 6 * (16 * E)) := by
        gcongr
        all_goals norm_num
    _ = Cb * 8 * 5 ^ 6 * (3200 + 1024 * 5 ^ 10) * ℓ ^ 16 * E := by ring

theorem count_spaced : ∃ C : ℝ, 0 < C ∧ ∃ T1 : ℝ, 2 ≤ T1 ∧ ∀ σ : ℝ, 13 / 18 ≤ σ → σ < 1 →
    ∀ T' : ℝ, T1 ≤ T' → ∀ {ι : Type} (R : Finset ι) (t u : ι → ℝ),
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → 1 ≤ |t r - t s|) →
    (∀ r ∈ R, T' / 2 ≤ |t r| ∧ |t r| ≤ T') → (∀ r ∈ R, 0 ≤ u r ∧ σ + u r < 1) →
    (∀ r ∈ R, ∀ x : ℕ, 1 ≤ x →
      ‖∑ k ∈ Icc 1 x, (k : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I))‖ ≤
        (x : ℝ) ^ (1 - (σ + u r)) / |t r| + (x : ℝ) ^ (-(σ + u r)) / 2 +
          (1 + |t r|) * (x : ℝ) ^ (-(σ + u r)) / (σ + u r)) →
    (R.card : ℝ) ≤ C * T' ^ (18 / 5 * (1 - σ)) * (1 + Real.log T') ^ 17 := by
  obtain ⟨T1, hT1, hpar⟩ := params_spec
  obtain ⟨Cb, hCb, hblock⟩ := block_count
  set Cm : ℝ := Cb * 8 * 5 ^ 6 * (3200 + 1024 * 5 ^ 10) with hCm
  have hCm0 : 0 < Cm := by positivity
  refine ⟨5 * Cm, by positivity, T1, hT1, ?_⟩
  intro σ hσ hσ1 T' hT' ι R t u hsep ht hu hE
  obtain ⟨hX1, hXx, hTa, hXxb, hXx3, hx20, hx8, hS1⟩ := hpar σ T' hσ hσ1 hT'
  set X := Xp σ T' with hXdef
  set x := xp σ T' with hxdef
  set S := Sp σ T' with hSdef
  set ℓ := 1 + Real.log T' with hℓdef
  have hT'2 : 2 ≤ T' := hT1.trans hT'
  have hT'0 : 0 < T' := by linarith
  have hlogT : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ ℓ := by linarith
  set E := T' ^ (18 / 5 * (1 - σ)) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set K := Nat.log 2 (X * x) + 1 with hKdef
  have hx1 : 1 ≤ x := hX1.trans hXx
  have hXxpos : 1 ≤ X * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hSpos : 0 < S := by linarith

  have hdet : ∀ r ∈ R, 1 / 2 ≤ ‖∑ n ∈ Ioc X (X * x),
      cf X x n * (n : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I))‖ := by
    intro r hr
    obtain ⟨hu0, hu1⟩ := hu r hr
    obtain ⟨htl, htu⟩ := ht r hr
    have hre : (((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I).re = σ + u r := by simp
    refine detect_core _ σ X x hX1 hXx (by rw [hre]; linarith) _ (hE r hr x hx1) ?_
    set β := σ + u r
    set A := (x : ℝ) ^ (1 - σ)
    set B := (x : ℝ) ^ (-σ)
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have hAb : (x : ℝ) ^ (1 - β) ≤ A := Real.rpow_le_rpow_of_exponent_le hxr (by linarith)
    have hBb : (x : ℝ) ^ (-β) ≤ B := Real.rpow_le_rpow_of_exponent_le hxr (by linarith)
    have htpos : 0 < |t r| := by linarith
    have hβ : 1 / 2 ≤ β := by linarith
    have t1 : (x : ℝ) ^ (1 - β) / |t r| ≤ A / (T' / 2) :=
      div_le_div₀ hA0 hAb (by linarith) htl
    have t2 : (x : ℝ) ^ (-β) / 2 ≤ B / 2 := by linarith
    have t3 : (1 + |t r|) * (x : ℝ) ^ (-β) / β ≤ (2 * T') * B / (1 / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul (by linarith) hBb (by positivity) (by linarith))
        (by norm_num) hβ
    have hSB : S * B ≤ 1 / (20 * T') := by
      have hxs : 0 < (x : ℝ) ^ σ := by positivity
      have : B = 1 / (x : ℝ) ^ σ := by
        show (x : ℝ) ^ (-σ) = _
        rw [Real.rpow_neg (by positivity), one_div]
      rw [this, mul_one_div, div_le_div_iff₀ hxs (by positivity)]
      linarith
    have i1 : 2 * (S * A) / T' ≤ 1 / 4 := by rw [div_le_iff₀ hT'0]; linarith
    have i2 : S * B ≤ 1 / 40 := hSB.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have i3 : 4 * T' * (S * B) ≤ 1 / 5 := by
      have := mul_le_mul_of_nonneg_left hSB (show 0 ≤ 4 * T' by positivity)
      have e : 4 * T' * (1 / (20 * T')) = 1 / 5 := by field_simp; ring
      linarith
    calc S * ((x : ℝ) ^ (1 - β) / |t r| + (x : ℝ) ^ (-β) / 2 + (1 + |t r|) * (x : ℝ) ^ (-β) / β) ≤
        S * (A / (T' / 2) + B / 2 + (2 * T') * B / (1 / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hSpos.le
      _ = 2 * (S * A) / T' + (S * B) / 2 + 4 * T' * (S * B) := by field_simp; ring
      _ ≤ 1 / 2 := by linarith

  have hlt : X * x < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) _
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hdy : ∀ r ∈ R, ∃ k ∈ range K, 1 / (2 * (K : ℝ)) ≤ ‖∑ n ∈ Ioc (2 ^ k) (2 * 2 ^ k),
      ac X x n * (n : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I))‖ := by
    intro r hr
    set s : ℂ := ((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I
    have hmask : ∑ n ∈ Ioc X (X * x), cf X x n * (n : ℂ) ^ (-s) =
        ∑ n ∈ Ioc 1 (2 ^ K), ac X x n * (n : ℂ) ^ (-s) := by
      unfold ac
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      congr 1
      ext n; simp only [mem_filter, mem_Ioc]; omega
    have hsplit := sum_dyadic (fun n => ac X x n * (n : ℂ) ^ (-s)) K
    have h12 := hdet r hr
    rw [hmask, hsplit] at h12
    by_contra hcon
    push_neg at hcon
    have hle := norm_sum_le (range K)
      (fun k => ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), ac X x n * (n : ℂ) ^ (-s))
    have hlt2 : ∑ k ∈ range K, ‖∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), ac X x n * (n : ℂ) ^ (-s)‖ <
        ∑ k ∈ range K, 1 / (2 * (K : ℝ)) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      intro k hk
      have := hcon k hk
      rwa [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at this
    rw [sum_const, card_range, nsmul_eq_mul] at hlt2
    have : (K : ℝ) * (1 / (2 * (K : ℝ))) = 1 / 2 := by field_simp
    linarith
  choose! kr hkr hkv using hdy

  have hXxr : (1 : ℝ) ≤ ((X * x : ℕ) : ℝ) := by exact_mod_cast hXxpos
  have hlogXx : Real.log ((X * x : ℕ) : ℝ) ≤ 3 * Real.log T' := by
    have := Real.log_le_log (by linarith) hXx3
    rwa [Real.log_pow] at this
  have hlog2 := Real.log_two_gt_d9
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog3le : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hK5 : (K : ℝ) ≤ 5 * ℓ := by
    have hp := Nat.pow_log_le_self 2 (show X * x ≠ 0 by omega)
    have hp' : ((2 : ℝ)) ^ (Nat.log 2 (X * x)) ≤ ((X * x : ℕ) : ℝ) := by exact_mod_cast hp
    have := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at this
    have hm : (Nat.log 2 (X * x) : ℝ) * 0.6931471803 ≤ 3 * Real.log T' := by
      have h0 : (0 : ℝ) ≤ Nat.log 2 (X * x) := by positivity
      nlinarith
    rw [hKdef]; push_cast; nlinarith

  have hmaps : ∀ r ∈ R, kr r ∈ range K := hkr
  have hcard : (R.card : ℝ) = ∑ k ∈ range K, ((R.filter (fun r => kr r = k)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
  have hfib : ∀ k ∈ range K, ((R.filter (fun r => kr r = k)).card : ℝ) ≤ Cm * ℓ ^ 16 * E := by
    intro k hk
    set Rk := R.filter (fun r => kr r = k)
    set N : ℕ := 2 ^ k with hNdef
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have hNXx : N ≤ X * x :=
      (Nat.pow_le_pow_right (by norm_num) (by have := mem_range.mp hk; omega)).trans
        (Nat.pow_log_le_self 2 (show X * x ≠ 0 by omega))
    have hval : ∀ r ∈ Rk, 1 / (2 * (K : ℝ)) ≤ ‖∑ n ∈ Ioc N (2 * N),
        ac X x n * (n : ℂ) ^ (-(((σ + u r : ℝ) : ℂ) + (t r : ℂ) * I))‖ := by
      intro r hr
      have h := hkv r (mem_filter.mp hr).1
      rwa [(mem_filter.mp hr).2] at h
    rcases le_or_gt (2 * N) X with hsmall | hbig
    ·
      have hRk : Rk = ∅ := by
        by_contra hne
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h := hval r hr
        rw [sum_eq_zero (fun n hn => by
          have := mem_Ioc.mp hn
          unfold ac; rw [if_neg (by simp only [mem_Ioc]; omega)]; ring), norm_zero] at h
        have : 0 < 1 / (2 * (K : ℝ)) := by positivity
        linarith
      rw [hRk, card_empty, Nat.cast_zero]; positivity
    · have hsep' : ∀ r ∈ Rk, ∀ s ∈ Rk, r ≠ s → 1 ≤ |t r - t s| := fun r hr s hs =>
        hsep r (mem_filter.mp hr).1 s (mem_filter.mp hs).1
      have ht' : ∀ r ∈ Rk, |t r| ≤ T' := fun r hr => (ht r (mem_filter.mp hr).1).2
      have hu' : ∀ r ∈ Rk, 0 ≤ u r ∧ u r ≤ 1 := fun r hr => by
        have := hu r (mem_filter.mp hr).1; constructor <;> linarith
      have hb := hblock σ (by linarith) X x N hN1 Rk t u hsep' T' (by linarith) ht' hu'
        (1 / (2 * (K : ℝ))) (by positivity) hval
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hNXxr : (N : ℝ) ≤ ((X * x : ℕ) : ℝ) := by exact_mod_cast hNXx
      have hlam5 : 1 + Real.log (2 * N) ≤ 5 * ℓ := by
        have := Real.log_le_log (by positivity) (show (2 : ℝ) * N ≤ 2 * ((X * x : ℕ) : ℝ) by linarith)
        rw [Real.log_mul (x := 2) (y := ((X * x : ℕ) : ℝ)) (by norm_num) (by linarith)] at this
        linarith
      have hlg5 : Real.log (N + 2) ≤ 5 * ℓ := by
        have := Real.log_le_log (by positivity) (show (N : ℝ) + 2 ≤ 3 * ((X * x : ℕ) : ℝ) by linarith)
        rw [Real.log_mul (by norm_num) (by linarith)] at this
        linarith
      have hgN := rpow_block1 (σ := σ) (T := T') (ℓ := ℓ) (by linarith) hσ1.le hN1 hNXx
        (by linarith) hℓ1 hXxb
      have hg3 := rpow_block2 (σ := σ) (T := T') hσ hσ1 (by linarith) hTa hbig.le hN1
      have hfa := final_arith (Cb := Cb) (g := (N : ℝ) ^ (1 - 2 * σ)) (N := (N : ℝ)) (T' := T')
        (lam := 1 + Real.log (2 * N)) (lg := Real.log (N + 2)) (K := (K : ℝ)) (ℓ := ℓ) (E := E)
        hCb.le (by positivity) (by positivity) hT'0.le
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith)
        (Real.log_nonneg (by linarith)) hKr hE0 hℓ1 hK5 hlam5 hlg5 hgN hg3
      have e : Cb * (1 + (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) ^ 2 * T' /
          (1 / (2 * (K : ℝ))) ^ 4) * ((2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) * N *
          Real.log (N + 2) / (1 / (2 * (K : ℝ))) ^ 2) =
          Cb * (1 + (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) ^ 2 * T' /
          (1 / (2 * (K : ℝ))) ^ 4) * ((2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3) * N *
          Real.log (N + 2) / (1 / (2 * (K : ℝ))) ^ 2) := rfl
      calc ((R.filter (fun r => kr r = k)).card : ℝ) ≤ _ := hb
        _ ≤ Cm * ℓ ^ 16 * E := by rw [hCm]; exact hfa
  rw [hcard]
  calc ∑ k ∈ range K, ((R.filter (fun r => kr r = k)).card : ℝ) ≤ ∑ k ∈ range K, Cm * ℓ ^ 16 * E :=
        sum_le_sum hfib
    _ = K * (Cm * ℓ ^ 16 * E) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (5 * ℓ) * (Cm * ℓ ^ 16 * E) := mul_le_mul_of_nonneg_right hK5 (by positivity)
    _ = 5 * Cm * E * ℓ ^ 17 := by ring

end OMA.E1095.ZD
end

section

open MeasureTheory Set Complex

namespace OMA.E1095.ZD

theorem part_zeta_bound (ρ : ℂ) (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (x : ℕ) (hx : 1 ≤ x) :
    ‖∑ k ∈ Finset.Icc 1 x, (k : ℂ) ^ (-ρ)‖ ≤
      (x : ℝ) ^ (1 - ρ.re) / ‖1 - ρ‖ + (x : ℝ) ^ (-ρ.re) / 2 + ‖ρ‖ * (x : ℝ) ^ (-ρ.re) / ρ.re := by
  have hne : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hne0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have h0z := Zeta0EqZeta (N := x) hx h0 hne
  rw [hz] at h0z
  unfold riemannZeta0 at h0z
  set S := ∑ n ∈ Finset.range (x + 1), 1 / (n : ℂ) ^ ρ with hS
  set I0 := ∫ y in Ioi (x : ℝ), (⌊y⌋ + 1 / 2 - y) / (y : ℂ) ^ (ρ + 1) with hI0
  have hI : ‖I0‖ ≤ (x : ℝ) ^ (-ρ.re) / ρ.re := by
    have := ZetaBnd_aux1b x hx (σ := ρ.re) (t := ρ.im) h0
    rwa [Complex.re_add_im] at this
  have hSe : S = (x : ℂ) ^ (1 - ρ) / (1 - ρ) + (x : ℂ) ^ (-ρ) / 2 - ρ * I0 := by
    have : S + -(x : ℂ) ^ (1 - ρ) / (1 - ρ) + -(x : ℂ) ^ (-ρ) / 2 + ρ * I0 = 0 := by
      rw [← h0z]
    linear_combination this
  have hsum : ∑ k ∈ Finset.Icc 1 x, (k : ℂ) ^ (-ρ) = S := by
    rw [hS]
    have : Finset.range (x + 1) = insert 0 (Finset.Icc 1 x) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, Complex.zero_cpow hne0, div_zero, zero_add]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.cpow_neg, one_div]
  rw [hsum, hSe]
  have n1 : ‖(x : ℂ) ^ (1 - ρ)‖ = (x : ℝ) ^ (1 - ρ.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hx]; simp
  have n2 : ‖(x : ℂ) ^ (-ρ)‖ = (x : ℝ) ^ (-ρ.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hx]; simp
  calc _ ≤ ‖(x : ℂ) ^ (1 - ρ) / (1 - ρ) + (x : ℂ) ^ (-ρ) / 2‖ + ‖ρ * I0‖ := norm_sub_le _ _
    _ ≤ (‖(x : ℂ) ^ (1 - ρ) / (1 - ρ)‖ + ‖(x : ℂ) ^ (-ρ) / 2‖) + ‖ρ‖ * ‖I0‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ _ := by
        rw [norm_div, norm_div, n1, n2]
        have : ‖(2 : ℂ)‖ = 2 := by simp
        rw [this]
        have h3 : ‖ρ‖ * ‖I0‖ ≤ ‖ρ‖ * ((x : ℝ) ^ (-ρ.re) / ρ.re) := by gcongr
        have h4 : ‖ρ‖ * ((x : ℝ) ^ (-ρ.re) / ρ.re) = ‖ρ‖ * (x : ℝ) ^ (-ρ.re) / ρ.re := by ring
        linarith

end OMA.E1095.ZD
end

section

open Finset Complex

namespace OMA.E1095.H2

lemma sum_le_cover {α ι : Type*} (F : Finset α) (I : Finset ι) (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] (f : α → ℝ)
    (hf : ∀ a ∈ F, 0 ≤ f a) (hcov : ∀ a ∈ F, ∃ i ∈ I, P i a) :
    ∑ a ∈ F, f a ≤ ∑ i ∈ I, ∑ a ∈ F.filter (P i), f a := by
  have h : ∀ a ∈ F, f a ≤ ∑ i ∈ I, if P i a then f a else 0 := by
    intro a ha
    obtain ⟨i, hi, hP⟩ := hcov a ha
    calc f a = if P i a then f a else 0 := by rw [if_pos hP]
      _ ≤ ∑ j ∈ I, if P j a then f a else 0 :=
        single_le_sum (f := fun j => if P j a then f a else 0)
          (fun j _ => by split_ifs <;> [exact hf a ha; exact le_rfl]) hi
  calc ∑ a ∈ F, f a ≤ ∑ a ∈ F, ∑ i ∈ I, if P i a then f a else 0 := sum_le_sum h
    _ = ∑ i ∈ I, ∑ a ∈ F, if P i a then f a else 0 := sum_comm
    _ = _ := by simp_rw [sum_filter]

lemma mem_Zf_of {T : ℝ} {ρ : ℂ} (h : ρ ∈ zeroSet T) : ρ ∈ Zf T := by
  unfold Zf; rw [dif_pos (zeroSet_finite T)]; exact (Set.Finite.mem_toFinset _).mpr h

lemma Zf_sub {T T' : ℝ} {ρ : ℂ} (h : ρ ∈ Zf T) (h' : |ρ.im| ≤ T') : ρ ∈ Zf T' := by
  obtain ⟨h1, h2, h3, _⟩ := mem_zeroSet_of_mem_Zf h
  exact mem_Zf_of ⟨h1, h2, h3, h'⟩

lemma two_le_abs_sub_of_parity {k k' : ℤ} (h : Even k ↔ Even k') (hne : k ≠ k') : 2 ≤ |k - k'| := by
  have hev : Even (k - k') := by
    rcases Int.even_or_odd k with hk | hk
    · exact hk.sub (h.mp hk)
    · have hk' : Odd k' := Int.not_even_iff_odd.mp (fun e => (Int.not_even_iff_odd.mpr hk) (h.mpr e))
      exact hk.sub_odd hk'
  obtain ⟨a, ha⟩ := hev
  rcases le_or_gt k k' with hl | hl
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_pos (by omega)]; omega

lemma key_bounds (γ : ℝ) : ((⌈γ⌉ - 1 : ℤ) : ℝ) < γ ∧ γ ≤ ((⌈γ⌉ - 1 : ℤ) : ℝ) + 1 := by
  push_cast
  constructor
  · have := Int.ceil_lt_add_one γ; linarith
  · have := Int.le_ceil γ; linarith

theorem level_bound : ∃ C : ℝ, 0 < C ∧ ∃ T1 : ℝ, 2 ≤ T1 ∧ ∀ σ : ℝ, 13 / 18 ≤ σ → σ < 1 →
    ∀ T T' : ℝ, T1 ≤ T' →
    ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ T' / 2 < |ρ.im| ∧ |ρ.im| ≤ T'), (zmult ρ : ℝ) ≤
      C * T' ^ (18 / 5 * (1 - σ)) * (1 + Real.log T') ^ 18 := by
  obtain ⟨Cs, hCs, T1, hT1, hcs⟩ := OMA.E1095.ZD.count_spaced
  obtain ⟨A₀, hA₀, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨4 * Cs * A₀, by positivity, T1, hT1, ?_⟩
  intro σ hσ hσ1 T T' hT'
  have hT'2 : 2 ≤ T' := hT1.trans hT'
  have hlogT : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
  set ℓ := 1 + Real.log T' with hℓ
  set E := T' ^ (18 / 5 * (1 - σ)) with hE
  have hE0 : 0 ≤ E := by positivity
  set F := (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ T' / 2 < |ρ.im| ∧ |ρ.im| ≤ T') with hF
  set κ : ℂ → ℤ := fun ρ => ⌈ρ.im⌉ - 1 with hκ
  set keys := F.image κ with hkeys
  have hmapsto : ∀ ρ ∈ F, κ ρ ∈ keys := fun ρ hρ => mem_image_of_mem κ hρ
  rw [← sum_fiberwise_of_maps_to hmapsto]

  have hfib : ∀ k ∈ keys, ∑ ρ ∈ F.filter (fun ρ => κ ρ = k), (zmult ρ : ℝ) ≤ 2 * A₀ * ℓ := by
    intro k hk
    obtain ⟨ρ0, hρ0, hk0⟩ := mem_image.mp hk
    have hρ0' := (mem_filter.mp hρ0).2
    have kb := key_bounds ρ0.im
    have hkabs : |(k : ℝ)| ≤ T' + 1 := by
      rw [← hk0]; rw [abs_le] at *
      have := hρ0'.2.2
      constructor <;> linarith [kb.1, kb.2]
    have hsub : F.filter (fun ρ => κ ρ = k) ⊆ (Zf T').filter (fun ρ => ⌈ρ.im⌉ - 1 = k) := by
      intro ρ hρ
      obtain ⟨hρF, hκρ⟩ := mem_filter.mp hρ
      obtain ⟨hρZ, _, _, h3⟩ := mem_filter.mp hρF
      exact mem_filter.mpr ⟨Zf_sub hρZ h3, hκρ⟩
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      (f := fun ρ => (zmult ρ : ℝ))
    have h2 := fiber_le T' k
    have h3 := hA (k : ℝ)
    have h4 : Real.log (|(k : ℝ)| + 3) ≤ 2 * ℓ := by
      have := Real.log_le_log (by positivity) (show |(k : ℝ)| + 3 ≤ 3 * T' by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ A₀ * Real.log (|(k : ℝ)| + 3) := h3
      _ ≤ A₀ * (2 * ℓ) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = 2 * A₀ * ℓ := by ring

  have hpar : ∀ b : Bool, ((keys.filter (fun k => decide (Even k) = b)).card : ℝ) ≤
      Cs * E * ℓ ^ 17 := by
    intro b
    have hrep : ∀ k ∈ keys, ∃ ρ ∈ F, κ ρ = k := fun k hk => mem_image.mp hk
    choose! rep hrepF hrepκ using hrep
    set R := keys.filter (fun k => decide (Even k) = b)
    have hRk : ∀ k ∈ R, k ∈ keys := fun k hk => (mem_filter.mp hk).1
    have hmem : ∀ k ∈ R, rep k ∈ Zf T ∧ σ ≤ (rep k).re ∧ T' / 2 < |(rep k).im| ∧ |(rep k).im| ≤ T' :=
      fun k hk => by
        have := hrepF k (hRk k hk); rw [hF, mem_filter] at this; exact this
    refine hcs σ hσ hσ1 T' hT' R (fun k => (rep k).im) (fun k => (rep k).re - σ) ?_ ?_ ?_ ?_
    · intro k hk k' hk' hne
      have hkk := two_le_abs_sub_of_parity (k := k) (k' := k') (by
        have e1 := (mem_filter.mp hk).2; have e2 := (mem_filter.mp hk').2
        rw [← decide_eq_decide, e1, e2]) hne
      have b1 := key_bounds (rep k).im
      have b2 := key_bounds (rep k').im
      have q1 : κ (rep k) = k := hrepκ k (hRk k hk)
      have q2 : κ (rep k') = k' := hrepκ k' (hRk k' hk')
      simp only [hκ] at q1 q2
      rw [q1] at b1; rw [q2] at b2
      have hkk' : (2 : ℝ) ≤ |(k : ℝ) - k'| := by exact_mod_cast hkk
      rcases le_abs'.mp hkk' with h | h
      · rw [le_abs]; right; linarith [b1.1, b1.2, b2.1, b2.2]
      · rw [le_abs]; left; linarith [b1.1, b1.2, b2.1, b2.2]
    · intro k hk
      obtain ⟨_, _, h1, h2⟩ := hmem k hk
      exact ⟨h1.le, h2⟩
    · intro k hk
      obtain ⟨hZ, h1, _, _⟩ := hmem k hk
      obtain ⟨_, _, h3, _⟩ := mem_zeroSet_of_mem_Zf hZ
      exact ⟨by linarith, by linarith⟩
    · intro k hk x hx
      obtain ⟨hZ, _, h1, _⟩ := hmem k hk
      obtain ⟨hz, h0, h3, _⟩ := mem_zeroSet_of_mem_Zf hZ
      set ρ := rep k
      have e : (((σ + (ρ.re - σ) : ℝ) : ℂ) + (ρ.im : ℂ) * I) = ρ := by
        rw [add_sub_cancel]; exact Complex.re_add_im ρ
      rw [e, add_sub_cancel]
      have hpz := OMA.E1095.ZD.part_zeta_bound ρ hz h0 h3 x hx
      have hγ : 0 < |ρ.im| := by linarith
      have hn1 : |ρ.im| ≤ ‖1 - ρ‖ := by
        have := Complex.abs_im_le_norm (1 - ρ)
        simpa [abs_neg] using this
      have hn2 : ‖ρ‖ ≤ 1 + |ρ.im| := by
        have := Complex.norm_le_abs_re_add_abs_im ρ
        rw [abs_of_pos h0] at this; linarith
      refine hpz.trans ?_
      gcongr
  have hcardk : (keys.card : ℝ) ≤ 2 * (Cs * E * ℓ ^ 17) := by
    have := card_filter_add_card_filter_not (s := keys) (fun k => decide (Even k) = true)
    have h1 := hpar true
    have h2 := hpar false
    have e : keys.filter (fun k => ¬ decide (Even k) = true) = keys.filter (fun k => decide (Even k) = false) := by
      congr 1; ext k; simp
    rw [e] at this
    rw [← this]; push_cast; linarith
  calc ∑ k ∈ keys, ∑ ρ ∈ F.filter (fun ρ => κ ρ = k), (zmult ρ : ℝ) ≤ ∑ k ∈ keys, 2 * A₀ * ℓ :=
        sum_le_sum hfib
    _ = keys.card * (2 * A₀ * ℓ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Cs * E * ℓ ^ 17)) * (2 * A₀ * ℓ) :=
        mul_le_mul_of_nonneg_right hcardk (by positivity)
    _ = 4 * Cs * A₀ * E * ℓ ^ 18 := by ring

open Classical in
theorem pieceZD_proof : PieceZD := by
  obtain ⟨CL, hCL, T1, hT1, hlev⟩ := level_bound
  obtain ⟨CN, hCN⟩ := pieceNT_proof
  set C0 := |CN| * T1 * Real.log T1 with hC0
  have hlogT1 : 0 ≤ Real.log T1 := Real.log_nonneg (by linarith)
  have hC00 : 0 ≤ C0 := by positivity

  have hsmallZ : ∀ T σ : ℝ, ∀ Q : ℂ → Prop, (∀ ρ ∈ Zf T, Q ρ → |ρ.im| ≤ T1) →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ Q ρ), (zmult ρ : ℝ) ≤ C0 := by
    intro T σ Q hQ
    have hsub : (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ Q ρ) ⊆ Zf T1 := by
      intro ρ hρ
      obtain ⟨h1, _, h3⟩ := mem_filter.mp hρ
      exact Zf_sub h1 (hQ ρ h1 h3)
    calc _ ≤ ∑ ρ ∈ Zf T1, (zmult ρ : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ CN * T1 * Real.log T1 := hCN T1 hT1
      _ ≤ C0 := by
          rw [hC0]; apply mul_le_mul_of_nonneg_right _ hlogT1
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  set K : ℝ := |CN| * 2 ^ 19 + 7 * 3 ^ 18 * (C0 + CL) / Real.log 2 ^ 0 with hK
  refine ⟨18 / 5, 19, K, le_rfl, ?_⟩
  intro T hT σ hσ hσ1
  have hT0 : 0 < T := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hLT : 1 / 2 ≤ Real.log T := by
    have := Real.log_le_log (by norm_num) hT; linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hS0 : 0 ≤ ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hE1 : 1 ≤ T ^ (18 / 5 * (1 - σ)) := Real.one_le_rpow (by linarith) (by linarith)
  have hP19 : 0 ≤ Real.log T ^ 19 := by positivity
  have hKa : |CN| * 2 ^ 19 ≤ K := by
    rw [hK]; have : 0 ≤ 7 * 3 ^ 18 * (C0 + CL) / Real.log 2 ^ 0 := by positivity
    linarith
  have hKb : 7 * 3 ^ 18 * (C0 + CL) ≤ K := by
    rw [hK]; simp only [pow_zero, div_one]; have : 0 ≤ |CN| * 2 ^ 19 := by positivity
    linarith
  rcases le_or_gt σ (13 / 18) with hlow | hhigh
  ·
    have hsub : ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤ ∑ ρ ∈ Zf T, (zmult ρ : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hTE : T ≤ T ^ (18 / 5 * (1 - σ)) := by
      conv_lhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hlog : Real.log T ^ 1 ≤ 2 ^ 19 * Real.log T ^ 19 := pow_le_two_pow_mul hLT (by norm_num)
    rw [pow_one] at hlog
    calc _ ≤ ∑ ρ ∈ Zf T, (zmult ρ : ℝ) := hsub
      _ ≤ CN * T * Real.log T := hCN T hT
      _ ≤ |CN| * T * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ hL0
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le
      _ ≤ |CN| * T ^ (18 / 5 * (1 - σ)) * (2 ^ 19 * Real.log T ^ 19) := by gcongr
      _ = (|CN| * 2 ^ 19) * T ^ (18 / 5 * (1 - σ)) * Real.log T ^ 19 := by ring
      _ ≤ K * T ^ (18 / 5 * (1 - σ)) * Real.log T ^ 19 := by gcongr
  rcases eq_or_lt_of_le hσ1 with heq | hlt1
  ·
    have : (Zf T).filter (fun ρ => σ ≤ ρ.re) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro ρ hρ h
      obtain ⟨_, _, h3, _⟩ := mem_zeroSet_of_mem_Zf hρ
      linarith
    rw [this, sum_empty]; positivity

  set J := Nat.log 2 ⌈T⌉₊ + 1 with hJ
  have hJlt : T < 2 ^ J := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌈T⌉₊
    have h2 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h3 : ((⌈T⌉₊ : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  have hJ7 : ((J : ℝ) + 1) ≤ 7 * Real.log T := by
    have hc : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
      have := Nat.ceil_lt_add_one hT0.le; linarith
    have hp := Nat.pow_log_le_self 2 (show ⌈T⌉₊ ≠ 0 by positivity)
    have hp' : (2 : ℝ) ^ (Nat.log 2 ⌈T⌉₊) ≤ 2 * T := by
      have : ((2 ^ (Nat.log 2 ⌈T⌉₊) : ℕ) : ℝ) ≤ (⌈T⌉₊ : ℝ) := by exact_mod_cast hp
      push_cast at this; linarith
    have := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    have hm : (Nat.log 2 ⌈T⌉₊ : ℝ) * 0.6931471803 ≤ Real.log 2 + Real.log T := by
      have h0 : (0 : ℝ) ≤ Nat.log 2 ⌈T⌉₊ := by positivity
      nlinarith
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hLT2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hm2 : (Nat.log 2 ⌈T⌉₊ : ℝ) ≤ 1.45 * (1 + Real.log T) := by nlinarith
    rw [hJ]; push_cast
    linarith
  set P : ℕ → ℂ → Prop := fun j ρ => |ρ.im| ≤ T / 2 ^ j ∧ (j = J ∨ T / 2 ^ j / 2 < |ρ.im|) with hP
  set F := (Zf T).filter (fun ρ => σ ≤ ρ.re) with hF
  have hcov : ∀ ρ ∈ F, ∃ j ∈ range (J + 1), P j ρ := by
    intro ρ hρ
    obtain ⟨hZ, _⟩ := mem_filter.mp hρ
    obtain ⟨_, _, _, hγ⟩ := mem_zeroSet_of_mem_Zf hZ
    by_cases hlow : |ρ.im| ≤ T / 2 ^ J
    · exact ⟨J, mem_range.mpr (by omega), hlow, Or.inl rfl⟩
    · push_neg at hlow
      have hex : ∃ j, T / 2 ^ (j + 1) < |ρ.im| := ⟨J - 1, by
        rw [show J - 1 + 1 = J by omega]; exact hlow⟩
      classical
      set j0 := Nat.find hex
      have hj0 : T / 2 ^ (j0 + 1) < |ρ.im| := Nat.find_spec hex
      have hj0le : j0 ≤ J - 1 := Nat.find_min' hex (by rw [show J - 1 + 1 = J by omega]; exact hlow)
      refine ⟨j0, mem_range.mpr (by omega), ?_, Or.inr ?_⟩
      · rcases Nat.eq_zero_or_pos j0 with h0 | hpos
        · rw [h0, pow_zero, div_one]; exact hγ
        · have hmin := Nat.find_min hex (show j0 - 1 < j0 by omega)
          push_neg at hmin
          rwa [show j0 - 1 + 1 = j0 by omega] at hmin
      · rwa [pow_succ, ← div_div] at hj0
  have hmain := sum_le_cover F (range (J + 1)) P (fun ρ => (zmult ρ : ℝ)) (fun _ _ => by positivity) hcov
  set E := T ^ (18 / 5 * (1 - σ)) with hEdef
  have hclass : ∀ j ∈ range (J + 1), ∑ ρ ∈ F.filter (P j), (zmult ρ : ℝ) ≤
      (C0 + CL) * E * (1 + Real.log T) ^ 18 := by
    intro j _
    have hE0 : 0 ≤ E := by positivity
    have hlg : 1 ≤ (1 + Real.log T) ^ 18 := one_le_pow₀ (by linarith)
    set T' := T / 2 ^ j with hT'
    have hT'pos : 0 < T' := by positivity
    have hT'le : T' ≤ T := div_le_self hT0.le (one_le_pow₀ (by norm_num))
    rcases lt_or_ge T' T1 with hsm | hbg
    · have h := hsmallZ T σ (P j) (fun ρ _ hp => le_trans hp.1 hsm.le)
      have e : F.filter (P j) = (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ P j ρ) := by
        rw [hF, filter_filter]
      have h' : ∑ ρ ∈ F.filter (P j), (zmult ρ : ℝ) ≤ C0 := by rw [e]; convert h using 2; ext ρ; simp only [mem_filter]
      calc _ ≤ C0 := h'
        _ ≤ C0 * E * (1 + Real.log T) ^ 18 := by
            rw [mul_assoc]; exact le_mul_of_one_le_right hC00 (one_le_mul_of_one_le_of_one_le hE1 hlg)
        _ ≤ (C0 + CL) * E * (1 + Real.log T) ^ 18 := by gcongr; linarith
    · have hjJ : j ≠ J := by
        intro hj
        have : T' < 1 := by
          rw [hT', hj, div_lt_one (by positivity)]; exact hJlt
        linarith
      have hsub : F.filter (P j) ⊆
          (Zf T).filter (fun ρ => σ ≤ ρ.re ∧ T' / 2 < |ρ.im| ∧ |ρ.im| ≤ T') := by
        intro ρ hρ
        obtain ⟨hρF, h1, h2⟩ := mem_filter.mp hρ
        obtain ⟨hZ, hre⟩ := mem_filter.mp hρF
        exact mem_filter.mpr ⟨hZ, hre, h2.resolve_left hjJ, h1⟩
      have h := hlev σ (by linarith) hlt1 T T' hbg
      have hT'1 : 1 ≤ T' := by linarith
      have hpow : T' ^ (18 / 5 * (1 - σ)) ≤ E :=
        Real.rpow_le_rpow hT'pos.le hT'le (by linarith)
      have hlog' : (1 + Real.log T') ^ 18 ≤ (1 + Real.log T) ^ 18 := by
        have := Real.log_le_log hT'pos hT'le
        have : 0 ≤ Real.log T' := Real.log_nonneg hT'1
        gcongr
      calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ CL * T' ^ (18 / 5 * (1 - σ)) * (1 + Real.log T') ^ 18 := h
        _ ≤ CL * E * (1 + Real.log T) ^ 18 := by gcongr
        _ ≤ (C0 + CL) * E * (1 + Real.log T) ^ 18 := by gcongr; linarith
  have hl3 : (1 + Real.log T) ^ 18 ≤ (3 * Real.log T) ^ 18 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  calc ∑ ρ ∈ F, (zmult ρ : ℝ) ≤ ∑ j ∈ range (J + 1), ∑ ρ ∈ F.filter (P j), (zmult ρ : ℝ) := hmain
    _ ≤ ∑ j ∈ range (J + 1), (C0 + CL) * E * (1 + Real.log T) ^ 18 := sum_le_sum hclass
    _ = ((J : ℝ) + 1) * ((C0 + CL) * E * (1 + Real.log T) ^ 18) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (7 * Real.log T) * ((C0 + CL) * E * (3 * Real.log T) ^ 18) := by
        have : 0 ≤ C0 + CL := by linarith
        gcongr
    _ = (7 * 3 ^ 18 * (C0 + CL)) * E * Real.log T ^ 19 := by ring
    _ ≤ K * E * Real.log T ^ 19 := by gcongr

end OMA.E1095.H2
end

open DirichletCharacter in
theorem w4e_prod_ne_zero (q : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [Complex.norm_natCast_cpow_of_pos hpp.pos] at h2
  simp only [Complex.neg_re, norm_one] at h2
  have : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  linarith

theorem w4e_prod_analytic (q : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) s := by
  have : Differentiable ℂ (fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) := by
    apply Differentiable.fun_finsetProd
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    exact (differentiable_const _).sub (differentiable_id.neg.const_cpow (Or.inl hp0))
  exact this.analyticAt s

theorem w4e_order_eq (q : ℕ) [NeZero q] (ρ : ℂ) (hρ : ρ ≠ 1) (h0 : 0 < ρ.re) :
    analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ = analyticOrderAt riemannZeta ρ := by
  have hev : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[nhds ρ]
      (fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta := by
    have : {s : ℂ | s ≠ 1} ∈ nhds ρ := isOpen_ne.mem_nhds hρ
    filter_upwards [this] with s hs
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs
  rw [analyticOrderAt_congr hev]
  have hz : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    exact hd.analyticAt (isOpen_ne.mem_nhds hρ)
  rw [analyticOrderAt_mul (w4e_prod_analytic q ρ) hz]
  have : analyticOrderAt (fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ρ = 0 :=
    (w4e_prod_analytic q ρ).analyticOrderAt_eq_zero.mpr (w4e_prod_ne_zero q ρ h0)
  rw [this, zero_add]

theorem w4e_order_one (q : ℕ) [NeZero q] :
    analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction 1 = 0 := by
  apply analyticOrderAt_of_not_analyticAt
  intro h
  have hc := h.continuousAt
  have h1 : Filter.Tendsto (fun s : ℂ => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s)
      (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have : Filter.Tendsto (fun s : ℂ => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s)
        (nhds 1) (nhds ((1 - 1) * (1 : DirichletCharacter ℂ q).LFunction 1)) :=
      (continuous_id.sub continuous_const).continuousAt.mul hc
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := DirichletCharacter.LFunctionTrivChar_residue_one (N := q)
  have h3 := tendsto_nhds_unique h2 h1
  rw [Finset.prod_eq_zero_iff] at h3
  obtain ⟨p, hp, h4⟩ := h3
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : (p : ℂ)⁻¹ = 1 := by linear_combination -h4
  have h5 : (p : ℂ) = 1 := by
    have := congrArg (fun x => x⁻¹) this
    simpa using this
  have : p = 1 := by exact_mod_cast h5
  exact hpp.one_lt.ne' this

theorem W4E_principal : ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : Finset ℂ, (∀ ρ ∈ S, (1 : DirichletCharacter ℂ q).LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ ρ ∈ S, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D := by
  obtain ⟨A, B, C0, hA, h⟩ := OMA.E1095.H2.pieceZD_proof
  refine ⟨|C0| + 1, (B : ℝ), by positivity, ?_⟩
  intro q _ T σ hT hσ S hS
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : (0 : ℝ) < T := by linarith
  have hX : 2 ≤ (q : ℝ) * T := by nlinarith
  have hlog : 0 < Real.log ((q : ℝ) * T) := Real.log_pos (by linarith)
  have hRpos : 0 ≤ (|C0| + 1) * ((q : ℝ) * T) ^ (6 * (1 - σ)) *
      Real.log ((q : ℝ) * T) ^ (B : ℝ) := by positivity

  have key : ∀ ρ ∈ S, ρ ≠ 1 → ρ ∈ OMA.E1095.H2.zeroSet T ∧
      analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ = analyticOrderAt riemannZeta ρ := by
    intro ρ hρS hρ1
    obtain ⟨hL, hre, him⟩ := hS ρ hρS
    have h0 : 0 < ρ.re := by linarith
    have hprod := w4e_prod_ne_zero q ρ h0
    have hz : riemannZeta ρ = 0 := by
      have e : (1 : DirichletCharacter ℂ q).LFunction ρ = _ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hρ1
      rw [e] at hL
      exact (mul_eq_zero.mp hL).resolve_left hprod
    have h1 : ρ.re < 1 := by
      by_contra hc
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hz
    exact ⟨⟨hz, h0, h1, him⟩, w4e_order_eq q ρ hρ1 h0⟩
  by_cases hσ1 : σ ≤ 1
  · have hsub : ∑ ρ ∈ S, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) ≤
        ∑ ρ ∈ (OMA.E1095.H2.Zf T).filter (fun ρ => σ ≤ ρ.re),
          ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) := by
      rw [← Finset.sum_filter_ne_zero]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρS, hne⟩ := hρ
        have hρ1 : ρ ≠ 1 := by
          rintro rfl
          apply hne
          rw [w4e_order_one]; simp
        obtain ⟨hzs, _⟩ := key ρ hρS hρ1
        rw [Finset.mem_filter]
        refine ⟨?_, (hS ρ hρS).2.1⟩
        unfold OMA.E1095.H2.Zf
        rw [dif_pos (OMA.E1095.H2.zeroSet_finite T)]
        exact (Set.Finite.mem_toFinset _).mpr hzs
      · intro _ _ _
        positivity
    have heq : ∑ ρ ∈ (OMA.E1095.H2.Zf T).filter (fun ρ => σ ≤ ρ.re),
          ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) =
        ∑ ρ ∈ (OMA.E1095.H2.Zf T).filter (fun ρ => σ ≤ ρ.re), (OMA.E1095.H2.zmult ρ : ℝ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hzs := OMA.E1095.H2.mem_zeroSet_of_mem_Zf hρ.1
      have hρ1 : ρ ≠ 1 := by
        rintro rfl
        have := hzs.2.2.1
        simp at this
      have hord : analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ =
          analyticOrderAt riemannZeta ρ := w4e_order_eq q ρ hρ1 hzs.2.1
      unfold OMA.E1095.H2.zmult
      rw [hord]
    have hzd := h T hT σ hσ hσ1
    have h6 : T ^ (A * (1 - σ)) ≤ ((q : ℝ) * T) ^ (6 * (1 - σ)) := by
      have hs0 : 0 ≤ 1 - σ := by linarith
      calc T ^ (A * (1 - σ)) ≤ T ^ (6 * (1 - σ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        _ ≤ ((q : ℝ) * T) ^ (6 * (1 - σ)) :=
            Real.rpow_le_rpow hT0.le (by nlinarith) (by positivity)
    have hlogle : Real.log T ≤ Real.log ((q : ℝ) * T) := Real.log_le_log hT0 (by nlinarith)
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hlogpow : Real.log T ^ B ≤ Real.log ((q : ℝ) * T) ^ (B : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hlogT.le hlogle B
    have hTpos : 0 ≤ T ^ (A * (1 - σ)) := by positivity
    calc _ ≤ _ := hsub
      _ = _ := heq
      _ ≤ C0 * T ^ (A * (1 - σ)) * Real.log T ^ B := hzd
      _ ≤ |C0| * T ^ (A * (1 - σ)) * Real.log T ^ B := by
          gcongr; exact le_abs_self _
      _ ≤ (|C0| + 1) * T ^ (A * (1 - σ)) * Real.log T ^ B := by
          gcongr; linarith
      _ ≤ (|C0| + 1) * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ (B : ℝ) := by
          gcongr
  · push Not at hσ1
    have : ∑ ρ ∈ S, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρS
      by_cases hρ1 : ρ = 1
      · subst hρ1; rw [w4e_order_one]; simp
      · exfalso
        obtain ⟨hzs, _⟩ := key ρ hρS hρ1
        have := hzs.2.2.1
        have := (hS ρ hρS).2.1
        linarith
    rw [this]; exact hRpos
end

section
open Finset Complex


namespace W4C

noncomputable def ph (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(((t * Real.log n : ℝ)) : ℂ) * Complex.I)

lemma norm_ph (n : ℕ) (t : ℝ) : ‖ph n t‖ = 1 := by
  unfold ph
  rw [show -(((t * Real.log n : ℝ)) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma cpow_ph (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : (n : ℂ) ^ (-((t : ℂ) * Complex.I)) = ph n t := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega))]
  unfold ph
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
  push_cast
  ring

lemma ph_hasDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ph n s) ((-(Real.log n : ℂ) * Complex.I) * ph n t) t := by
  have e : (fun s : ℝ => ph n s) = fun s : ℝ => Complex.exp ((s : ℂ) * (-(Real.log n : ℂ) * Complex.I)) := by
    funext s; unfold ph; congr 1; push_cast; ring
  rw [e]
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (-(Real.log n : ℂ) * Complex.I)) (-(Real.log n : ℂ) * Complex.I) t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const (-(Real.log n : ℂ) * Complex.I)
  have := h1.cexp
  convert this using 1
  unfold ph; push_cast; ring_nf

lemma ph_cont (n : ℕ) : Continuous (fun s : ℝ => ph n s) := by
  unfold ph; fun_prop

lemma sobolev (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (γ : ℝ) :
    ‖f γ‖ ^ 2 ≤ 2 * ∫ t in γ..γ + 1, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hg : ∀ t, HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * inner ℝ (f t) (f' t)) t :=
    fun t => (hf t).norm_sq
  have hH : Continuous fun t => ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 := by fun_prop
  set K := ∫ t in γ..γ + 1, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) with hK
  have hpt : ∀ t ∈ Set.Icc γ (γ + 1), ‖f γ‖ ^ 2 ≤ ‖f t‖ ^ 2 + K := by
    intro t ht
    have hg' : Continuous fun t => 2 * inner ℝ (f t) (f' t) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := γ) (b := t)
      (fun x _ => hg x) (hg'.intervalIntegrable _ _)
    have h1 : ∫ x in γ..t, (-(‖f x‖ ^ 2 + ‖f' x‖ ^ 2)) ≤ ∫ x in γ..t, 2 * inner ℝ (f x) (f' x) := by
      apply intervalIntegral.integral_mono_on ht.1
      · exact (hH.neg).intervalIntegrable _ _
      · exact hg'.intervalIntegrable _ _
      · intro x _
        have h2 : |inner ℝ (f x) (f' x)| ≤ ‖f x‖ * ‖f' x‖ := abs_real_inner_le_norm _ _
        have := abs_le.mp h2
        nlinarith [sq_nonneg (‖f x‖ - ‖f' x‖), sq_nonneg (‖f x‖ + ‖f' x‖)]
    have h3 : ∫ x in γ..t, (‖f x‖ ^ 2 + ‖f' x‖ ^ 2) ≤ K := by
      rw [hK]
      apply intervalIntegral.integral_mono_interval (le_refl γ) ht.1 ht.2
      · exact Filter.Eventually.of_forall fun x => by positivity
      · exact hH.intervalIntegrable _ _
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have hI : ∫ t in γ..γ + 1, ‖f γ‖ ^ 2 ≤ ∫ t in γ..γ + 1, (‖f t‖ ^ 2 + K) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun t => ‖f t‖ ^ 2 + K).intervalIntegrable _ _
    · exact hpt
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous fun t => ‖f t‖ ^ 2).intervalIntegrable _ _)
    intervalIntegrable_const] at hI
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hI
  have h4 : ∫ t in γ..γ + 1, ‖f t‖ ^ 2 ≤ K := by
    rw [hK]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (by fun_prop : Continuous fun t => ‖f t‖ ^ 2).intervalIntegrable _ _
    · exact hH.intervalIntegrable _ _
    · intro x _; nlinarith [sq_nonneg ‖f' x‖]
  linarith

lemma overlap (S : Finset ℂ) (m : ℂ → ℝ) (T c : ℝ) (hT0 : 0 ≤ T) (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hγ : ∀ ρ ∈ S, |ρ.im| ≤ T)
    (hc : ∀ t : ℝ, ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ t ∧ t ≤ ρ.im + 1), m ρ ≤ c)
    (h : ℝ → ℝ) (hcont : Continuous h) (hnn : ∀ t, 0 ≤ h t) :
    ∑ ρ ∈ S, m ρ * ∫ t in ρ.im..ρ.im + 1, h t ≤ c * ∫ t in (-T)..(T + 1), h t := by
  have hint : ∀ a : ℝ, ∫ t in a..a + 1, h t = ∫ t, (Set.Icc a (a + 1)).indicator h t := by
    intro a
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_indicator measurableSet_Icc]
  have hii : ∀ a : ℝ, MeasureTheory.Integrable ((Set.Icc a (a + 1)).indicator h) := fun a =>
    (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have e1 : ∑ ρ ∈ S, m ρ * ∫ t in ρ.im..ρ.im + 1, h t =
      ∫ t, ∑ ρ ∈ S, m ρ * (Set.Icc ρ.im (ρ.im + 1)).indicator h t := by
    rw [MeasureTheory.integral_finset_sum _ (fun ρ _ => (hii ρ.im).const_mul (m ρ))]
    refine sum_congr rfl fun ρ _ => ?_
    rw [MeasureTheory.integral_const_mul, hint]
  have hii2 : MeasureTheory.Integrable ((Set.Icc (-T) (T + 1)).indicator (fun t => c * h t)) :=
    ((hcont.const_smul c).integrableOn_Icc).integrable_indicator measurableSet_Icc
  rw [e1]
  have e2 : c * ∫ t in (-T)..(T + 1), h t = ∫ t, (Set.Icc (-T) (T + 1)).indicator (fun t => c * h t) t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul]
  rw [e2]
  apply MeasureTheory.integral_mono
  · exact MeasureTheory.integrable_finset_sum _ fun ρ _ => (hii ρ.im).const_mul (m ρ)
  · exact hii2
  · intro t
    simp only
    by_cases ht : t ∈ Set.Icc (-T) (T + 1)
    · rw [Set.indicator_of_mem ht]
      have : ∑ ρ ∈ S, m ρ * (Set.Icc ρ.im (ρ.im + 1)).indicator h t =
          (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ t ∧ t ≤ ρ.im + 1), m ρ) * h t := by
        rw [sum_mul, sum_filter]
        refine sum_congr rfl fun ρ _ => ?_
        by_cases hρ : ρ.im ≤ t ∧ t ≤ ρ.im + 1
        · rw [Set.indicator_of_mem (Set.mem_Icc.mpr hρ), if_pos hρ]
        · rw [Set.indicator_of_notMem (fun hh => hρ (Set.mem_Icc.mp hh)), if_neg hρ]; simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (hc t) (hnn t)
    · rw [Set.indicator_of_notMem ht]
      apply le_of_eq
      apply sum_eq_zero
      intro ρ hρ
      rw [Set.indicator_of_notMem, mul_zero]
      intro hh
      have h1 := Set.mem_Icc.mp hh
      have h2 := abs_le.mp (hγ ρ hρ)
      exact ht (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)

noncomputable def Fp (b : ℕ → ℂ) (I : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ I, b n * ph n t

noncomputable def dcoef (b : ℕ → ℂ) (n : ℕ) : ℂ := b n * (-(Real.log n : ℂ) * Complex.I)

lemma Fp_hasDeriv (b : ℕ → ℂ) (I : Finset ℕ) (t : ℝ) :
    HasDerivAt (fun s => Fp b I s) (Fp (dcoef b) I t) t := by
  unfold Fp
  have := HasDerivAt.fun_sum (𝕜 := ℝ) (u := I) (A := fun (n : ℕ) (s : ℝ) => b n * ph n s)
    (A' := fun (n : ℕ) => b n * ((-(Real.log n : ℂ) * Complex.I) * ph n t)) (x := t)
    (fun n _ => (ph_hasDeriv n t).const_mul (b n))
  refine this.congr_deriv (sum_congr rfl fun n _ => ?_)
  unfold dcoef; ring

lemma Fp_cont (b : ℕ → ℂ) (I : Finset ℕ) : Continuous (fun s => Fp b I s) := by
  unfold Fp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (ph_cont n)

lemma norm_dcoef (b : ℕ → ℂ) (n : ℕ) : ‖dcoef b n‖ = ‖b n‖ * |Real.log n| := by
  unfold dcoef
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma sum_dcoef_le (a : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc N (2 * N), ‖dcoef a n‖ ^ 2 ≤ Real.log (2 * N) ^ 2 * ∑ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hl : Real.log n ≤ Real.log (2 * N) :=
    Real.log_le_log (by linarith) (by exact_mod_cast h2)
  rw [norm_dcoef, abs_of_nonneg hl0, mul_pow]
  have : Real.log n ^ 2 ≤ Real.log (2 * N) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  nlinarith [sq_nonneg ‖a n‖]

lemma Fp_eq_cpow (a : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 1 ≤ N)
    (t : ℝ) :
    Fp (fun n => a n * χ (n : ZMod q)) (Ioc N (2 * N)) t =
      ∑ n ∈ Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I)) := by
  unfold Fp
  refine sum_congr rfl fun n hn => ?_
  rw [cpow_ph n (by have := (mem_Ioc.mp hn).1; omega)]

lemma Qbound (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hA : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (CD : ℝ) (hCD : 0 < CD)
    (hD : ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ), 1 ≤ N → 0 ≤ T →
      ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
        ‖∑ n ∈ Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) * ∑ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2)
    (q : ℕ) [NeZero q] (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ)
    (Sd : DirichletCharacter ℂ q → Finset ℂ)
    (hS : ∀ χ, ∀ ρ ∈ Sd χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ T) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ,
      ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) *
        ‖Fp (fun n => a n * χ (n : ZMod q)) (Ioc N (2 * N)) ρ.im‖ ^ 2 ≤
    2 * (C₁ * Real.log ((q : ℝ) * (T + 3)) + C₁) *
      (CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) * (1 + Real.log (2 * N) ^ 2) *
        ∑ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2) := by
  set I := Ioc N (2 * N) with hI
  set Cov : ℝ := C₁ * Real.log ((q : ℝ) * (T + 3)) + C₁ with hCov
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq : 0 ≤ Real.log ((q : ℝ) * (T + 3)) :=
    Real.log_nonneg (by nlinarith)
  have hCov0 : 0 ≤ Cov := by positivity
  set f : DirichletCharacter ℂ q → ℝ → ℂ := fun χ => Fp (fun n => a n * χ (n : ZMod q)) I with hf
  set f' : DirichletCharacter ℂ q → ℝ → ℂ :=
    fun χ => Fp (dcoef (fun n => a n * χ (n : ZMod q))) I with hf'
  set h : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t => ‖f χ t‖ ^ 2 + ‖f' χ t‖ ^ 2 with hh
  have hcont : ∀ χ, Continuous (h χ) := fun χ => by
    simp only [hh, hf, hf']
    have := Fp_cont (fun n => a n * χ (n : ZMod q)) I
    have := Fp_cont (dcoef (fun n => a n * χ (n : ZMod q))) I
    fun_prop
  have hnn : ∀ χ t, 0 ≤ h χ t := fun χ t => by simp only [hh]; positivity

  have hper : ∀ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Sd χ,
      ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖f χ ρ.im‖ ^ 2 ≤
        2 * Cov * ∫ t in (-(T + 1))..(T + 1), h χ t := by
    intro χ
    have hs : ∀ ρ ∈ Sd χ, ‖f χ ρ.im‖ ^ 2 ≤ 2 * ∫ t in ρ.im..ρ.im + 1, h χ t := fun ρ _ =>
      sobolev (f χ) (f' χ) (fun t => Fp_hasDeriv _ I t) (Fp_cont _ I) ρ.im
    calc ∑ ρ ∈ Sd χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖f χ ρ.im‖ ^ 2
        ≤ ∑ ρ ∈ Sd χ, 2 * (((analyticOrderAt χ.LFunction ρ).toNat : ℝ) *
            ∫ t in ρ.im..ρ.im + 1, h χ t) := by
          refine sum_le_sum fun ρ hρ => ?_
          have := mul_le_mul_of_nonneg_left (hs ρ hρ) (Nat.cast_nonneg (α := ℝ)
            (analyticOrderAt χ.LFunction ρ).toNat)
          linarith
      _ = 2 * ∑ ρ ∈ Sd χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) *
            ∫ t in ρ.im..ρ.im + 1, h χ t := by rw [mul_sum]
      _ ≤ 2 * (Cov * ∫ t in (-T)..(T + 1), h χ t) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine overlap (Sd χ) (fun ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ)) T Cov hT
            (fun _ _ => Nat.cast_nonneg _) (fun ρ hρ => (hS χ ρ hρ).2.2) ?_ (h χ) (hcont χ) (hnn χ)
          intro t
          set S' := (Sd χ).filter (fun ρ => ρ.im ≤ t ∧ t ≤ ρ.im + 1) with hS'
          by_cases hne : S'.Nonempty
          · obtain ⟨ρ0, hρ0⟩ := hne
            rw [hS', mem_filter] at hρ0
            have hab := abs_le.mp (hS χ ρ0 hρ0.1).2.2
            have htT : |t| ≤ T + 1 := abs_le.mpr ⟨by linarith [hρ0.2.1, hρ0.2.2], by linarith [hρ0.2.1, hρ0.2.2]⟩
            have := hA q χ t S' (fun ρ hρ => by
              rw [hS', mem_filter] at hρ
              exact ⟨(hS χ ρ hρ.1).1, (hS χ ρ hρ.1).2.1, abs_le.mpr ⟨by linarith [hρ.2.1, hρ.2.2], by linarith [hρ.2.1, hρ.2.2]⟩⟩)
            refine this.trans ?_
            have hl : Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log ((q : ℝ) * (T + 3)) :=
              Real.log_le_log (by positivity) (by nlinarith)
            rw [hCov]; nlinarith [mul_le_mul_of_nonneg_left hl hC₁.le]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact hCov0
      _ = 2 * Cov * ∫ t in (-T)..(T + 1), h χ t := by ring
      _ ≤ 2 * Cov * ∫ t in (-(T + 1))..(T + 1), h χ t := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
          · exact Filter.Eventually.of_forall (hnn χ)
          · exact (hcont χ).intervalIntegrable _ _

  have hint : ∀ χ : DirichletCharacter ℂ q, ∀ g : ℝ → ℂ, Continuous g →
      IntervalIntegrable (fun t => ‖g t‖ ^ 2) MeasureTheory.volume (-(T + 1)) (T + 1) :=
    fun χ g hg => (by fun_prop : Continuous fun t => ‖g t‖ ^ 2).intervalIntegrable _ _
  have hZ : 0 ≤ (N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1) := by
    have : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                          linarith)
    positivity
  have hD1 : ∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1), ‖f χ t‖ ^ 2 ≤
      CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have := hD q N (T + 1) a hN (by linarith)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun χ _ => ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]
    rw [Fp_eq_cpow a q χ N hN t]
  have hD2 : ∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1), ‖f' χ t‖ ^ 2 ≤
      CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) *
        (Real.log (2 * N) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2) := by
    have := hD q N (T + 1) (dcoef a) hN (by linarith)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · refine sum_congr rfl fun χ _ => ?_
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hf']
      rw [← Fp_eq_cpow (dcoef a) q χ N hN t]
      congr 3
      funext n
      unfold dcoef; ring
    · exact mul_le_mul_of_nonneg_left (sum_dcoef_le a N hN) (by positivity)
  have hnnint : ∀ χ : DirichletCharacter ℂ q, 0 ≤ ∫ t in (-(T + 1))..(T + 1), h χ t := fun χ =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hnn χ t
  calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ,
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖f χ ρ.im‖ ^ 2
      ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), 2 * Cov * ∫ t in (-(T + 1))..(T + 1), h χ t :=
        sum_le_sum fun χ _ => hper χ
    _ ≤ ∑ χ : DirichletCharacter ℂ q, 2 * Cov * ∫ t in (-(T + 1))..(T + 1), h χ t :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun χ _ _ =>
          mul_nonneg (by positivity) (hnnint χ)
    _ = 2 * Cov * ((∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1), ‖f χ t‖ ^ 2) +
          (∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1), ‖f' χ t‖ ^ 2)) := by
        rw [← mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun χ _ => ?_
        simp only [hh]
        rw [intervalIntegral.integral_add
          ((by have := Fp_cont (fun n => a n * χ (n : ZMod q)) I; fun_prop : Continuous fun t => ‖f χ t‖ ^ 2).intervalIntegrable _ _)
          ((by have := Fp_cont (dcoef (fun n => a n * χ (n : ZMod q))) I; fun_prop : Continuous fun t => ‖f' χ t‖ ^ 2).intervalIntegrable _ _)]
    _ ≤ 2 * Cov * (CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) *
            (Real.log (2 * N) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) (by positivity)
    _ = _ := by ring

lemma wsq_le {s : Finset ℕ} (ω x : ℕ → ℝ) (hω : ∀ i ∈ s, 0 ≤ ω i) (h1 : ∑ i ∈ s, ω i ≤ 1) :
    (∑ i ∈ s, ω i * x i) ^ 2 ≤ ∑ i ∈ s, ω i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ω i)) (fun i => Real.sqrt (ω i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (ω i) * (Real.sqrt (ω i) * x i) = ω i * x i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hω i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (ω i) ^ 2 = ω i := fun i hi => Real.sq_sqrt (hω i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (ω i) * x i) ^ 2 = ω i * x i ^ 2 := by
    intro i hi; rw [mul_pow, e2 i hi]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  have hn : 0 ≤ ∑ i ∈ s, ω i * x i ^ 2 := sum_nonneg (fun i hi => mul_nonneg (hω i hi) (sq_nonneg _))
  calc _ ≤ _ := h
    _ ≤ 1 * ∑ i ∈ s, ω i * x i ^ 2 := mul_le_mul_of_nonneg_right h1 hn
    _ = _ := one_mul _
lemma gdiff_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-u) - ((m + 1 : ℕ) : ℝ) ^ (-u) ≤ 1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := (m : ℝ) ^ u with ha
  set c : ℝ := ((m + 1 : ℕ) : ℝ) ^ u with hc
  have ha1 : 1 ≤ a := Real.one_le_rpow hm1 hu0
  have hac : a ≤ c := Real.rpow_le_rpow hm0.le (by push_cast; linarith) hu0
  have hc1 : 1 ≤ c := ha1.trans hac
  have hcc : c ≤ a + a / m := by
    have : c = a * (1 + 1 / (m : ℝ)) ^ u := by
      rw [hc, ha, ← Real.mul_rpow hm0.le (by positivity)]
      congr 1; push_cast; field_simp
    have hb := rpow_one_add_le_one_add_mul_self (s := 1 / (m : ℝ)) (by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith) hu0 hu1
    have hb2 : 1 + u * (1 / (m : ℝ)) ≤ 1 + 1 / (m : ℝ) := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      nlinarith
    rw [this]
    have : a * (1 + 1 / (m : ℝ)) ^ u ≤ a * (1 + 1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (hb.trans hb2) (by linarith)
    calc _ ≤ _ := this
      _ = a + a / m := by ring
  rw [Real.rpow_neg hm0.le, Real.rpow_neg (by positivity)]
  rw [← ha, ← hc]
  have hapos : 0 < a := by linarith
  have hcpos : 0 < c := by linarith
  rw [inv_sub_inv hapos.ne' hcpos.ne', div_le_div_iff₀ (by positivity) hm0]
  have h1 : (c - a) * m ≤ a := by
    have : (c - a) ≤ a / m := by linarith
    calc (c - a) * m ≤ a / m * m := mul_le_mul_of_nonneg_right this hm0.le
      _ = a := by field_simp
  nlinarith

lemma g_anti (u : ℝ) (hu0 : 0 ≤ u) (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-u) ≤ (m : ℝ) ^ (-u) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  apply Real.rpow_le_rpow_of_nonpos hm0 (by push_cast; linarith) (by linarith)

lemma abel_id (N : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) (M : ℕ) (hM : N ≤ M) :
    ∑ n ∈ Ioc N M, a n * (g n : ℂ) =
      (g M : ℂ) * ∑ n ∈ Ioc N M, a n +
        ∑ m ∈ Ico N M, ((g m - g (m + 1) : ℝ) : ℂ) * ∑ n ∈ Ioc N m, a n := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ioc_succ_top hM, sum_Ioc_succ_top hM, sum_Ico_succ_top hM, ih]
    push_cast
    ring

lemma tele (N : ℕ) (g : ℕ → ℝ) (M : ℕ) (hM : N ≤ M) :
    ∑ m ∈ Ico N M, (g m - g (m + 1)) = g N - g M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring

theorem abel_shift (N M : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖∑ n ∈ Ioc N M, a n * (((n : ℝ) ^ (-u) : ℝ) : ℂ)‖ ^ 2 ≤
      ‖∑ n ∈ Ioc N M, a n‖ ^ 2 + (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖∑ n ∈ Ioc N m, a n‖ ^ 2 := by
  rcases le_or_gt M N with hMN | hMN
  · have : Ioc N M = ∅ := Ioc_eq_empty (by omega)
    simp [this]
  have hMN : N ≤ M := hMN.le
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-u) with hg
  set A : ℕ → ℂ := fun m => ∑ n ∈ Ioc N m, a n with hA
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hAN : A N = 0 := by simp [hA]
  have e1 := abel_id N a g M hMN
  have gpos : ∀ m, 0 ≤ g m := fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have g1 : ∀ m, 1 ≤ m → g m ≤ 1 := fun m hm =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)
  have wnn : ∀ m ∈ Ico N M, 0 ≤ g m - g (m + 1) := by
    intro m hm
    have := g_anti u hu0 m (by have := (mem_Ico.mp hm).1; omega)
    simp only [hg]; linarith
  have wle : ∀ m ∈ Ico N M, g m - g (m + 1) ≤ 1 / (N : ℝ) := by
    intro m hm
    have hm1 : N ≤ m := (mem_Ico.mp hm).1
    have := gdiff_le u hu0 hu1 m (by omega)
    refine this.trans ?_
    apply one_div_le_one_div_of_le hN0
    exact_mod_cast hm1

  set ω : ℕ → ℝ := fun m => if m = M then g M else g m - g (m + 1) with hω
  have E : ∀ f : ℕ → ℝ, ∑ m ∈ Ico N (M + 1), ω m * f m =
      ∑ m ∈ Ico N M, (g m - g (m + 1)) * f m + g M * f M := by
    intro f
    rw [sum_Ico_succ_top hMN]
    congr 1
    · apply sum_congr rfl; intro m hm
      have : m ≠ M := (mem_Ico.mp hm).2.ne
      simp [hω, this]
    · simp [hω]
  have ωnn : ∀ m ∈ Ico N (M + 1), 0 ≤ ω m := by
    intro m hm
    by_cases h : m = M
    · simp [hω, h, gpos]
    · have : m ∈ Ico N M := by
        have := mem_Ico.mp hm; exact mem_Ico.mpr ⟨this.1, by omega⟩
      simp only [hω, h, if_false]; exact wnn m this
  have ωsum : ∑ m ∈ Ico N (M + 1), ω m ≤ 1 := by
    have := E (fun _ => 1)
    simp only [mul_one] at this
    rw [this, tele N g M hMN]
    have := g1 N hN
    linarith
  have hX : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ≤ ∑ m ∈ Ico N (M + 1), ω m * ‖A m‖ := by
    rw [e1, E (fun m => ‖A m‖)]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    apply add_le_add
    · refine (norm_sum_le _ _).trans ?_
      apply le_of_eq; apply sum_congr rfl; intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wnn m hm)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gpos M)]
  have hP := wsq_le ω (fun m => ‖A m‖) ωnn ωsum
  rw [E (fun m => ‖A m‖ ^ 2)] at hP
  have hsq : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ^ 2 ≤ (∑ m ∈ Ico N (M + 1), ω m * ‖A m‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hs2 : ∑ m ∈ Ico N M, (g m - g (m + 1)) * ‖A m‖ ^ 2 ≤ (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖A m‖ ^ 2 := by
    calc _ ≤ ∑ m ∈ Ico N M, (1 / (N : ℝ)) * ‖A m‖ ^ 2 :=
          sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (wle m hm) (sq_nonneg _))
      _ = (1 / (N : ℝ)) * ∑ m ∈ Ico N M, ‖A m‖ ^ 2 := by rw [mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases eq_or_lt_of_le hMN with h | h
          · subst h; simp
          rw [sum_eq_sum_Ico_succ_bot h, hAN]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm; have := mem_Ico.mp hm; exact mem_Ioc.mpr ⟨by omega, by omega⟩
          · intros; exact sq_nonneg _
  have hM1 : g M * ‖A M‖ ^ 2 ≤ ‖A M‖ ^ 2 := by
    have := g1 M (by omega)
    nlinarith [sq_nonneg ‖A M‖]
  have : ‖∑ n ∈ Ioc N M, a n * (g n : ℂ)‖ ^ 2 ≤ ‖A M‖ ^ 2 + (1 / (N : ℝ)) * ∑ m ∈ Ioc N M, ‖A m‖ ^ 2 := by
    linarith
  simpa [hg, hA] using this

lemma pdiv_sum_le (y g : ℕ) (hg : 1 ≤ g) :
    ∑ a ∈ Icc 1 y, (if g ∣ a then ((a : ℝ))⁻¹ else 0) ≤ (g : ℝ)⁻¹ * ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ := by
  rw [← sum_filter]
  set F := (Icc 1 y).filter (fun a => g ∣ a) with hF
  have h1 : ∀ a ∈ F, ((a : ℕ) : ℝ)⁻¹ = (g : ℝ)⁻¹ * (((a / g : ℕ)) : ℝ)⁻¹ := by
    intro a ha
    have ha' := mem_filter.mp ha
    have hdv := ha'.2
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) = g * ((a / g : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdv]
    rw [← mul_inv]
    rw [← this]
  rw [sum_congr rfl h1, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have himg : ∑ a ∈ F, (((a / g : ℕ)) : ℝ)⁻¹ = ∑ k ∈ F.image (fun a => a / g), (k : ℝ)⁻¹ := by
    rw [sum_image]
    intro a ha b hb hab
    have := (Nat.div_left_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2).mp hab
    exact this
  rw [himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    have ha' := mem_filter.mp ha
    have hamem := mem_Icc.mp ha'.1
    have hd := ha'.2
    rw [mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
    · exact le_trans (Nat.div_le_self _ _) hamem.2
  · intros; positivity

lemma lcm_inv_sum (y : ℕ) :
    ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹ ≤ (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) ^ 3 := by
  set p : ℕ → ℕ → ℝ := fun g a => if g ∣ a then ((a : ℝ))⁻¹ else 0 with hp
  set H : ℝ := ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ with hH
  have hH0 : 0 ≤ H := sum_nonneg (fun _ _ => by positivity)
  have key : ∀ a ∈ Icc 1 y, ∀ b ∈ Icc 1 y,
      ((Nat.lcm a b : ℕ) : ℝ)⁻¹ = ∑ g ∈ Icc 1 y, (Nat.totient g : ℝ) * (p g a * p g b) := by
    intro a ha b hb
    obtain ⟨ha1, hay⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hby⟩ := mem_Icc.mp hb
    have hgl : ((Nat.gcd a b : ℕ) : ℝ) * ((Nat.lcm a b : ℕ) : ℝ) = (a : ℝ) * b := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    have hl0 : (0 : ℝ) < ((Nat.lcm a b : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    have h1 : ((Nat.lcm a b : ℕ) : ℝ)⁻¹ = ((Nat.gcd a b : ℕ) : ℝ) / ((a : ℝ) * b) := by
      field_simp
      linarith
    have h2 : ((Nat.gcd a b : ℕ) : ℝ) = ∑ g ∈ Icc 1 y, if g ∣ Nat.gcd a b then (Nat.totient g : ℝ) else 0 := by
      rw [← sum_filter]
      have : (Icc 1 y).filter (fun g => g ∣ Nat.gcd a b) = (Nat.gcd a b).divisors := by
        ext g
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩
          exact ⟨h, Nat.gcd_pos_of_pos_left _ (by omega) |>.ne'⟩
        · rintro ⟨h, _⟩
          have hga : g ∣ a := h.trans (Nat.gcd_dvd_left a b)
          have := Nat.le_of_dvd (by omega) hga
          exact ⟨⟨Nat.pos_of_dvd_of_pos hga (by omega), by omega⟩, h⟩
      rw [this]
      exact_mod_cast (Nat.sum_totient _).symm
    rw [h1, h2, sum_div]
    apply sum_congr rfl
    intro g _
    simp only [hp, Nat.dvd_gcd_iff]
    by_cases hga : g ∣ a <;> by_cases hgb : g ∣ b <;> simp [hga, hgb]
    field_simp
  have step1 : ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹
      = ∑ g ∈ Icc 1 y, (Nat.totient g : ℝ) * (∑ a ∈ Icc 1 y, p g a) ^ 2 := by
    rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => key a ha b hb))]
    rw [sum_congr rfl (fun a _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sq, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
  rw [step1]
  calc _ ≤ ∑ g ∈ Icc 1 y, H ^ 2 * (g : ℝ)⁻¹ := by
        apply sum_le_sum
        intro g hg
        have hg1 := (mem_Icc.mp hg).1
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
        have hphi : (Nat.totient g : ℝ) ≤ g := by exact_mod_cast Nat.totient_le g
        have hb := pdiv_sum_le y g hg1
        have hnn : 0 ≤ ∑ a ∈ Icc 1 y, p g a := sum_nonneg (fun a _ => by simp only [hp]; split_ifs <;> positivity)
        have hsq : (∑ a ∈ Icc 1 y, p g a) ^ 2 ≤ ((g : ℝ)⁻¹ * H) ^ 2 := pow_le_pow_left₀ hnn hb 2
        calc (Nat.totient g : ℝ) * (∑ a ∈ Icc 1 y, p g a) ^ 2 ≤ g * ((g : ℝ)⁻¹ * H) ^ 2 := by
              apply mul_le_mul hphi hsq (by positivity) hg0.le
          _ = H ^ 2 * (g : ℝ)⁻¹ := by field_simp
    _ = H ^ 3 := by rw [← mul_sum]; ring

theorem sum_divisors_card_sq_le (y : ℕ) :
    ∑ n ∈ Icc 1 y, ((n.divisors.card : ℝ)) ^ 2 ≤ y * (1 + Real.log y) ^ 3 := by
  have hd : ∀ n ∈ Icc 1 y, (n.divisors.card : ℝ) = ∑ a ∈ Icc 1 y, if a ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, hny⟩ := mem_Icc.mp hn
    rw [sum_boole]
    congr 1
    have : (Icc 1 y).filter (fun a => a ∣ n) = n.divisors := by
      ext g
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hny⟩, h⟩
    rw [this]
  have step : ∑ n ∈ Icc 1 y, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, (((Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℝ) := by
    rw [sum_congr rfl (fun n hn => by rw [sq, hd n hn, sum_mul_sum])]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_boole]
    apply sum_congr rfl
    intro n _
    by_cases h1 : a ∣ n <;> by_cases h2 : b ∣ n <;> simp [h1, h2]
  rw [step]
  have hcard : ∀ a ∈ Icc 1 y, ∀ b ∈ Icc 1 y,
      (((Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n)).card : ℝ) ≤ y * ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
    intro a ha b hb
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hl0 : (0 : ℝ) < ((Nat.lcm a b : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have : (Icc 1 y).filter (fun n => a ∣ n ∧ b ∣ n) = (Ioc 0 y).filter (fun n => Nat.lcm a b ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ioc, Nat.lcm_dvd_iff]
      omega
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  calc _ ≤ ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, (y : ℝ) * ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum; intro a ha
        apply sum_le_sum; intro b hb
        exact hcard a ha b hb
    _ = y * ∑ a ∈ Icc 1 y, ∑ b ∈ Icc 1 y, ((Nat.lcm a b : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intros; rw [mul_sum]
    _ ≤ y * (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) ^ 3 := by
        apply mul_le_mul_of_nonneg_left (lcm_inv_sum y) (by positivity)
    _ ≤ y * (1 + Real.log y) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh := harmonic_le_one_add_log y
        have hc : (∑ k ∈ Icc 1 y, (k : ℝ)⁻¹) = ((harmonic y : ℚ) : ℝ) := by
          simp [harmonic_eq_sum_Icc]
        have hn : 0 ≤ ∑ k ∈ Icc 1 y, (k : ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
        rw [hc] at hn ⊢
        exact pow_le_pow_left₀ hn hh 3

lemma mcoef_abs_le (X n : ℕ) : |(mcoef X n : ℝ)| ≤ n.divisors.card := by
  unfold mcoef
  push_cast
  calc _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X ∧ n / d ≤ X ^ 2),
        |((ArithmeticFunction.moebius d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X ∧ n / d ≤ X ^ 2), (1 : ℝ) := by
        apply sum_le_sum
        intro d _
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ ≤ n.divisors.card := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _

lemma mcoef_zero_of_large (X n : ℕ) (h : X ^ 3 < n) : mcoef X n = 0 := by
  unfold mcoef
  apply sum_eq_zero
  intro d hd
  exfalso
  rw [mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, hn0⟩, hdX, hdiv⟩ := hd
  have : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
  have h2 : d * (n / d) ≤ X * X ^ 2 := Nat.mul_le_mul hdX hdiv
  have : X ^ 3 = X * X ^ 2 := by ring
  omega

lemma G_bound (X N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∑ n ∈ Ioc N (2 * N), ‖(((mcoef X n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ∀ n ∈ Ioc N (2 * N), ‖(((mcoef X n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ^ 2 ≤
      ((n.divisors.card : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * σ) := by
    intro n hn
    have hn1 : N < n := (mem_Ioc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (mcoef_abs_le X n) 2) _ (by positivity)
      (by positivity)
    rw [abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    have : (-σ) * ((2 : ℕ) : ℝ) = -2 * σ := by push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hNpos (by exact_mod_cast hn1.le) (by linarith)
  have e2 : ∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2 ≤
      ∑ n ∈ Icc 1 (2 * N), ((n.divisors.card : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun n hn => by
      have := mem_Ioc.mp hn; exact mem_Icc.mpr ⟨by omega, this.2⟩) (fun _ _ _ => by positivity)
  have e3 := sum_divisors_card_sq_le (2 * N)
  calc _ ≤ ∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * σ) := sum_le_sum e1
    _ = (∑ n ∈ Ioc N (2 * N), ((n.divisors.card : ℝ)) ^ 2) * (N : ℝ) ^ (-2 * σ) := by rw [sum_mul]
    _ ≤ ((2 * N : ℕ) * (1 + Real.log ((2 * N : ℕ) : ℝ)) ^ 3) * (N : ℝ) ^ (-2 * σ) :=
        mul_le_mul_of_nonneg_right (e2.trans e3) (by positivity)
    _ = _ := by
        push_cast
        have : (N : ℝ) ^ (1 - 2 * σ) = N * (N : ℝ) ^ (-2 * σ) := by
          rw [show 1 - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add hNpos, Real.rpow_one]
        rw [this]; ring

lemma cpow_split (n : ℕ) (hn : 1 ≤ n) (σ u t : ℝ) :
    (n : ℂ) ^ (-(((σ + u : ℝ) : ℂ) + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ph n t * (((n : ℝ) ^ (-u) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
    Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
  unfold ph
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
  ring

lemma block_bound (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hA : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (CD : ℝ) (hCD : 0 < CD)
    (hD : ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ), 1 ≤ N → 0 ≤ T →
      ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
        ‖∑ n ∈ Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) * ∑ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2)
    (q : ℕ) [NeZero q] (T : ℝ) (hT : 0 ≤ T) (σ : ℝ) (hσ : 5 / 6 ≤ σ) (X N : ℕ) (hN : 1 ≤ N)
    (V : ℝ) (hV : 0 ≤ V)
    (S : DirichletCharacter ℂ q → Finset ℂ)
    (hS : ∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    V ^ 2 * ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
      ∑ ρ ∈ (S χ).filter (fun ρ => V ≤ ‖∑ n ∈ Ioc N (2 * N),
          (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖),
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
    4 * (C₁ * Real.log ((q : ℝ) * (T + 3)) + C₁) *
      (CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1)) * (1 + Real.log (2 * N) ^ 2) *
        (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3)) := by
  set I := Ioc N (2 * N) with hI
  set Sd : DirichletCharacter ℂ q → Finset ℂ := fun χ => (S χ).filter (fun ρ => V ≤ ‖∑ n ∈ I,
          (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖) with hSd
  set m : DirichletCharacter ℂ q → ℂ → ℝ := fun χ ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) with hm
  set Cov : ℝ := C₁ * Real.log ((q : ℝ) * (T + 3)) + C₁ with hCov
  set Z : ℝ := (N : ℝ) * Real.log (2 * N) + q * (T + 1 + 1) with hZ
  set L2 : ℝ := 1 + Real.log (2 * N) ^ 2 with hL2
  set a : ℕ → ℂ := fun n => (((mcoef X n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) with ha
  set G0 : ℝ := 2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (2 * N)) ^ 3 with hG0
  have hGa : ∑ n ∈ I, ‖a n‖ ^ 2 ≤ G0 := G_bound X N hN σ (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hCov0 : 0 ≤ Cov := by
    have : 0 ≤ Real.log ((q : ℝ) * (T + 3)) := Real.log_nonneg (by nlinarith)
    positivity
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                          linarith)
    positivity
  have hL20 : 0 ≤ L2 := by positivity
  have hSd' : ∀ χ, ∀ ρ ∈ Sd χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ T := fun χ ρ hρ => by
    have := hS χ ρ (mem_filter.mp hρ).1
    exact ⟨this.1, by linarith [this.2.1], this.2.2.2⟩

  have hQ : ∀ a' : ℕ → ℂ, ∑ n ∈ I, ‖a' n‖ ^ 2 ≤ G0 →
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        ‖Fp (fun n => a' n * χ (n : ZMod q)) I ρ.im‖ ^ 2 ≤ 2 * Cov * (CD * Z * L2 * G0) := by
    intro a' ha'
    refine (Qbound C₁ hC₁ hA CD hCD hD q T hT N hN a' Sd hSd').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left ha' (by positivity)
  set aM : ℕ → ℕ → ℂ := fun M n => if n ≤ M then a n else 0 with haM
  have hFM : ∀ (χ : DirichletCharacter ℂ q) (M : ℕ), M ∈ I → ∀ t : ℝ,
      Fp (fun n => aM M n * χ (n : ZMod q)) I t = ∑ n ∈ Ioc N M, a n * χ (n : ZMod q) * ph n t := by
    intro χ M hM t
    have hM2 := (mem_Ioc.mp hM).2
    unfold Fp
    have : ∀ n ∈ I, aM M n * χ (n : ZMod q) * ph n t = if n ≤ M then a n * χ (n : ZMod q) * ph n t else 0 := by
      intro n _
      simp only [haM]; split_ifs <;> simp
    rw [sum_congr rfl this, ← sum_filter]
    congr 1
    ext n
    simp only [hI, mem_filter, mem_Ioc]
    omega
  have hMsq : ∀ M, ∑ n ∈ I, ‖aM M n‖ ^ 2 ≤ G0 := by
    intro M
    refine le_trans (sum_le_sum fun n _ => ?_) hGa
    simp only [haM]; split_ifs <;> simp
  have hpt : ∀ χ : DirichletCharacter ℂ q, ∀ ρ ∈ Sd χ, V ^ 2 ≤
      ‖Fp (fun n => a n * χ (n : ZMod q)) I ρ.im‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ M ∈ I, ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2 := by
    intro χ ρ hρ
    have hρ' := mem_filter.mp hρ
    obtain ⟨hz, hσρ, hρ1, hγ⟩ := hS χ ρ hρ'.1
    have hVl := hρ'.2
    set u : ℝ := ρ.re - σ with hu
    have hρeq : ρ = (((σ + u : ℝ) : ℂ)) + (ρ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hu]
    have e : ∑ n ∈ I, (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) =
        ∑ n ∈ I, (a n * χ (n : ZMod q) * ph n ρ.im) * (((n : ℝ) ^ (-u) : ℝ) : ℂ) := by
      refine sum_congr rfl fun n hn => ?_
      have e1 : (n : ℂ) ^ (-ρ) = (n : ℂ) ^ (-(((σ + u : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) := by
        rw [← hρeq]
      rw [e1, cpow_split n (by have := (mem_Ioc.mp hn).1; omega) σ u ρ.im]
      simp only [ha]
      push_cast
      ring
    rw [e] at hVl
    have hab := abel_shift N (2 * N) hN (fun n => a n * χ (n : ZMod q) * ph n ρ.im) u
      (by linarith) (by linarith)
    have h1 : V ^ 2 ≤ ‖∑ n ∈ I, (a n * χ (n : ZMod q) * ph n ρ.im) * (((n : ℝ) ^ (-u) : ℝ) : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ hV hVl 2
    refine h1.trans (hab.trans (le_of_eq ?_))
    congr 2
    refine sum_congr rfl fun M hM => ?_
    rw [hFM χ M hM]

  have hsum1 : V ^ 2 * ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ ≤
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        (‖Fp (fun n => a n * χ (n : ZMod q)) I ρ.im‖ ^ 2 +
          (1 / (N : ℝ)) * ∑ M ∈ I, ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun χ _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpt χ ρ hρ) (Nat.cast_nonneg _)
  have hsplit : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        (‖Fp (fun n => a n * χ (n : ZMod q)) I ρ.im‖ ^ 2 +
          (1 / (N : ℝ)) * ∑ M ∈ I, ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2) =
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        ‖Fp (fun n => a n * χ (n : ZMod q)) I ρ.im‖ ^ 2 +
      (1 / (N : ℝ)) * ∑ M ∈ I, ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2 := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    refine sum_congr rfl fun ρ _ => ?_
    ring
  have hB1 := hQ a hGa
  have hBM : ∀ M ∈ I, ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2 ≤ 2 * Cov * (CD * Z * L2 * G0) :=
    fun M _ => hQ (aM M) (hMsq M)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hcardI : (I.card : ℝ) = N := by
    rw [hI, Nat.card_Ioc]; push_cast [show 2 * N - N = N by omega]; ring
  have hBsum : (1 / (N : ℝ)) * ∑ M ∈ I, ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ *
        ‖Fp (fun n => aM M n * χ (n : ZMod q)) I ρ.im‖ ^ 2 ≤ 2 * Cov * (CD * Z * L2 * G0) := by
    calc _ ≤ (1 / (N : ℝ)) * ∑ M ∈ I, 2 * Cov * (CD * Z * L2 * G0) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hBM) (by positivity)
      _ = 2 * Cov * (CD * Z * L2 * G0) := by
          rw [sum_const, nsmul_eq_mul, hcardI]; field_simp
  calc V ^ 2 * ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ Sd χ, m χ ρ
      ≤ _ := hsum1
    _ = _ := hsplit
    _ ≤ 2 * Cov * (CD * Z * L2 * G0) + 2 * Cov * (CD * Z * L2 * G0) := add_le_add hB1 hBsum
    _ = _ := by ring

lemma arith (ℓ C₁ CD Cov L lam Z W E : ℝ) (hℓ : 3 ≤ ℓ) (hC₁ : 0 < C₁) (hCD : 0 < CD)
    (hCov0 : 0 ≤ Cov) (hCov : Cov ≤ 2 * C₁ * ℓ) (hL0 : 0 ≤ L) (hL : 6 * L + 6 ≤ 13 * ℓ)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 4 * ℓ) (hZ0 : 0 ≤ Z) (N : ℝ) (hN : 0 ≤ N)
    (hZ : Z ≤ N * (5 * ℓ)) (hW : 0 ≤ W) (hNW : N * W = E) :
    (6 * L + 6) ^ 2 * (4 * Cov * (CD * Z * (1 + lam ^ 2) * (2 * W * (1 + lam) ^ 3))) ≤
      (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * E := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h1 : (6 * L + 6) ^ 2 ≤ (13 * ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  have h2 : 1 + lam ^ 2 ≤ 17 * ℓ ^ 2 := by nlinarith
  have h3 : (1 + lam) ^ 3 ≤ (5 * ℓ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc (6 * L + 6) ^ 2 * (4 * Cov * (CD * Z * (1 + lam ^ 2) * (2 * W * (1 + lam) ^ 3)))
      ≤ (13 * ℓ) ^ 2 * (4 * (2 * C₁ * ℓ) * (CD * (N * (5 * ℓ)) * (17 * ℓ ^ 2) *
          (2 * W * (5 * ℓ) ^ 3))) := by
        gcongr
    _ = (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * (N * W) := by ring
    _ = _ := by rw [hNW]

lemma ell_ge (q : ℕ) (T : ℝ) (hqT : 10000 ≤ (q : ℝ) * T) : 3 ≤ Real.log ((q : ℝ) * T) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [pow_le_pow_left₀ h0.le h1.le 3]

lemma rpow_E (qT : ℝ) (hqT : 1 ≤ qT) (σ : ℝ) (hσ : 5 / 6 ≤ σ) (hσ1 : σ ≤ 1) (X N : ℕ)
    (hX : (X : ℝ) ≤ 2 * qT) (hN : 1 ≤ N) (hNX : N ≤ X ^ 3) :
    (N : ℝ) ^ (1 - 2 * σ + 1) ≤ 2 * qT ^ (6 * (1 - σ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e0 : (0 : ℝ) ≤ 1 - 2 * σ + 1 := by linarith
  have hXpos : (0 : ℝ) < X := by
    have : 1 ≤ X ^ 3 := le_trans hN hNX
    have : 0 < X := by
      rcases Nat.eq_zero_or_pos X with h | h
      · subst h; simp at this
      · exact h
    exact_mod_cast this
  have hq0 : 0 < qT := by linarith
  calc (N : ℝ) ^ (1 - 2 * σ + 1) ≤ ((X : ℝ) ^ 3) ^ (1 - 2 * σ + 1) :=
        Real.rpow_le_rpow hNpos.le (by exact_mod_cast hNX) e0
    _ = (X : ℝ) ^ (6 * (1 - σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        congr 1; push_cast; ring
    _ ≤ (2 * qT) ^ (6 * (1 - σ)) := Real.rpow_le_rpow hXpos.le hX (by linarith)
    _ = 2 ^ (6 * (1 - σ)) * qT ^ (6 * (1 - σ)) := Real.mul_rpow (by norm_num) hq0.le
    _ ≤ 2 * qT ^ (6 * (1 - σ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2 : ℝ) ^ (6 * (1 - σ)) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2

set_option maxHeartbeats 1600000 in
lemma pj_bound (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hA : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (CD : ℝ) (hCD : 0 < CD)
    (hD : ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ), 1 ≤ N → 0 ≤ T →
      ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
        ‖∑ n ∈ Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      CD * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) * ∑ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2)
    (q : ℕ) [NeZero q] (T σ : ℝ) (hT : 2 ≤ T) (hσ : 5 / 6 ≤ σ) (hσ1 : σ ≤ 1)
    (hqT : 10000 ≤ (q : ℝ) * T) (S : DirichletCharacter ℂ q → Finset ℂ)
    (hS : ∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) (j : ℕ) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
      ∑ ρ ∈ (S χ).filter (fun ρ => 1 / (6 * (Nat.log 2 ⌈(q : ℝ) * T⌉₊ : ℝ) + 6) ≤
          ‖∑ n ∈ Ioc (⌈(q : ℝ) * T⌉₊ * 2 ^ j) (⌈(q : ℝ) * T⌉₊ * 2 ^ (j + 1)),
            (mcoef ⌈(q : ℝ) * T⌉₊ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖),
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * Real.log ((q : ℝ) * T) ^ 9 *
        (2 * ((q : ℝ) * T) ^ (6 * (1 - σ))) := by
  set qT : ℝ := (q : ℝ) * T with hqTdef
  set X : ℕ := ⌈qT⌉₊ with hXdef
  set ℓ : ℝ := Real.log qT with hℓdef
  set L : ℕ := Nat.log 2 X with hLdef
  have hqT0 : 0 < qT := by linarith
  have hℓ3 : 3 ≤ ℓ := ell_ge q T hqT
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hXge : qT ≤ X := Nat.le_ceil qT
  have hXle : (X : ℝ) ≤ 2 * qT := by
    have := Nat.ceil_lt_add_one hqT0.le
    linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  set N : ℕ := X * 2 ^ j with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hXN : X ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hXNr : (X : ℝ) ≤ N := by exact_mod_cast hXN
  have hr : X * 2 ^ (j + 1) = 2 * N := by rw [hNdef]; ring
  simp only [hr]
  have hRHS0 : 0 ≤ (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * (2 * qT ^ (6 * (1 - σ))) := by
    positivity
  by_cases hbig : X ^ 3 ≤ N
  ·
    have : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
        ((S χ).filter (fun ρ => 1 / (6 * (L : ℝ) + 6) ≤ ‖∑ n ∈ Ioc N (2 * N),
          (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖)) = ∅ := by
      intro χ _
      rw [Finset.filter_eq_empty_iff]
      intro ρ _
      rw [sum_eq_zero (fun n hn => by
        rw [mcoef_zero_of_large X n (by have := (mem_Ioc.mp hn).1; omega)]; simp), norm_zero]
      have : 0 < 1 / (6 * (L : ℝ) + 6) := by positivity
      linarith
    rw [sum_eq_zero (fun χ hχ => by rw [this χ hχ]; simp)]
    exact hRHS0
  · push Not at hbig
    set V : ℝ := 1 / (6 * (L : ℝ) + 6) with hV
    have hV0 : 0 < V := by positivity
    have hBB := block_bound C₁ hC₁ hA CD hCD hD q T (by linarith) σ hσ X N hN1 V hV0.le S hS
    set P := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ (S χ).filter (fun ρ => V ≤ ‖∑ n ∈ Ioc N (2 * N),
          (mcoef X n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖), ((analyticOrderAt χ.LFunction ρ).toNat : ℝ)
      with hP
    set lam := Real.log (2 * (N : ℝ)) with hlam
    set Cov := C₁ * Real.log ((q : ℝ) * (T + 3)) + C₁ with hCov
    set Z := (N : ℝ) * lam + q * (T + 1 + 1) with hZ
    have hlog2 := Real.log_two_gt_d9
    have hlog2' := Real.log_two_lt_d9

    have hlq : 0 ≤ Real.log ((q : ℝ) * (T + 3)) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
        nlinarith)
    have hCov0 : 0 ≤ Cov := by positivity
    have hCovle : Cov ≤ 2 * C₁ * ℓ := by
      have h1 : Real.log ((q : ℝ) * (T + 3)) ≤ Real.log 3 + ℓ := by
        rw [hℓdef, hqTdef, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by
          have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
          positivity) (by nlinarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      rw [hCov]; nlinarith
    have hlam_nn : 0 ≤ lam := Real.log_nonneg (by linarith)
    have hlam_le : lam ≤ 4 * ℓ := by
      have h1 : (2 * (N : ℝ)) ≤ 16 * qT ^ 3 := by
        have : (N : ℝ) ≤ (X : ℝ) ^ 3 := by exact_mod_cast hbig.le
        have h2 : (X : ℝ) ^ 3 ≤ (2 * qT) ^ 3 := pow_le_pow_left₀ (by linarith) hXle 3
        have h3 : (2 * qT) ^ 3 = 8 * qT ^ 3 := by ring
        linarith
      have h2 := Real.log_le_log (by linarith) h1
      have h3 : Real.log (16 * qT ^ 3) = Real.log 16 + 3 * ℓ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have h16 : Real.log 16 ≤ 3 := by
        have : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [this]; linarith
      rw [h3] at h2
      show Real.log (2 * (N : ℝ)) ≤ 4 * ℓ
      linarith
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hZ0 : 0 ≤ Z := by positivity
    have hZle : Z ≤ N * (5 * ℓ) := by
      have : (q : ℝ) * (T + 1 + 1) ≤ 2 * N := by
        have : (q : ℝ) * (T + 1 + 1) ≤ 2 * qT := by rw [hqTdef]; nlinarith
        linarith
      rw [hZ]; nlinarith
    have hL : 6 * (L : ℝ) + 6 ≤ 13 * ℓ := by
      have hp := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
      have hp' : ((2 : ℝ)) ^ L ≤ (X : ℝ) := by exact_mod_cast hp
      have h1 := Real.log_le_log (by positivity) hp'
      rw [Real.log_pow] at h1
      have h2 : Real.log (X : ℝ) ≤ Real.log 2 + ℓ := by
        rw [hℓdef, ← Real.log_mul (by norm_num) hqT0.ne']
        exact Real.log_le_log (by positivity) hXle
      have h0 : (0 : ℝ) ≤ L := by positivity
      nlinarith
    have hE := rpow_E qT (by linarith) σ hσ hσ1 X N hXle hN1 hbig.le
    have hNW : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (1 - 2 * σ + 1) := by
      rw [Real.rpow_add_one (by positivity), mul_comm]
    have hW0 : 0 ≤ (N : ℝ) ^ (1 - 2 * σ) := by positivity
    have har := arith ℓ C₁ CD Cov (L : ℝ) lam Z ((N : ℝ) ^ (1 - 2 * σ)) ((N : ℝ) ^ (1 - 2 * σ + 1))
      hℓ3 hC₁ hCD hCov0 hCovle (by positivity) hL hlam_nn hlam_le hZ0 N (by positivity) hZle hW0 hNW
    have hPV : P * V ^ 2 ≤ 4 * Cov * (CD * Z * (1 + lam ^ 2) * (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + lam) ^ 3)) := by
      rw [mul_comm]; exact hBB
    have hP0 : 0 ≤ P := by
      apply sum_nonneg; intro χ _; apply sum_nonneg; intros; positivity
    have hVsq : V ^ 2 = 1 / (6 * (L : ℝ) + 6) ^ 2 := by rw [hV, div_pow, one_pow]
    have hPle : P ≤ (6 * (L : ℝ) + 6) ^ 2 * (4 * Cov * (CD * Z * (1 + lam ^ 2) *
        (2 * (N : ℝ) ^ (1 - 2 * σ) * (1 + lam) ^ 3))) := by
      have h6 : 0 < (6 * (L : ℝ) + 6) ^ 2 := by positivity
      rw [hVsq] at hPV
      have : P = (P * (1 / (6 * (L : ℝ) + 6) ^ 2)) * (6 * (L : ℝ) + 6) ^ 2 := by field_simp
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left hPV h6.le
    refine hPle.trans (har.trans ?_)
    have : 0 ≤ (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 := by positivity
    calc _ ≤ (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * (2 * qT ^ (6 * (1 - σ))) :=
          mul_le_mul_of_nonneg_left hE this
      _ = _ := rfl

end W4C

open W4C

theorem W4C_count (hA : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (hB : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (T σ : ℝ), 2 ≤ T → 5 / 6 ≤ σ → 10000 ≤ (q : ℝ) * T →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → σ ≤ ρ.re → |ρ.im| ≤ T →
        ∃ j ∈ Finset.range (3 * Nat.log 2 ⌈(q : ℝ) * T⌉₊ + 3),
          1 / (6 * (Nat.log 2 ⌈(q : ℝ) * T⌉₊ : ℝ) + 6) ≤
            ‖∑ n ∈ Finset.Ioc (⌈(q : ℝ) * T⌉₊ * 2 ^ j) (⌈(q : ℝ) * T⌉₊ * 2 ^ (j + 1)),
              (mcoef ⌈(q : ℝ) * T⌉₊ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖)
    (hD : ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ), 1 ≤ N → 0 ≤ T →
      ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      C * ((N : ℝ) * Real.log (2 * N) + q * (T + 1)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) :
    ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 5 / 6 ≤ σ → 10000 ≤ (q : ℝ) * T →
      ∀ S : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        ∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
          C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D := by
  obtain ⟨C₁, hC₁, hA'⟩ := hA
  obtain ⟨CD, hCD, hD'⟩ := hD
  refine ⟨14 * (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD, 10, by positivity, ?_⟩
  intro q _ T σ hT hσ hqT S hS
  set qT : ℝ := (q : ℝ) * T with hqTdef
  set ℓ : ℝ := Real.log qT with hℓdef
  have hqT0 : 0 < qT := by linarith
  have hℓ3 : 3 ≤ ℓ := ell_ge q T hqT
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hpow : ℓ ^ ((10 : ℕ) : ℝ) = ℓ ^ 10 := Real.rpow_natCast ℓ 10
  have hpow' : ℓ ^ (10 : ℝ) = ℓ ^ 10 := by exact_mod_cast hpow
  rw [hpow']
  have hRHS0 : 0 ≤ 14 * (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * qT ^ (6 * (1 - σ)) * ℓ ^ 10 := by
    positivity
  have hlt : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ ρ ∈ S χ, ρ.re < 1 := by
    intro χ hχ ρ hρ
    by_contra h
    push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h (hS χ ρ hρ).1
  rcases lt_or_ge 1 σ with hσ1 | hσ1
  · rw [sum_eq_zero (fun χ hχ => ?_)]
    · exact hRHS0
    · have hχ1 : χ ≠ 1 := (mem_erase.mp hχ).1
      rw [sum_eq_zero (fun ρ hρ => ?_)]
      have := hlt χ hχ1 ρ hρ
      have := (hS χ ρ hρ).2.1
      linarith
  · set S' : DirichletCharacter ℂ q → Finset ℂ := fun χ => if χ = 1 then ∅ else S χ with hS'
    have hS'1 : ∀ χ, ∀ ρ ∈ S' χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
      intro χ ρ hρ
      by_cases hχ : χ = 1
      · simp [hS', hχ] at hρ
      · simp only [hS', if_neg hχ] at hρ
        exact ⟨(hS χ ρ hρ).1, (hS χ ρ hρ).2.1, (hlt χ hχ ρ hρ).le, (hS χ ρ hρ).2.2⟩
    have hSS : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), S' χ = S χ := by
      intro χ hχ; simp [hS', (mem_erase.mp hχ).1]
    set X : ℕ := ⌈qT⌉₊ with hXdef
    set L : ℕ := Nat.log 2 X with hLdef
    have hXle : (X : ℝ) ≤ 2 * qT := by
      have := Nat.ceil_lt_add_one hqT0.le
      linarith
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ X := le_trans (by linarith) (Nat.le_ceil qT)
      exact_mod_cast this
    have hL : 3 * (L : ℝ) + 3 ≤ 7 * ℓ := by
      have hp := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
      have hp' : ((2 : ℝ)) ^ L ≤ (X : ℝ) := by exact_mod_cast hp
      have h1 := Real.log_le_log (by positivity) hp'
      rw [Real.log_pow] at h1
      have h2 : Real.log (X : ℝ) ≤ Real.log 2 + ℓ := by
        rw [hℓdef, ← Real.log_mul (by norm_num) hqT0.ne']
        exact Real.log_le_log (by positivity) hXle
      have hlog2 := Real.log_two_gt_d9
      have hlog2' := Real.log_two_lt_d9
      have h0 : (0 : ℝ) ≤ L := by positivity
      nlinarith

    set det : ℕ → DirichletCharacter ℂ q → ℂ → Prop := fun j χ ρ =>
      1 / (6 * (Nat.log 2 ⌈(q : ℝ) * T⌉₊ : ℝ) + 6) ≤
        ‖∑ n ∈ Ioc (⌈(q : ℝ) * T⌉₊ * 2 ^ j) (⌈(q : ℝ) * T⌉₊ * 2 ^ (j + 1)),
          (mcoef ⌈(q : ℝ) * T⌉₊ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ with hdet
    classical
    have hcover : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ S χ,
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ ∑ j ∈ range (3 * L + 3),
          ∑ ρ ∈ (S' χ).filter (fun ρ => det j χ ρ), ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) := by
      intro χ hχ
      have hχ1 := (mem_erase.mp hχ).1
      rw [hSS χ hχ]
      calc ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ)
          ≤ ∑ ρ ∈ S χ, ∑ j ∈ range (3 * L + 3),
              (if det j χ ρ then ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) else 0) := by
            refine sum_le_sum fun ρ hρ => ?_
            obtain ⟨hz, hre, hγ⟩ := hS χ ρ hρ
            obtain ⟨j, hj, hjd⟩ := hB q χ hχ1 T σ hT hσ hqT ρ hz hre hγ
            calc ((analyticOrderAt χ.LFunction ρ).toNat : ℝ)
                = (if det j χ ρ then ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) else 0) := by
                  rw [if_pos hjd]
              _ ≤ _ := Finset.single_le_sum (f := fun j => (if det j χ ρ then
                    ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) else 0))
                    (fun j _ => by split_ifs <;> positivity) hj
        _ = ∑ j ∈ range (3 * L + 3), ∑ ρ ∈ S χ,
              (if det j χ ρ then ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) else 0) := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_filter]
    have hstep : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ S χ,
        ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ ∑ j ∈ range (3 * L + 3),
          ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ∑ ρ ∈ (S' χ).filter (fun ρ => det j χ ρ),
            ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) := by
      refine (sum_le_sum hcover).trans (le_of_eq ?_)
      exact sum_comm
    have hbl : ∀ j ∈ range (3 * L + 3), ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
        ∑ ρ ∈ (S' χ).filter (fun ρ => det j χ ρ), ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * (2 * qT ^ (6 * (1 - σ))) :=
      fun j _ => pj_bound C₁ hC₁ hA' CD hCD hD' q T σ hT hσ hσ1 hqT S' hS'1 j
    have hB0 : 0 ≤ (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 * (2 * qT ^ (6 * (1 - σ))) := by
      positivity
    calc _ ≤ _ := hstep
      _ ≤ ∑ j ∈ range (3 * L + 3), (169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 *
          (2 * qT ^ (6 * (1 - σ))) := sum_le_sum hbl
      _ = (3 * (L : ℝ) + 3) * ((169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 *
          (2 * qT ^ (6 * (1 - σ)))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (7 * ℓ) * ((169 * 4 * 2 * 17 * 5 * 2 * 125) * C₁ * CD * ℓ ^ 9 *
          (2 * qT ^ (6 * (1 - σ)))) := mul_le_mul_of_nonneg_right hL hB0
      _ = _ := by ring
end

section
theorem W4F_Lpow (a D L : ℝ) (ha : a ≤ D) (hL : Real.log 2 ≤ L) :
    L ^ a ≤ Real.log 2 ^ (a - D) * L ^ D := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le hl hL
  have h1 : L ^ a = L ^ (a - D) * L ^ D := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hl hL (by linarith))
    (Real.rpow_nonneg hL0.le _)

theorem W4F_per_char (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hA1 : ∀ (t : ℝ) (S : Finset ℂ),
      (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (T : ℝ) (hT : 2 ≤ T) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ T) :
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      (T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) := by
  classical
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set m : ℂ → ℝ := fun ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) with hm
  set K : ℕ := ⌈T⌉₊ + 1 with hK
  set t : ℕ → ℝ := fun k => -T + 2 * k with ht
  set P : ℕ → ℂ → Prop := fun k ρ => |ρ.im - t k| ≤ 1 with hP
  have hB : 0 ≤ C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁ := by
    have : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    positivity
  have hwin : ∀ k ∈ Finset.range K,
      ∑ ρ ∈ S.filter (P k), m ρ ≤ C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁ := by
    intro k hk
    have hk' : (k : ℝ) ≤ ⌈T⌉₊ := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : ∑ ρ ∈ S.filter (P k), m ρ ≤ C₁ * Real.log ((q : ℝ) * (|t k| + 2)) + C₁ :=
      hA1 (t k) (S.filter (P k)) (fun ρ hρ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hρ
        exact ⟨(hS ρ h1).1, (hS ρ h1).2.1, h2⟩)
    refine h1.trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have habs : |t k| + 2 ≤ T + 4 := by
      have : |t k| ≤ T + 2 :=
        abs_le.mpr ⟨by simp only [ht]; linarith, by simp only [ht]; linarith⟩
      linarith
    have hlog : Real.log ((q : ℝ) * (|t k| + 2)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
      Real.log_le_log (mul_pos (by linarith) (by positivity)) (by nlinarith)
    have := mul_le_mul_of_nonneg_left hlog hC₁.le
    linarith
  have hcover : ∀ ρ ∈ S, m ρ ≤ ∑ k ∈ Finset.range K, if P k ρ then m ρ else 0 := by
    intro ρ hρ
    have him := abs_le.mp (hS ρ hρ).2.2
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (ρ.im + T + 1) / 2 := ⟨_, rfl⟩
    have e : 2 * a = ρ.im + T + 1 := by rw [ha]; ring
    have ha0 : 0 ≤ a := by linarith [him.1]
    have h1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0
    have h2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
    have hc : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have hmem : ⌊a⌋₊ ∈ Finset.range K := by
      rw [Finset.mem_range, hK]
      have : (⌊a⌋₊ : ℝ) < ⌈T⌉₊ + 1 := by linarith [him.2]
      exact_mod_cast this
    have hPk : P ⌊a⌋₊ ρ := by
      simp only [hP, ht]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc m ρ = (if P ⌊a⌋₊ ρ then m ρ else 0) := by rw [if_pos hPk]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if P k ρ then m ρ else 0)
          (fun k _ => by
            split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl) hmem
  have hKle : (K : ℝ) ≤ T + 2 := by
    have hc : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [hK]; push_cast; linarith
  show ∑ ρ ∈ S, m ρ ≤ _
  calc ∑ ρ ∈ S, m ρ
      ≤ ∑ ρ ∈ S, ∑ k ∈ Finset.range K, if P k ρ then m ρ else 0 := Finset.sum_le_sum hcover
    _ = ∑ k ∈ Finset.range K, ∑ ρ ∈ S.filter (P k), m ρ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => (Finset.sum_filter _ _).symm)
    _ ≤ ∑ k ∈ Finset.range K, (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) :=
        Finset.sum_le_sum hwin
    _ = K * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) :=
        mul_le_mul_of_nonneg_right hKle hB

theorem W4F_total (q : ℕ) [NeZero q] (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hA : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ) (S : Finset ℂ),
      (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (T : ℝ) (hT : 2 ≤ T) (S : DirichletCharacter ℂ q → Finset ℂ)
    (hS : ∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ T) :
    ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      (q : ℝ) * ((T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : 0 ≤ (T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) := by
    have : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    positivity
  calc ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ)
      ≤ ∑ _χ : DirichletCharacter ℂ q,
          (T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁) :=
        Finset.sum_le_sum (fun χ _ => W4F_per_char q χ C₁ hC₁ (hA χ) T hT (S χ) (hS χ))
    _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
          ((T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁)) := by simp
    _ ≤ (q : ℝ) * ((T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁)) := by
        apply mul_le_mul_of_nonneg_right _ hB
        have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        rw [h1]
        exact_mod_cast Nat.totient_le q

theorem W4F_crude (q : ℕ) [NeZero q] (C₁ : ℝ) (hC₁ : 0 < C₁) (T : ℝ) (hT : 2 ≤ T) :
    (q : ℝ) * ((T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁)) ≤
      10 * C₁ * ((q : ℝ) * T) * Real.log ((q : ℝ) * T) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hx : 2 ≤ (q : ℝ) * T := by nlinarith
  have hl2 : Real.log 2 ≤ Real.log ((q : ℝ) * T) := Real.log_le_log (by norm_num) hx
  have hl2' := Real.log_two_gt_d9
  have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have h4 : Real.log ((q : ℝ) * (T + 4)) ≤ 3 * Real.log ((q : ℝ) * T) := by
    have : Real.log ((q : ℝ) * (T + 4)) ≤ Real.log (3 * ((q : ℝ) * T)) :=
      Real.log_le_log (mul_pos (by linarith) (by linarith)) (by nlinarith)
    rw [Real.log_mul (x := 3) (y := (q : ℝ) * T) (by norm_num) (ne_of_gt (by nlinarith))] at this
    linarith
  set L := Real.log ((q : ℝ) * T)
  have h5 : C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁ ≤ 5 * C₁ * L := by
    have := mul_le_mul_of_nonneg_left h4 hC₁.le
    nlinarith
  have hq0 : (0 : ℝ) ≤ q := by linarith
  calc (q : ℝ) * ((T + 2) * (C₁ * Real.log ((q : ℝ) * (T + 4)) + C₁))
      ≤ (q : ℝ) * ((2 * T) * (5 * C₁ * L)) := by
        apply mul_le_mul_of_nonneg_left _ hq0
        apply mul_le_mul (by linarith) h5 (by
          have := Real.log_nonneg (show (1:ℝ) ≤ (q:ℝ)*(T+4) by nlinarith)
          positivity) (by linarith)
    _ = 10 * C₁ * ((q : ℝ) * T) * L := by ring

theorem W4_of
    (hA : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (S : Finset ℂ), (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 1) →
    ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      C₁ * Real.log ((q : ℝ) * (|t| + 2)) + C₁)
    (hC : ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 5 / 6 ≤ σ → 10000 ≤ (q : ℝ) * T →
      ∀ S : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        ∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
          C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D)
    (hE : ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : Finset ℂ, (∀ ρ ∈ S, (1 : DirichletCharacter ℂ q).LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ ρ ∈ S, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) :
    ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D := by
  obtain ⟨C₁, hC₁, hA⟩ := hA
  obtain ⟨CC, DC, hCC, hC⟩ := hC
  obtain ⟨CE, DE, hCE, hE⟩ := hE
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D, hDC, hDE, hD1⟩ : ∃ D : ℝ, DC ≤ D ∧ DE ≤ D ∧ 1 ≤ D :=
    ⟨max DC (max DE 1), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have pc : 0 < CC * Real.log 2 ^ (DC - D) := mul_pos hCC (Real.rpow_pos_of_pos hl0 _)
  have pe : 0 < CE * Real.log 2 ^ (DE - D) := mul_pos hCE (Real.rpow_pos_of_pos hl0 _)
  have pb : 0 < 10000 * (10 * C₁) * Real.log 2 ^ (1 - D) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hl0 _)
  refine ⟨CC * Real.log 2 ^ (DC - D) + CE * Real.log 2 ^ (DE - D) +
    10000 * (10 * C₁) * Real.log 2 ^ (1 - D), D, by positivity, ?_⟩
  intro q _ T σ hT hσ S hS
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hx2 : 2 ≤ (q : ℝ) * T := by nlinarith
  have hx1 : 1 ≤ (q : ℝ) * T := by linarith
  have hL : Real.log 2 ≤ Real.log ((q : ℝ) * T) := Real.log_le_log (by norm_num) hx2
  have hL0 : 0 < Real.log ((q : ℝ) * T) := lt_of_lt_of_le hl0 hL
  have hxe : 0 < ((q : ℝ) * T) ^ (6 * (1 - σ)) := Real.rpow_pos_of_pos (by linarith) _
  have hLD : 0 < Real.log ((q : ℝ) * T) ^ D := Real.rpow_pos_of_pos hL0 _
  have hG : 0 < ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D := mul_pos hxe hLD
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ q => ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ))
    (Finset.mem_univ 1)
  rw [← hsplit]

  have hprin : ∑ ρ ∈ S 1, ((analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ).toNat : ℝ) ≤
      (CE * Real.log 2 ^ (DE - D)) *
        (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by
    refine (hE q T σ hT hσ (S 1) (hS 1)).trans ?_
    have := W4F_Lpow DE D _ hDE hL
    calc CE * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ DE
        = (CE * ((q : ℝ) * T) ^ (6 * (1 - σ))) * Real.log ((q : ℝ) * T) ^ DE := by ring
      _ ≤ (CE * ((q : ℝ) * T) ^ (6 * (1 - σ))) *
            (Real.log 2 ^ (DE - D) * Real.log ((q : ℝ) * T) ^ D) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

  have hnp : ∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ S χ,
      ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
      (CC * Real.log 2 ^ (DC - D) + 10000 * (10 * C₁) * Real.log 2 ^ (1 - D)) *
        (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by
    by_cases hs1 : 1 < σ
    · have : ∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ S χ,
          ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro χ hχ
        apply Finset.sum_eq_zero
        intro ρ hρ
        exfalso
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
          (Or.inl (Finset.mem_erase.mp hχ).1) (by linarith [(hS χ ρ hρ).2.1]) (hS χ ρ hρ).1
      rw [this]
      positivity
    · have hs1' : σ ≤ 1 := not_lt.mp hs1
      by_cases hcase : 5 / 6 ≤ σ ∧ 10000 ≤ (q : ℝ) * T
      · refine (hC q T σ hT hcase.1 hcase.2 S hS).trans ?_
        have := W4F_Lpow DC D _ hDC hL
        have h2 : CC * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ DC ≤
            (CC * Real.log 2 ^ (DC - D)) *
              (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by
          calc CC * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ DC
              = (CC * ((q : ℝ) * T) ^ (6 * (1 - σ))) * Real.log ((q : ℝ) * T) ^ DC := by ring
            _ ≤ (CC * ((q : ℝ) * T) ^ (6 * (1 - σ))) *
                  (Real.log 2 ^ (DC - D) * Real.log ((q : ℝ) * T) ^ D) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
        have h3 : 0 ≤ 10000 * (10 * C₁) * Real.log 2 ^ (1 - D) *
            (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by positivity
        nlinarith
      · have hxe1 : (q : ℝ) * T ≤ 10000 * ((q : ℝ) * T) ^ (6 * (1 - σ)) := by
          by_cases h56 : 5 / 6 ≤ σ
          · have hlt : (q : ℝ) * T < 10000 := by
              by_contra h; exact hcase ⟨h56, not_lt.mp h⟩
            have : 1 ≤ ((q : ℝ) * T) ^ (6 * (1 - σ)) := Real.one_le_rpow hx1 (by linarith)
            linarith
          · have : ((q : ℝ) * T) ^ (1 : ℝ) ≤ ((q : ℝ) * T) ^ (6 * (1 - σ)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            rw [Real.rpow_one] at this
            linarith
        have hnn : ∑ χ ∈ Finset.univ.erase 1, ∑ ρ ∈ S χ,
            ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
            ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
        have htot := W4F_total q C₁ hC₁ (fun χ t S' h => hA q χ t S' h) T hT S
          (fun χ ρ hρ => ⟨(hS χ ρ hρ).1, by linarith [(hS χ ρ hρ).2.1], (hS χ ρ hρ).2.2⟩)
        have hcr := W4F_crude q C₁ hC₁ T hT
        have hL1 := W4F_Lpow 1 D _ hD1 hL
        rw [Real.rpow_one] at hL1
        have h4 : 10 * C₁ * ((q : ℝ) * T) * Real.log ((q : ℝ) * T) ≤
            10000 * (10 * C₁) * Real.log 2 ^ (1 - D) *
              (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by
          calc 10 * C₁ * ((q : ℝ) * T) * Real.log ((q : ℝ) * T)
              ≤ 10 * C₁ * (10000 * ((q : ℝ) * T) ^ (6 * (1 - σ))) * Real.log ((q : ℝ) * T) := by
                gcongr
            _ ≤ 10 * C₁ * (10000 * ((q : ℝ) * T) ^ (6 * (1 - σ))) *
                  (Real.log 2 ^ (1 - D) * Real.log ((q : ℝ) * T) ^ D) :=
                mul_le_mul_of_nonneg_left hL1 (by positivity)
            _ = _ := by ring
        have h3 : 0 ≤ CC * Real.log 2 ^ (DC - D) *
            (((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) := by positivity
        nlinarith
  nlinarith
end

theorem P2_solution : ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D :=
  W4_of W4A_local (W4C_count W4A_local W4B_detect W4D_hybrid) W4E_principal

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1.H2 := P2_solution
