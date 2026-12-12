import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

namespace BealLayers

namespace SmallConductorProof

/-
Proof of the classical result adapted from catalan-lean4 by Yao Xu.
Copyright 2026 Yao Xu. Source: https://github.com/cadamcat/catalan-lean4/tree/4bf1f742eb341decbdfc59ec56e1616f4d13e33b
These 127 modules have been flattened and namespaced for Left to Solve, with imports,
file-level checker options, and report commands removed. The Beal corollaries are additions.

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

/- Adapted from Catalan.Height.Basic. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

def logHeight (a : L) : ℝ :=
  (Module.finrank ℚ L : ℝ)⁻¹ *
    ((∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (max (w a) 1)) +
      ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1))

lemma logHeight_eq_normalized (a : L) :
    logHeight a = (Module.finrank ℚ L : ℝ)⁻¹ * Height.logHeight₁ a := by
  unfold logHeight
  rw [NumberField.logHeight₁_eq]
  simp_rw [Real.posLog_eq_log_max_one (apply_nonneg _ _), max_comm]

lemma height_pow (a : L) (n : ℕ) :
    logHeight (a ^ n) = (n : ℝ) * logHeight a := by
  rw [logHeight_eq_normalized, logHeight_eq_normalized, Height.logHeight₁_pow]
  ring

lemma height_inv (a : L) : logHeight a⁻¹ = logHeight a := by
  rw [logHeight_eq_normalized, logHeight_eq_normalized, Height.logHeight₁_inv]

lemma height_sub_le (a b : L) :
    logHeight (a - b) ≤ logHeight a + logHeight b + Real.log 2 := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have h := Height.logHeight₁_sub_le a b
  rw [NumberField.totalWeight_eq_finrank] at h
  have hs := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
  rw [logHeight_eq_normalized, logHeight_eq_normalized, logHeight_eq_normalized]
  calc
    (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ (a - b) ≤
        (↑(Module.finrank ℚ L))⁻¹ *
          (↑(Module.finrank ℚ L) * Real.log 2 + Height.logHeight₁ a +
            Height.logHeight₁ b) := hs
    _ = (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ a +
        (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ b + Real.log 2 := by
      field_simp
      ring

lemma height_div_le (a b : L) :
    logHeight (a / b) ≤ logHeight a + logHeight b := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have h := Height.logHeight₁_mul_le a b⁻¹
  rw [Height.logHeight₁_inv] at h
  rw [div_eq_mul_inv]
  have hs := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
  rw [logHeight_eq_normalized, logHeight_eq_normalized, logHeight_eq_normalized]
  simpa [mul_add, mul_assoc, add_assoc] using hs

lemma height_one : logHeight (1 : L) = 0 := by
  rw [logHeight_eq_normalized, Height.logHeight₁_one]
  simp

lemma height_intCast (x : ℤ) (hx : x ≠ 0) :
    logHeight (x : L) = Real.log (|x| : ℝ) := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have hheight :
      Height.logHeight₁ (x : L) = (Module.finrank ℚ L : ℝ) * Real.log (|x| : ℝ) := by
    rw [NumberField.logHeight₁_eq]
    have hpos (w : InfinitePlace L) :
        (w (x : L)).posLog = Real.log (max (w (x : L)) 1) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg w (x : L)), max_comm]
    have hposf (v : FinitePlace L) :
        (v (x : L)).posLog = Real.log (max (v (x : L)) 1) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg v (x : L)), max_comm]
    simp_rw [hpos, hposf]
    have harch (w : InfinitePlace L) :
        (w.mult : ℝ) * Real.log (max (w (x : L)) 1) =
          (w.mult : ℝ) * Real.log (|x| : ℝ) := by
      have hcast : (1 : ℝ) ≤ (|x| : ℝ) := by
        exact_mod_cast Int.one_le_abs hx
      rw [NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs, max_eq_left hcast]
    have hfin (v : FinitePlace L) : Real.log (max (v (x : L)) 1) = 0 := by
      have hv : IsNonarchimedean (v : L → ℝ) := NumberField.FinitePlace.add_le v
      have hle : v (x : L) ≤ 1 := IsNonarchimedean.apply_intCast_le_one hv
      rw [max_eq_right hle, Real.log_one]
    simp_rw [harch]
    rw [finsum_eq_zero_of_forall_eq_zero hfin]
    rw [← Finset.sum_mul]
    have hsum : (∑ w : InfinitePlace L, (w.mult : ℝ)) =
        (Module.finrank ℚ L : ℝ) := by
      rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    rw [hsum]
    simp
  rw [logHeight_eq_normalized, hheight]
  field_simp

lemma height_root_unity (a : L) (n : ℕ) (hn : 0 < n) (ha : a ^ n = 1) :
    logHeight a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

end Catalan
end
end

/- Adapted from Catalan.Height.Projective. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_projective_integral_le (a b : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (hai : IsIntegral ℤ a) (hbi : IsIntegral ℤ b)
    (C : ℝ) (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace L, max (w a) (w b) ≤ C) :
    logHeight (a / b) ≤ Real.log C := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hquot : a / b ≠ 0 := div_ne_zero ha hb
  have hvec : (![a, b] : Fin 2 → L) ≠ 0 := by
    intro hz
    have he : a = 0 := by simpa using congrFun hz 0
    exact hquot (by rw [he, zero_div])
  have hsup (v : L → ℝ) : (⨆ i : Fin 2, v (![a, b] i)) = max (v a) (v b) := by
    have he : (fun i : Fin 2 => v (![a, b] i)) = ![v a, v b] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    apply eq_of_forall_ge_iff
    simp [ciSup_le_iff, Fin.forall_fin_two]
  have hfinite (v : FinitePlace L) : max (v a) (v b) ≤ 1 := by
    apply max_le
    · rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L v.maximalIdeal (⟨a, hai⟩ : 𝓞 L)
    · rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L v.maximalIdeal (⟨b, hbi⟩ : 𝓞 L)
  have hfin : 0 ≤ (∏ᶠ v : FinitePlace L, max (v a) (v b)) ∧
      (∏ᶠ v : FinitePlace L, max (v a) (v b)) ≤ 1 := by
    apply finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    · exact ⟨zero_le_one, le_rfl⟩
    · intro x y hx hy
      exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
    · intro v
      exact ⟨(apply_nonneg v a).trans (le_max_left _ _), hfinite v⟩
  have hinf : (∏ w : InfinitePlace L, max (w a) (w b) ^ w.mult) ≤
      C ^ Module.finrank ℚ L := by
    calc
      _ ≤ ∏ w : InfinitePlace L, C ^ w.mult := by
        apply Finset.prod_le_prod
        · intro w _
          exact pow_nonneg ((apply_nonneg w a).trans (le_max_left _ _)) _
        · intro w _
          exact pow_le_pow_left₀ ((apply_nonneg w a).trans (le_max_left _ _)) (harch w) _
      _ = C ^ Module.finrank ℚ L := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hheight : Height.mulHeight₁ (a / b) ≤ C ^ Module.finrank ℚ L := by
    rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hvec]
    simp only [hsup]
    simpa only [mul_one] using mul_le_mul hinf hfin.2 hfin.1
      (pow_nonneg hC0 (Module.finrank ℚ L))
  have hlog : Height.logHeight₁ (a / b) ≤
      (Module.finrank ℚ L : ℝ) * Real.log C := by
    have he := Real.log_le_log (Height.mulHeight₁_pos (a / b)) hheight
    simpa only [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow] using he
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  rw [logHeight_eq_normalized]
  calc
    (Module.finrank ℚ L : ℝ)⁻¹ * Height.logHeight₁ (a / b) ≤
        (Module.finrank ℚ L : ℝ)⁻¹ * ((Module.finrank ℚ L : ℝ) * Real.log C) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hd.le)
    _ = Real.log C := by field_simp

end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.Basic. -/

section
/-! Shared cyclotomic definitions used in the Catalan proof.
The explicit `p` parameter in `G` and `R` is retained in their signatures. -/

open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

/-- Interface: the Galois group of K/Q; p is an explicit phantom parameter. -/
abbrev G (p : ℕ) (K : Type*) [Field K] [NumberField K] := K ≃ₐ[ℚ] K
/-- Interface: the integral group ring Z[G]. -/
abbrev R (p : ℕ) (K : Type*) [Field K] [NumberField K] := MonoidAlgebra ℤ (G p K)

section CyclotomicPrelude
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

/-- The fixed primitive p-th root used throughout the shared interface. -/
noncomputable def ζ : K := IsCyclotomicExtension.zeta p ℚ K

lemma ζ_spec : IsPrimitiveRoot (ζ p K) p :=
  IsCyclotomicExtension.zeta_spec p ℚ K

/-- Interface: sigma_a sends a p-th root of unity to its a-th power. -/
noncomputable def σ (a : (ZMod p)ˣ) : G p K := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm a

lemma σ_apply_ζ (a : (ZMod p)ˣ) :
    σ p K a (ζ p K) = ζ p K ^ (a : ZMod p).val := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  simpa only [σ, MulEquiv.apply_symm_apply] using
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K
      ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm a) (ζ_spec p K).pow_eq_one

lemma σ_mul (a b : (ZMod p)ˣ) : σ p K (a * b) = σ p K a * σ p K b := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_mul a b

lemma σ_bijective : Function.Bijective (σ p K) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.bijective

/-- The automorphism corresponding to minus one modulo p. -/
noncomputable def ι : G p K := σ p K (-1)

/-- Interface: Theta_k = sum_a floor(a*k/p) sigma_a^(-1). -/
noncomputable def ΘS (k : ℕ) : R p K :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single (σ p K a)⁻¹
    ((((a : ZMod p).val * k : ℕ) / p : ℕ) : ℤ)

/-- Interface: p*theta = sum_a a sigma_a^(-1). -/
noncomputable def pθ : R p K :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single (σ p K a)⁻¹
    (((a : ZMod p).val : ℕ) : ℤ)

/-- The `ℤ`-span generated by all natural-index values and `pθ`. -/
def stickSpan : Submodule ℤ (R p K) :=
  Submodule.span ℤ (Set.range (ΘS p K) ∪ {pθ p K})
end CyclotomicPrelude

end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.Elements. -/

section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma cyclotomic_degree : Module.finrank ℚ K = p - 1 := by
  rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) K
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)]
  simpa only [pow_one, Nat.sub_self, pow_zero, one_mul] using
    (Nat.totient_prime_pow (Fact.out : p.Prime) (show 0 < (1 : ℕ) by decide))

lemma embedding_isComplex (hp2 : p ≠ 2) (φ : K →+* ℂ) :
    (InfinitePlace.mk φ).IsComplex := by
  have hprime : p.Prime := Fact.out
  have hpgt : 2 < p := by
    have hpge : 2 ≤ p := hprime.two_le
    omega
  letI : NumberField.IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex K hpgt
  exact InfinitePlace.isComplex_mk_iff.mpr
    (NumberField.IsTotallyComplex.complexEmbedding_not_isReal φ)

lemma norm_conj_zeta (φ : K →+* ℂ) (τ : G p K) :
    ‖φ (τ (ζ p K))‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one
  · rw [← map_pow, ← map_pow, (ζ_spec p K).pow_eq_one, map_one, map_one]
  · exact (Fact.out : p.Prime).ne_zero

lemma x_sub_ζ_ne_zero (x : ℤ) (hp2 : p ≠ 2) :
    (x : K) - ζ p K ≠ 0 := by
  intro hzero
  have hxζ : (x : K) = ζ p K := sub_eq_zero.mp hzero
  have hxpK : (x : K) ^ p = (1 : K) := by
    rw [hxζ, (ζ_spec p K).pow_eq_one]
  have hxp : x ^ p = (1 : ℤ) := by
    exact_mod_cast hxpK
  have hprime : p.Prime := Fact.out
  have hpodd : Odd p := hprime.odd_of_ne_two hp2
  have hxone : x = 1 := hpodd.pow_injective (by simpa using hxp)
  have hζone : ζ p K = 1 := by
    rw [← hxζ]
    exact_mod_cast hxone
  exact (ζ_spec p K).ne_one hprime.one_lt hζone

lemma integral_conj_zeta (τ : G p K) : IsIntegral ℤ (τ (ζ p K)) := by
  have hprime : p.Prime := Fact.out
  apply IsIntegral.of_pow (R := ℤ) (n := p) hprime.pos
  have hpow : (τ (ζ p K)) ^ p = (1 : K) := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  simpa [hpow] using (isIntegral_one : IsIntegral ℤ (1 : K))

end Cyclotomic
end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.GroupRing. -/

section
/-! Integral group-ring weight, size and exponentiation on field units. -/

open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
section Definitions
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

/-- Bilu (2005), equation (1): w(Theta) = sum of its integer coefficients. -/
def weight (Θ : R p K) : ℤ := Θ.coeff.sum fun _ m => m

/-- Bilu (2005), section 2 following (1): size(Theta) = sum |m_sigma|. -/
def size (Θ : R p K) : ℤ := Θ.coeff.sum fun _ m => |m|

/-- Bilu (2005), section 2: the action of an automorphism on K^*. -/
def actUnit (τ : G p K) : Kˣ →* Kˣ :=
  Units.map τ.toRingEquiv.toRingHom.toMonoidHom

/-- Bilu (2005), section 4: a^Theta = product sigma(a)^(m_sigma). -/
def upow (a : Kˣ) (Θ : R p K) : Kˣ :=
  Θ.coeff.prod fun τ m => (actUnit p K τ a) ^ m

end Definitions

section Algebra
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

local instance : Fintype (G p K) := Fintype.ofFinite _

lemma weight_eq_sum (Θ : R p K) :
    weight p K Θ = ∑ τ : G p K, Θ.coeff τ := by
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

lemma size_eq_sum (Θ : R p K) :
    size p K Θ = ∑ τ : G p K, |Θ.coeff τ| := by
  exact Finsupp.sum_fintype _ _ (fun _ => abs_zero)

lemma weight_zero : weight p K (0 : R p K) = 0 := by
  simp only [weight, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

lemma size_zero : size p K (0 : R p K) = 0 := by
  simp only [size, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

lemma weight_add (Θ Ψ : R p K) :
    weight p K (Θ + Ψ) = weight p K Θ + weight p K Ψ := by
  simp only [weight_eq_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finset.sum_add_distrib]

lemma weight_neg (Θ : R p K) : weight p K (-Θ) = -weight p K Θ := by
  simp only [weight_eq_sum, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    Finset.sum_neg_distrib]

lemma weight_sub (Θ Ψ : R p K) :
    weight p K (Θ - Ψ) = weight p K Θ - weight p K Ψ := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]

lemma size_nonneg (Θ : R p K) : 0 ≤ size p K Θ := by
  rw [size_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma size_neg (Θ : R p K) : size p K (-Θ) = size p K Θ := by
  simp only [size_eq_sum, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, abs_neg]

lemma size_add_le (Θ Ψ : R p K) :
    size p K (Θ + Ψ) ≤ size p K Θ + size p K Ψ := by
  simp only [size_eq_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

lemma size_sub_le (Θ Ψ : R p K) :
    size p K (Θ - Ψ) ≤ size p K Θ + size p K Ψ := by
  simpa only [sub_eq_add_neg, size_neg] using size_add_le p K Θ (-Ψ)

lemma abs_coeff_le_size (Θ : R p K) (τ : G p K) :
    |Θ.coeff τ| ≤ size p K Θ := by
  rw [size_eq_sum]
  exact Finset.single_le_sum (f := fun τ : G p K => |Θ.coeff τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)

lemma size_eq_zero_iff (Θ : R p K) : size p K Θ = 0 ↔ Θ = 0 := by
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    have ht := abs_coeff_le_size p K Θ τ
    rw [h] at ht
    have hz : |Θ.coeff τ| = 0 := le_antisymm ht (abs_nonneg _)
    simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using abs_eq_zero.mp hz
  · rintro rfl
    exact size_zero p K

/-- Bilu (2005), section 2: Theta^+ has coefficients max(m_sigma,0). -/
def posPart (Θ : R p K) : R p K :=
  MonoidAlgebra.ofCoeff (Θ.coeff.mapRange (fun m : ℤ => max m 0) (by norm_num))

/-- Bilu (2005), section 2: Theta^- has coefficients max(-m_sigma,0). -/
def negPart (Θ : R p K) : R p K :=
  MonoidAlgebra.ofCoeff (Θ.coeff.mapRange (fun m : ℤ => max (-m) 0) (by norm_num))

lemma part_identities (Θ : R p K) :
    Θ = posPart p K Θ - negPart p K Θ ∧
    size p K Θ = size p K (posPart p K Θ) + size p K (negPart p K Θ) ∧
    weight p K Θ = size p K (posPart p K Θ) - size p K (negPart p K Θ) := by
  have hp (τ : G p K) : (posPart p K Θ).coeff τ = max (Θ.coeff τ) 0 := rfl
  have hn (τ : G p K) : (negPart p K Θ).coeff τ = max (-Θ.coeff τ) 0 := rfl
  have hpoint (τ : G p K) :
      |Θ.coeff τ| = |max (Θ.coeff τ) 0| + |max (-Θ.coeff τ) 0| ∧
      Θ.coeff τ = |max (Θ.coeff τ) 0| - |max (-Θ.coeff τ) 0| := by
    rw [abs_of_nonneg (le_max_right (Θ.coeff τ) 0),
      abs_of_nonneg (le_max_right (-Θ.coeff τ) 0)]
    rcases le_total 0 (Θ.coeff τ) with h | h
    · rw [abs_of_nonneg h]; constructor <;> omega
    · rw [abs_of_nonpos h]; constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    change Θ.coeff τ = max (Θ.coeff τ) 0 - max (-Θ.coeff τ) 0
    omega
  · rw [size_eq_sum, size_eq_sum, size_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hp, hn]
    exact (hpoint τ).1
  · rw [weight_eq_sum, size_eq_sum, size_eq_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hp, hn]
    exact (hpoint τ).2

lemma max_part_size (Θ : R p K) :
    (max (size p K (posPart p K Θ)) (size p K (negPart p K Θ)) : ℝ) =
      ((size p K Θ : ℝ) + |(weight p K Θ : ℝ)|) / 2 := by
  obtain ⟨_, hs, hw⟩ := part_identities p K Θ
  have hs' : (size p K Θ : ℝ) =
      (size p K (posPart p K Θ) : ℝ) + (size p K (negPart p K Θ) : ℝ) := by
    exact_mod_cast hs
  have hw' : (weight p K Θ : ℝ) =
      (size p K (posPart p K Θ) : ℝ) - (size p K (negPart p K Θ) : ℝ) := by
    exact_mod_cast hw
  rcases le_total (size p K (posPart p K Θ)) (size p K (negPart p K Θ)) with h | h
  · rw [max_eq_right (show (size p K (posPart p K Θ) : ℝ) ≤ size p K (negPart p K Θ) by exact_mod_cast h)]
    have hn : (weight p K Θ : ℝ) ≤ 0 := by
      exact_mod_cast (show weight p K Θ ≤ 0 by omega)
    rw [abs_of_nonpos hn]
    linarith
  · rw [max_eq_left (show (size p K (negPart p K Θ) : ℝ) ≤ size p K (posPart p K Θ) by exact_mod_cast h)]
    have hn : (0 : ℝ) ≤ weight p K Θ := by
      exact_mod_cast (show 0 ≤ weight p K Θ by omega)
    rw [abs_of_nonneg hn]
    linarith

lemma aug_size_lt_two (Θ : R p K) (hw : weight p K Θ = 0)
    (hs : (size p K Θ : ℝ) < 2) : Θ = 0 := by
  rcases part_identities p K Θ with ⟨_, hspl, hwpl⟩
  have hp := size_nonneg p K (posPart p K Θ)
  have hn := size_nonneg p K (negPart p K Θ)
  have hs' : size p K Θ < 2 := by exact_mod_cast hs
  apply (size_eq_zero_iff p K Θ).mp
  omega

-- candidate for Mathlib upstream
lemma finite_size_ball (r : ℝ) :
    Set.Finite {Θ : R p K | (size p K Θ : ℝ) ≤ r} := by
  classical
  let N : ℤ := ⌊r⌋
  let B := {m : ℤ // m ∈ Set.Icc (-N) N}
  let : Fintype B := (Set.finite_Icc (-N) N).fintype
  let S := {Θ : R p K | (size p K Θ : ℝ) ≤ r}
  have hb (Θ : S) (τ : G p K) : |Θ.val.coeff τ| ≤ N := by
    apply le_trans (abs_coeff_le_size p K Θ.val τ)
    exact Int.le_floor.mpr Θ.property
  let f : S → (G p K → B) := fun Θ τ =>
    ⟨Θ.val.coeff τ, (abs_le.mp (hb Θ τ))⟩
  have hf : Function.Injective f := by
    intro Θ Ψ h
    apply Subtype.ext
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    exact congrArg Subtype.val (congrFun h τ)
  let : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

lemma upow_fintype (a : Kˣ) (Θ : R p K) :
    upow p K a Θ = ∏ τ : G p K, (actUnit p K τ a) ^ (Θ.coeff τ) := by
  exact Finsupp.prod_fintype _ _ (fun _ => zpow_zero _)

lemma upow_zero (a : Kˣ) : upow p K a (0 : R p K) = 1 := by
  simp only [upow, MonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

lemma upow_add (a : Kˣ) (Θ Ψ : R p K) :
    upow p K a (Θ + Ψ) = upow p K a Θ * upow p K a Ψ := by
  unfold upow
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _)
    (fun _ _ _ => zpow_add _ _ _)

/-- Bilu (2005), section 4: the group-ring exponent is additive-to-multiplicative. -/
def upowAddHom (a : Kˣ) : R p K →+ Additive Kˣ where
  toFun Θ := Additive.ofMul (upow p K a Θ)
  map_zero' := upow_zero p K a
  map_add' := upow_add p K a

lemma upow_neg (a : Kˣ) (Θ : R p K) :
    upow p K a (-Θ) = (upow p K a Θ)⁻¹ := by
  exact (upowAddHom p K a).map_neg Θ

lemma upow_single (a : Kˣ) (τ : G p K) (m : ℤ) :
    upow p K a (MonoidAlgebra.single τ m) = (actUnit p K τ a) ^ m := by
  exact Finsupp.prod_single_index (zpow_zero _)

lemma actUnit_mul (σ τ : G p K) (a : Kˣ) :
    actUnit p K (σ * τ) a = actUnit p K σ (actUnit p K τ a) := by
  apply Units.ext
  rfl

lemma upow_base_one (Θ : R p K) : upow p K (1 : Kˣ) Θ = 1 := by
  simp only [upow_fintype, map_one, one_zpow, Finset.prod_const_one]

lemma upow_base_mul (a b : Kˣ) (Θ : R p K) :
    upow p K (a * b) Θ = upow p K a Θ * upow p K b Θ := by
  simp only [upow_fintype, map_mul, mul_zpow, Finset.prod_mul_distrib]

lemma upow_pow (a : Kˣ) (Θ : R p K) (n : ℕ) :
    upow p K (a ^ n) Θ = upow p K a Θ ^ n := by
  induction n with
  | zero => simp only [pow_zero, upow_base_one]
  | succ n ih => rw [pow_succ, upow_base_mul, ih, pow_succ]

lemma upow_mul_single_int (a : Kˣ) (σ : G p K) (m : ℤ) (Θ : R p K) :
    upow p K a (MonoidAlgebra.single σ m * Θ) =
      (actUnit p K σ (upow p K a Θ)) ^ m := by
  refine MonoidAlgebra.induction_linear Θ ?_ ?_ ?_
  · simp only [mul_zero, upow_zero, map_one, one_zpow]
  · intro Θ Ψ hΘ hΨ
    rw [mul_add, upow_add, hΘ, hΨ, upow_add, map_mul, mul_zpow]
  · intro τ n
    rw [MonoidAlgebra.single_mul_single, upow_single, upow_single, map_zpow,
      ← actUnit_mul, mul_comm m n, zpow_mul]

lemma upow_mul_single (a : Kˣ) (τ : G p K) (Θ : R p K) :
    upow p K a (MonoidAlgebra.single τ 1 * Θ) =
      actUnit p K τ (upow p K a Θ) := by
  simpa only [zpow_one] using upow_mul_single_int p K a τ 1 Θ

lemma upow_mul (a : Kˣ) (A Θ : R p K) :
    upow p K a (A * Θ) = upow p K (upow p K a Θ) A := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · simp only [zero_mul, upow_zero]
  · intro A B hA hB
    rw [add_mul, upow_add, hA, hB, upow_add]
  · intro τ m
    rw [upow_mul_single_int, upow_single]

end Algebra


end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.UnitPowers. -/

section
/-! Prime-power injectivity for units in a prime cyclotomic field. -/
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma qtorsion_trivial (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (a : Kˣ) (ha : a ^ q = 1) : a = 1 := by
  have hq : q.Prime := Fact.out
  have hpow : (a : K) ^ q = 1 := by
    exact congrArg (fun u : Kˣ => (u : K)) ha
  have hdiv : orderOf (a : K) ∣ q := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hq).mp hdiv with horder | horder
  · apply Units.ext
    have h := pow_orderOf_eq_one (a : K)
    simpa only [horder, pow_one, Units.val_one] using h
  · have hroot : IsPrimitiveRoot (a : K) q := by
      rw [← horder]
      exact IsPrimitiveRoot.orderOf (a : K)
    have hd : q ∣ 2 * p := hroot.dvd_of_isCyclotomicExtension p hq.ne_zero
    exfalso
    rcases hq.dvd_mul.mp hd with htwo | hp
    · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
      · exact hq.ne_one h
      · exact hq2 h
    · rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hp with h | h
      · exact hq.ne_one h
      · exact hpq h.symm

lemma unit_pow_injective (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Injective (fun a : Kˣ => a ^ q) := by
  intro a b hab
  change a ^ q = b ^ q at hab
  have h : (a / b) ^ q = 1 := by rw [div_pow, hab, div_self']
  exact div_eq_one.mp (qtorsion_trivial p K q hpq hq2 (a / b) h)


local instance unitPowersFintypeG : Fintype (G p K) := Fintype.ofFinite _

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
lemma map_upow (φ : K →+* ℂ) (a : Kˣ) (Θ : R p K) :
    φ ((upow p K a Θ : Kˣ) : K) =
      ∏ τ : G p K, (φ (τ (a : K))) ^ (Θ.coeff τ) := by
  classical
  rw [upow_fintype]
  change φ ((Units.coeHom K) (∏ τ : G p K, actUnit p K τ a ^ Θ.coeff τ)) = _
  rw [map_prod]
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro τ _
  change φ ((actUnit p K τ a ^ Θ.coeff τ : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  rfl

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.Ideal. -/

section
/-! The Mihăilescu ideal and its augmentation subgroup, without height assumptions. -/
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
section BaseElement
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- The nonzero field element x−ζ, represented as a unit. -/
def xmζ (x : ℤ) (hp2 : p ≠ 2) : Kˣ :=
  Units.mk0 _ (x_sub_ζ_ne_zero p K x hp2)
end BaseElement

section MihIdeal
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

/-- Bilu (2005), section 4, Definition: I_M={Theta : (x-zeta)^Theta is a q-th power}. -/
def mihIdeal (hp2 : p ≠ 2) : Ideal (R p K) where
  carrier := {Θ | ∃ b : Kˣ, upow p K (xmζ p K x hp2) Θ = b ^ q}
  zero_mem' := by
    refine ⟨1, ?_⟩
    rw [upow_zero, one_pow]
  add_mem' := by
    rintro Θ Ψ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [upow_add, ha, hb, mul_pow]
  smul_mem' := by
    rintro A Θ ⟨b, hb⟩
    change ∃ c : Kˣ, upow p K (xmζ p K x hp2) (A * Θ) = c ^ q
    refine ⟨upow p K b A, ?_⟩
    rw [upow_mul, hb, upow_pow]

/-- Bilu (2005), section 2 and section 4: I_M^aug, as an additive subgroup. -/
def mihAug (hp2 : p ≠ 2) : AddSubgroup (R p K) where
  carrier := {Θ | Θ ∈ mihIdeal p K q x hp2 ∧ weight p K Θ = 0}
  zero_mem' := ⟨(mihIdeal p K q x hp2).zero_mem, weight_zero p K⟩
  add_mem' := by
    rintro Θ Ψ ⟨hΘ, hwΘ⟩ ⟨hΨ, hwΨ⟩
    exact ⟨(mihIdeal p K q x hp2).add_mem hΘ hΨ,
      by rw [weight_add, hwΘ, hwΨ, add_zero]⟩
  neg_mem' := by
    rintro Θ ⟨hΘ, hwΘ⟩
    exact ⟨(mihIdeal p K q x hp2).neg_mem hΘ,
      by rw [weight_neg, hwΘ, neg_zero]⟩

/-- Bilu (2005), section 4: the real-radius augmented ball, using an integer size. -/
def augBall (hp2 : p ≠ 2) (r : ℝ) : Set (R p K) :=
  {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧ (size p K Θ : ℝ) ≤ r}

lemma finite_aug_ball (hp2 : p ≠ 2) (r : ℝ) :
    (augBall p K q x hp2 r).Finite := by
  exact (finite_size_ball p K r).subset (fun _ h => h.2.2)

/-- Bilu (2005), section 4.2: a chosen q-th root; uniqueness is proved separately. -/
def alpha (hp2 : p ≠ 2) (Θ : mihIdeal p K q x hp2) : Kˣ :=
  Classical.choose Θ.property

lemma alpha_pow (hp2 : p ≠ 2) (Θ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 Θ ^ q = upow p K (xmζ p K x hp2) Θ.val := by
  exact (Classical.choose_spec Θ.property).symm

lemma alpha_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    alpha p K q x hp2 0 = 1 := by
  apply unit_pow_injective p K q hpq hq2
  dsimp only
  rw [alpha_pow, one_pow]
  exact upow_zero p K _

lemma alpha_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ Ψ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 (Θ + Ψ) = alpha p K q x hp2 Θ * alpha p K q x hp2 Ψ := by
  apply unit_pow_injective p K q hpq hq2
  dsimp only
  rw [alpha_pow, mul_pow, alpha_pow, alpha_pow]
  exact upow_add p K _ Θ.val Ψ.val

/-- Bilu (2005), section 4.2: alpha is an additive-to-multiplicative group homomorphism. -/
def alphaHom (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    (mihIdeal p K q x hp2) →+ Additive Kˣ where
  toFun Θ := Additive.ofMul (alpha p K q x hp2 Θ)
  map_zero' := alpha_zero p K q x hp2 hpq hq2
  map_add' := alpha_add p K q x hp2 hpq hq2

lemma alpha_neg (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 (-Θ) = (alpha p K q x hp2 Θ)⁻¹ := by
  exact (alphaHom p K q x hp2 hpq hq2).map_neg Θ

end MihIdeal

section Embedding
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance mihIdealFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma map_upow_xmζ (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K) :
    φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) =
      ∏ τ : G p K, ((x : ℂ) - φ (τ (ζ p K))) ^ (Θ.coeff τ) := by
  rw [map_upow]
  apply Finset.prod_congr rfl
  intro τ _
  congr 1
  change φ (τ ((x : K) - ζ p K)) = (x : ℂ) - φ (τ (ζ p K))
  simp only [map_sub, map_intCast]

end Embedding
end Catalan
end
end

/- Adapted from Catalan.Mihailescu.PositiveProducts. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance instPositiveProductsFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma upow_xmζ_eq_nat_prod (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) =
      ∏ τ : G p K, ((x : K) - τ (ζ p K)) ^ (Θ.coeff τ).toNat := by
  rw [upow_fintype]
  change (Units.coeHom K) (∏ τ, actUnit p K τ (xmζ p K x hp2) ^ Θ.coeff τ) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro τ _
  change (((actUnit p K τ (xmζ p K x hp2)) ^ Θ.coeff τ : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (hΘ τ), zpow_natCast]
  congr 1
  change τ ((x : K) - ζ p K) = (x : K) - τ (ζ p K)
  simp only [map_sub, map_intCast]

lemma integral_upow_xmζ_of_nonneg (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    IsIntegral ℤ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) := by
  rw [upow_xmζ_eq_nat_prod p K x hp2 Θ hΘ]
  apply IsIntegral.prod
  intro τ _
  exact ((isIntegral_intCast x).sub (integral_conj_zeta p K τ)).pow _

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
lemma sum_coeff_toNat_eq_size (Θ : R p K) (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    (∑ τ : G p K, (Θ.coeff τ).toNat : ℕ) = (size p K Θ).toNat := by
  have hs : (∑ τ : G p K, (Θ.coeff τ).toNat : ℕ) = size p K Θ := by
    push_cast
    rw [size_eq_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Int.toNat_of_nonneg (hΘ τ), abs_of_nonneg (hΘ τ)]
  exact_mod_cast congrArg Int.toNat hs

lemma infinitePlace_upow_xmζ_le (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) (w : InfinitePlace K) :
    w ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) ≤
      ((|x| : ℝ) + 1) ^ (size p K Θ).toNat := by
  rw [upow_xmζ_eq_nat_prod p K x hp2 Θ hΘ, map_prod]
  have hfactor (τ : G p K) : w ((x : K) - τ (ζ p K)) ≤ (|x| : ℝ) + 1 := by
    rw [← w.mk_embedding, InfinitePlace.apply]
    simp only [map_sub, map_intCast]
    simpa only [norm_conj_zeta, Complex.norm_intCast, Int.norm_eq_abs] using
      (norm_sub_le (x : ℂ) (w.embedding (τ (ζ p K))))
  calc
    (∏ τ : G p K, w (((x : K) - τ (ζ p K)) ^ (Θ.coeff τ).toNat)) ≤
        ∏ τ : G p K, ((|x| : ℝ) + 1) ^ (Θ.coeff τ).toNat := by
      apply Finset.prod_le_prod
      · intro τ _; positivity
      · intro τ _
        rw [map_pow]
        exact pow_le_pow_left₀ (apply_nonneg w _) (hfactor τ) _
    _ = ((|x| : ℝ) + 1) ^ (size p K Θ).toNat := by
      rw [Finset.prod_pow_eq_pow_sum, sum_coeff_toNat_eq_size p K Θ hΘ]

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.GroupRingHeight. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma prop44_height (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K) :
    logHeight ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) ≤
      (((size p K Θ : ℝ) + |(weight p K Θ : ℝ)|) / 2) *
        Real.log ((|x| : ℝ) + 1) := by
  let P := posPart p K Θ
  let N := negPart p K Θ
  let A : K := ((upow p K (xmζ p K x hp2) P : Kˣ) : K)
  let B : K := ((upow p K (xmζ p K x hp2) N : Kˣ) : K)
  let M : ℕ := (max (size p K P) (size p K N)).toNat
  have hP (τ : G p K) : 0 ≤ P.coeff τ := le_max_right _ _
  have hN (τ : G p K) : 0 ≤ N.coeff τ := le_max_right _ _
  have hbase : 1 ≤ (|x| : ℝ) + 1 := by linarith [abs_nonneg (x : ℝ)]
  have hpart : upow p K (xmζ p K x hp2) Θ =
      upow p K (xmζ p K x hp2) P / upow p K (xmζ p K x hp2) N := by
    calc
      upow p K (xmζ p K x hp2) Θ = upow p K (xmζ p K x hp2) (P - N) :=
        congrArg _ (part_identities p K Θ).1
      _ = _ := by rw [sub_eq_add_neg, upow_add, upow_neg, div_eq_mul_inv]
  have heq : ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) = A / B := by
    simpa only [Units.val_div_eq_div_val, A, B] using
      congrArg (fun u : Kˣ => (u : K)) hpart
  have hA : IsIntegral ℤ A := integral_upow_xmζ_of_nonneg p K x hp2 P hP
  have hB : IsIntegral ℤ B := integral_upow_xmζ_of_nonneg p K x hp2 N hN
  have hbound (w : InfinitePlace K) : max (w A) (w B) ≤ ((|x| : ℝ) + 1) ^ M := by
    apply max_le
    · exact (infinitePlace_upow_xmζ_le p K x hp2 P hP w).trans
        (pow_le_pow_right₀ hbase (Int.toNat_le_toNat (le_max_left _ _)))
    · exact (infinitePlace_upow_xmζ_le p K x hp2 N hN w).trans
        (pow_le_pow_right₀ hbase (Int.toNat_le_toNat (le_max_right _ _)))
  have h := height_projective_integral_le A B (Units.ne_zero _) (Units.ne_zero _)
    hA hB (((|x| : ℝ) + 1) ^ M) (one_le_pow₀ hbase) hbound
  have hM : (M : ℝ) = (max (size p K P) (size p K N) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg
      ((size_nonneg p K P).trans (le_max_left (size p K P) (size p K N))))
  rw [heq]
  calc
    logHeight (A / B) ≤ Real.log (((|x| : ℝ) + 1) ^ M) := h
    _ = (M : ℝ) * Real.log ((|x| : ℝ) + 1) := Real.log_pow _ _
    _ = _ := by rw [hM, max_part_size]

lemma prop47_height (q : ℕ) [Fact q.Prime] (x : ℤ) (hp2 : p ≠ 2)
    (Θ : mihIdeal p K q x hp2) :
    logHeight ((alpha p K q x hp2 Θ : Kˣ) : K) ≤
      (((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) / (2 * (q : ℝ))) *
        Real.log ((|x| : ℝ) + 1) := by
  have h := prop44_height p K x hp2 Θ.val
  have hp : ((alpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      ((upow p K (xmζ p K x hp2) Θ.val : Kˣ) : K) := by
    exact congrArg (fun a : Kˣ => (a : K)) (alpha_pow p K q x hp2 Θ)
  rw [← hp, height_pow] at h
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    logHeight ((alpha p K q x hp2 Θ : Kˣ) : K) * (q : ℝ) ≤
        (((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) / 2) *
          Real.log ((|x| : ℝ) + 1) := by nlinarith
    _ = ((((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) /
        (2 * (q : ℝ))) * Real.log ((|x| : ℝ) + 1)) * (q : ℝ) := by
      field_simp [ne_of_gt hq]

end Catalan
end
end

/- Adapted from Catalan.Height.Liouville. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_liouville_complex (φ : L →+* ℂ)
    (hφ : (InfinitePlace.mk φ).IsComplex) (a : L) (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ L : ℝ) * logHeight a)) ≤ ‖φ a‖ ^ 2 := by
  classical
  have hlocal : ((InfinitePlace.mk φ).mult : ℝ) *
      Real.posLog ((InfinitePlace.mk φ) a⁻¹) ≤ Height.logHeight₁ a⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have harch : ((InfinitePlace.mk φ).mult : ℝ) *
        Real.posLog ((InfinitePlace.mk φ) a⁻¹) ≤
        ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w a⁻¹) :=
      Finset.single_le_sum (f := fun w : InfinitePlace L =>
        (w.mult : ℝ) * Real.posLog (w a⁻¹))
        (fun w _ => mul_nonneg (Nat.cast_nonneg w.mult) Real.posLog_nonneg)
        (Finset.mem_univ (InfinitePlace.mk φ))
    have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, Real.posLog (v a⁻¹) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    exact harch.trans (le_add_of_nonneg_right hfin)
  rw [hφ.mult_eq_two, Nat.cast_ofNat, InfinitePlace.apply, map_inv₀, norm_inv,
    Height.logHeight₁_inv] at hlocal
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L).ne'
  have hnormalize : (Module.finrank ℚ L : ℝ) * logHeight a = Height.logHeight₁ a := by
    rw [logHeight_eq_normalized, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hlog : Real.log (‖φ a‖⁻¹) ≤ Real.posLog (‖φ a‖⁻¹) := le_max_right _ _
  rw [Real.log_inv] at hlog
  have hlower : -((Module.finrank ℚ L : ℝ) * logHeight a) ≤
      2 * Real.log ‖φ a‖ := by
    rw [hnormalize]
    linarith
  have hφa : φ a ≠ 0 := by
    intro hz
    exact ha (φ.injective (hz.trans (map_zero φ).symm))
  have hnorm : 0 < ‖φ a‖ := norm_pos_iff.mpr hφa
  calc
    Real.exp (-((Module.finrank ℚ L : ℝ) * logHeight a)) ≤
        Real.exp (2 * Real.log ‖φ a‖) := Real.exp_le_exp.mpr hlower
    _ = (Real.exp (Real.log ‖φ a‖)) ^ 2 := by
      simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log ‖φ a‖) 2
    _ = ‖φ a‖ ^ 2 := by rw [Real.exp_log hnorm]

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.LogBounds. -/

section
namespace Catalan

lemma log_one_sub_bound (z : ℂ) (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have h := Complex.norm_log_sub_logTaylor_le 0
    (show ‖-z‖ < 1 by simpa only [norm_neg] using hz)
  simpa [Complex.logTaylor, norm_neg, sub_eq_add_neg, div_eq_mul_inv] using h

lemma norm_log_exp_le (z : ℂ) : ‖Complex.log (Complex.exp z)‖ ≤ ‖z‖ := by
  by_cases hstrip : -Real.pi < z.im ∧ z.im ≤ Real.pi
  · rw [Complex.log_exp hstrip.1 hstrip.2]
  · have hpi : Real.pi ≤ |z.im| := by
      by_cases hlo : -Real.pi < z.im
      · have hhi : Real.pi < z.im := lt_of_not_ge (fun h => hstrip ⟨hlo, h⟩)
        exact hhi.le.trans (le_abs_self _)
      · have h : z.im ≤ -Real.pi := le_of_not_gt hlo
        calc
          Real.pi ≤ -z.im := by linarith
          _ ≤ |z.im| := neg_le_abs _
    have him : |(Complex.log (Complex.exp z)).im| ≤ |z.im| := by
      apply le_trans _ hpi
      exact abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
    have hre : (Complex.log (Complex.exp z)).re = z.re := by
      rw [Complex.log_re, Complex.norm_exp, Real.log_exp]
    have hsq : (Complex.log (Complex.exp z)).im ^ 2 ≤ z.im ^ 2 :=
      sq_le_sq.mpr him
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, hre]
    nlinarith

end Catalan
end

/- Adapted from Catalan.Mihailescu.LinearLog. -/

section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance linearLogFintypeG : Fintype (G p K) := Fintype.ofFinite _

/-- The linear logarithmic lift used in Bilu's Proposition 4.5. -/
def linearLog (φ : K →+* ℂ) (x : ℤ) (Θ : R p K) : ℂ :=
  ∑ τ : G p K, (Θ.coeff τ : ℂ) * Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))

lemma linearLog_zero (φ : K →+* ℂ) (x : ℤ) :
    linearLog p K φ x 0 = 0 := by
  simp only [linearLog, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Int.cast_zero, zero_mul, Finset.sum_const_zero]

lemma linearLog_add (φ : K →+* ℂ) (x : ℤ) (Θ Ψ : R p K) :
    linearLog p K φ x (Θ + Ψ) = linearLog p K φ x Θ + linearLog p K φ x Ψ := by
  simp only [linearLog, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma linearLog_neg (φ : K →+* ℂ) (x : ℤ) (Θ : R p K) :
    linearLog p K φ x (-Θ) = -linearLog p K φ x Θ := by
  simp only [linearLog, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma linearLog_sub (φ : K →+* ℂ) (x : ℤ) (Θ Ψ : R p K) :
    linearLog p K φ x (Θ - Ψ) = linearLog p K φ x Θ - linearLog p K φ x Ψ := by
  rw [sub_eq_add_neg, linearLog_add, linearLog_neg, sub_eq_add_neg]

lemma norm_conj_zeta_div_int (φ : K →+* ℂ) (x : ℤ) (τ : G p K) :
    ‖φ (τ (ζ p K)) / (x : ℂ)‖ = 1 / (|x| : ℝ) := by
  rw [norm_div, norm_conj_zeta p K φ τ]
  congr 1
  simp

lemma conj_zeta_div_int_norm_lt_one (φ : K →+* ℂ) (x : ℤ)
    (hx : 1 < (|x| : ℝ)) (τ : G p K) : ‖φ (τ (ζ p K)) / (x : ℂ)‖ < 1 := by
  rw [norm_conj_zeta_div_int]
  exact (div_lt_one (by linarith)).mpr hx

lemma exp_linearLog (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) (hw : weight p K Θ = 0) :
    Complex.exp (linearLog p K φ x Θ) =
      φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) := by
  classical
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  have hxC : (x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hx0
  have hfac (τ : G p K) : 1 - φ (τ (ζ p K)) / (x : ℂ) ≠ 0 := by
    intro h
    have he : φ (τ (ζ p K)) / (x : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have hn := conj_zeta_div_int_norm_lt_one p K φ x hx τ
    rw [he, norm_one] at hn
    exact lt_irrefl _ hn
  have hsplit (τ : G p K) : (x : ℂ) - φ (τ (ζ p K)) =
      (x : ℂ) * (1 - φ (τ (ζ p K)) / (x : ℂ)) := by
    field_simp
  have hprod : ∀ s : Finset (G p K), (∏ τ ∈ s, (x : ℂ) ^ Θ.coeff τ) =
      (x : ℂ) ^ (∑ τ ∈ s, Θ.coeff τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hxC]
  rw [linearLog, Complex.exp_sum, map_upow_xmζ]
  simp_rw [Complex.exp_int_mul, Complex.exp_log (hfac _), hsplit, mul_zpow]
  rw [Finset.prod_mul_distrib, hprod, ← weight_eq_sum, hw, zpow_zero, one_mul]

lemma linearLog_bound (φ : K →+* ℂ) (x : ℤ)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) :
    ‖linearLog p K φ x Θ‖ ≤ (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
  have hX0 : (|x| : ℝ) ≠ 0 := by linarith
  have hXm : (|x| : ℝ) - 1 ≠ 0 := by linarith
  have hlog (τ : G p K) :
      ‖Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))‖ ≤ 1 / ((|x| : ℝ) - 1) := by
    have h := log_one_sub_bound (φ (τ (ζ p K)) / (x : ℂ))
      (conj_zeta_div_int_norm_lt_one p K φ x hx τ)
    rw [norm_conj_zeta_div_int] at h
    have he : (1 / (|x| : ℝ)) / (1 - 1 / (|x| : ℝ)) = 1 / ((|x| : ℝ) - 1) := by
      field_simp
    rwa [he] at h
  calc
    ‖linearLog p K φ x Θ‖ ≤ ∑ τ : G p K,
        ‖(Θ.coeff τ : ℂ) * Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ τ : G p K, ((|Θ.coeff τ| : ℤ) : ℝ) * (1 / ((|x| : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro τ _
      rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hlog τ) (by positivity)
    _ = (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
      simp only [← Finset.sum_mul, ← Int.cast_sum, ← size_eq_sum, div_eq_mul_inv, one_mul]

lemma prop45_principal_log (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) (hw : weight p K Θ = 0) :
    ‖Complex.log (φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K))‖ ≤
      (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
  rw [← exp_linearLog p K φ x hp2 hx Θ hw]
  exact (norm_log_exp_le _).trans (linearLog_bound p K φ x hx Θ)

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.PhaseCore. -/

section
noncomputable section
namespace Catalan
open NumberField

section Phase
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ) (φ : K →+* ℂ)

/-- Bilu (2005), section 4.2: alpha restricted to the augmented ideal. -/
def augAlpha (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : Kˣ :=
  alpha p K q x hp2 ⟨Θ.val, Θ.property.1⟩

/-- Bilu (2005), section 4.2: alpha viewed through the ONE fixed complex embedding. -/
def alphaC (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : ℂ :=
  φ ((augAlpha p K q x hp2 Θ : Kˣ) : K)

lemma alphaC_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    alphaC p K q x φ hp2 0 = 1 := by
  change φ ((alpha p K q x hp2 0 : Kˣ) : K) = 1
  rw [alpha_zero p K q x hp2 hpq hq2]
  exact map_one φ

lemma alphaC_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ Ψ : mihAug p K q x hp2) :
    alphaC p K q x φ hp2 (Θ + Ψ) =
      alphaC p K q x φ hp2 Θ * alphaC p K q x φ hp2 Ψ := by
  change φ ((alpha p K q x hp2
      (⟨Θ.val, Θ.property.1⟩ + ⟨Ψ.val, Ψ.property.1⟩) : Kˣ) : K) = _
  rw [alpha_add p K q x hp2 hpq hq2]
  exact map_mul φ _ _

lemma alphaC_pow (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) :
    alphaC p K q x φ hp2 Θ ^ q = Complex.exp (linearLog p K φ x Θ.val) := by
  rw [exp_linearLog p K φ x hp2 hx Θ.val Θ.property.2]
  have h := congrArg (fun a : Kˣ => φ (a : K))
    (alpha_pow p K q x hp2 ⟨Θ.val, Θ.property.1⟩)
  simpa only [alphaC, augAlpha, Units.val_pow_eq_pow_val, map_pow] using h

/-- Bilu (2005), Proposition 4.8, explicit branch-safe construction:
xi_phi(Theta)=phi(alpha(Theta))*exp(-L_phi(Theta)/q). -/
def phaseValue (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : ℂ :=
  alphaC p K q x φ hp2 Θ * Complex.exp (-linearLog p K φ x Θ.val / (q : ℂ))

-- candidate for Mathlib upstream
lemma exp_nat_mul_manual (z : ℂ) (n : ℕ) :
    Complex.exp ((n : ℂ) * z) = Complex.exp z ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, pow_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.exp_add, ih, pow_succ]

lemma phaseValue_pow (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) : phaseValue p K q x φ hp2 Θ ^ q = 1 := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Fact.out : q.Prime).ne_zero
  rw [phaseValue, mul_pow, alphaC_pow p K q x φ hp2 hx,
    ← exp_nat_mul_manual, ← Complex.exp_add]
  have hz : linearLog p K φ x Θ.val +
      (q : ℂ) * (-linearLog p K φ x Θ.val / (q : ℂ)) = 0 := by
    field_simp [hq]
    ring
  rw [hz, Complex.exp_zero]

/-- Bilu (2005), Proposition 4.8: the phase, as an actual element of mu_q(C).
It is defined on the entire augmented group; the stated uniqueness is local. -/
def xi (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) : rootsOfUnity q ℂ :=
  rootsOfUnity.mkOfPowEq (phaseValue p K q x φ hp2 Θ)
    (phaseValue_pow p K q x φ hp2 hx Θ)

lemma xi_val (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) :
    (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ) =
      phaseValue p K q x φ hp2 Θ := by
  rfl

lemma xi_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) : xi p K q x φ hp2 hx 0 = 1 := by
  apply rootsOfUnity.coe_injective
  simp only [xi_val, phaseValue, alphaC_zero p K q x φ hp2 hpq hq2,
    AddSubgroup.coe_zero, linearLog_zero, neg_zero, zero_div, Complex.exp_zero, mul_one,
    OneMemClass.coe_one, Units.val_one]

lemma xi_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ Ψ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (Θ + Ψ) =
      xi p K q x φ hp2 hx Θ * xi p K q x φ hp2 hx Ψ := by
  apply rootsOfUnity.coe_injective
  change phaseValue p K q x φ hp2 (Θ + Ψ) =
    phaseValue p K q x φ hp2 Θ * phaseValue p K q x φ hp2 Ψ
  simp only [phaseValue, alphaC_add p K q x φ hp2 hpq hq2, AddSubgroup.coe_add, linearLog_add]
  rw [neg_add, add_div, Complex.exp_add]
  ring

/-- Bilu (2005), Proposition 4.8: the linear lift produces a global character;
on the small balls this is Bilu's uniquely specified local homomorphism. -/
def xiHom (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) :
    mihAug p K q x hp2 →+ Additive (rootsOfUnity q ℂ) where
  toFun Θ := Additive.ofMul (xi p K q x φ hp2 hx Θ)
  map_zero' := xi_zero p K q x φ hp2 hpq hq2 hx
  map_add' := xi_add p K q x φ hp2 hpq hq2 hx

lemma xi_neg (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (-Θ) = (xi p K q x φ hp2 hx Θ)⁻¹ := by
  exact (xiHom p K q x φ hp2 hpq hq2 hx).map_neg Θ

lemma xi_sub (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ Ψ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (Θ - Ψ) =
      xi p K q x φ hp2 hx Θ / xi p K q x φ hp2 hx Ψ := by
  exact (xiHom p K q x φ hp2 hpq hq2 hx).map_sub Θ Ψ


end Phase
end Catalan
end
end

/- Adapted from Catalan.Mihailescu.RootLog. -/

section
namespace Catalan

lemma rootsOfUnity_eq_of_log_div_norm_lt
    (q : ℕ) [NeZero q] (a : ℂ) (ha : a ≠ 0)
    (η ξ : rootsOfUnity q ℂ)
    (hη : ‖Complex.log (a / ((η : ℂˣ) : ℂ))‖ < Real.pi / q)
    (hξ : ‖Complex.log (a / ((ξ : ℂˣ) : ℂ))‖ < Real.pi / q) : η = ξ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hη0 : ((η : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hξ0 : ((ξ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hηq : (((η : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp η.property
  have hξq : (((ξ : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp ξ.property
  let u := Complex.log (a / ((η : ℂˣ) : ℂ))
  let v := Complex.log (a / ((ξ : ℂˣ) : ℂ))
  have hu : ‖(q : ℂ) * u‖ < Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    have h := (lt_div_iff₀ hq).mp hη
    dsimp [u]
    nlinarith
  have hv : ‖(q : ℂ) * v‖ < Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    have h := (lt_div_iff₀ hq).mp hξ
    dsimp [v]
    nlinarith
  have hstrip (w : ℂ) (hw : ‖w‖ < Real.pi) :
      -Real.pi < w.im ∧ w.im ≤ Real.pi := by
    have h := (Complex.abs_im_le_norm w).trans_lt hw
    exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  have hexp : Complex.exp ((q : ℂ) * u) = Complex.exp ((q : ℂ) * v) := by
    simp only [Complex.exp_nat_mul, u, v, Complex.exp_log (div_ne_zero ha hη0),
      Complex.exp_log (div_ne_zero ha hξ0), div_pow, hηq, hξq, div_one]
  have huv : u = v := by
    apply mul_left_cancel₀ hqC
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (hstrip _ hu).1 (hstrip _ hu).2 (hstrip _ hv).1 (hstrip _ hv).2 hexp
  have hdiv : a / ((η : ℂˣ) : ℂ) = a / ((ξ : ℂˣ) : ℂ) := by
    simpa only [u, v, Complex.exp_log (div_ne_zero ha hη0),
      Complex.exp_log (div_ne_zero ha hξ0)] using congrArg Complex.exp huv
  apply rootsOfUnity.coe_injective
  exact (mul_left_cancel₀ ha ((div_eq_div_iff hη0 hξ0).mp hdiv)).symm

end Catalan
end

/- Adapted from Catalan.Mihailescu.PhaseBounds. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ) (φ : K →+* ℂ)

lemma xi_small_log (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (r : ℝ) (hr : r < Real.pi / 2 * ((|x| : ℝ) - 1))
    (Θ : mihAug p K q x hp2) (hΘ : (size p K Θ.val : ℝ) ≤ 2 * r) :
    ‖Complex.log (alphaC p K q x φ hp2 Θ /
      (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ))‖ ≤
        (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) ∧
    (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) < Real.pi / q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hxm : 0 < (|x| : ℝ) - 1 := by linarith
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    apply Units.ne_zero (augAlpha p K q x hp2 Θ)
    apply φ.injective
    simpa only [alphaC, map_zero] using h
  have hquot : alphaC p K q x φ hp2 Θ /
      (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ) =
      Complex.exp (linearLog p K φ x Θ.val / (q : ℂ)) := by
    rw [xi_val, phaseValue, div_mul_eq_div_div, div_self ha, one_div,
      neg_div, Complex.exp_neg, inv_inv]
  constructor
  · rw [hquot]
    refine (norm_log_exp_le _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    calc
      ‖linearLog p K φ x Θ.val‖ / (q : ℝ) ≤
          ((size p K Θ.val : ℝ) / ((|x| : ℝ) - 1)) / q :=
        div_le_div_of_nonneg_right (linearLog_bound p K φ x hx Θ.val) hqpos.le
      _ = _ := by rw [div_div, mul_comm]
  · have hs : (size p K Θ.val : ℝ) < Real.pi * ((|x| : ℝ) - 1) := by
      nlinarith only [hΘ, hr]
    rw [div_lt_div_iff₀ (mul_pos hqpos hxm) hqpos]
    nlinarith only [mul_lt_mul_of_pos_right hs hqpos]

lemma xi_unique (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (r : ℝ) (hr : r < Real.pi / 2 * ((|x| : ℝ) - 1))
    (Θ : mihAug p K q x hp2) (hΘ : (size p K Θ.val : ℝ) ≤ 2 * r)
    (η : rootsOfUnity q ℂ)
    (hη : ‖Complex.log (alphaC p K q x φ hp2 Θ / ((η : ℂˣ) : ℂ))‖ ≤
      (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1))) :
    η = xi p K q x φ hp2 hx Θ := by
  have instPhaseQ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hs := xi_small_log p K q x φ hp2 hx r hr Θ hΘ
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    apply Units.ne_zero (augAlpha p K q x hp2 Θ)
    apply φ.injective
    simpa only [alphaC, map_zero] using h
  exact rootsOfUnity_eq_of_log_div_norm_lt q _ ha η (xi p K q x φ hp2 hx Θ)
    (hη.trans_lt hs.2) (hs.1.trans_lt hs.2)

lemma xi_local_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (r : ℝ)
    (Θ Ψ : mihAug p K q x hp2)
    (_hΘ : (size p K Θ.val : ℝ) ≤ r) (_hΨ : (size p K Ψ.val : ℝ) ≤ r) :
    xi p K q x φ hp2 hx (Θ + Ψ) =
      xi p K q x φ hp2 hx Θ * xi p K q x φ hp2 hx Ψ := by
  exact xi_add p K q x φ hp2 hpq hq2 hx Θ Ψ

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.BoundsDefs. -/

section
noncomputable section
namespace Catalan

/-- Bilu's radius (Theorem 4.1). -/
def mihRadius (p q : ℕ) (ε : ℝ) : ℝ := (2 - ε) * q / (p - 1)

/-- Exponential part of the threshold in Bilu's equation (8). -/
def mihThreshold (p : ℕ) (ε : ℝ) : ℝ :=
  (36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ^ (1 / ε)

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.Numerical. -/

section
namespace Catalan

lemma even_degree_power_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((p - 1 : ℝ) ^ 2) ≤ 2 ^ (p - 1) := by
  have heven : Even (p - 1) := (Fact.out : p.Prime).even_sub_one hp2
  obtain ⟨n, hn⟩ := heven
  have hbound : (2 * n) ^ 2 ≤ 2 ^ (2 * n) := by
    calc
      (2 * n) ^ 2 ≤ (2 ^ n) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_pow (by decide : 2 ≠ 1) n) 2
      _ = 2 ^ (2 * n) := by rw [← pow_mul, Nat.mul_comm]
  have hpone : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hsub : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_sub hpone]
  calc
    ((p - 1 : ℝ) ^ 2) = (((2 * n : ℕ) : ℝ) ^ 2) := by
      rw [hsub, hn]
      simp [two_mul]
    _ = (((2 * n) ^ 2 : ℕ) : ℝ) := by rw [Nat.cast_pow]
    _ ≤ (((2 ^ (2 * n) : ℕ) : ℝ)) := by exact_mod_cast hbound
    _ = (2 : ℝ) ^ (2 * n) := by norm_num [Nat.cast_pow]
    _ = (2 : ℝ) ^ (p - 1) := by rw [hn]; simp [two_mul]

lemma small_ratio_le (d n X ε s : ℝ) (hd : 2 ≤ d) (hn : 0 < n)
    (hX : 36 ≤ X) (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * ((2 - ε) * n / d)) :
    s / (n * (X - 1)) ≤ 2 / 35 := by
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hX1pos : 0 < X - 1 := by linarith
  have hdenpos : 0 < n * (X - 1) := mul_pos hn hX1pos
  have hratio_nonneg : 0 ≤ s / (n * (X - 1)) := div_nonneg hs0 hdenpos.le
  have hnum : (2 - ε) * n / d ≤ n := by
    apply (div_le_iff₀ hdpos).2
    calc
      (2 - ε) * n ≤ 2 * n := by
        exact mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ ≤ d * n := by
        exact mul_le_mul_of_nonneg_right hd hn.le
      _ = n * d := by ring
  have hs2n : s ≤ 2 * n := hs.trans (mul_le_mul_of_nonneg_left hnum (by norm_num))
  have hX1 : 35 ≤ X - 1 := by linarith
  have hden : 35 * n ≤ n * (X - 1) := by
    calc
      35 * n = n * 35 := by ring
      _ ≤ n * (X - 1) := mul_le_mul_of_nonneg_left hX1 hn.le
  apply (div_le_iff₀ hdenpos).2
  calc
    s ≤ 2 * n := hs2n
    _ = (2 / 35) * (35 * n) := by ring
    _ ≤ (2 / 35) * (n * (X - 1)) := by
      exact mul_le_mul_of_nonneg_left hden (by norm_num)

end Catalan
end

/- Adapted from Catalan.Mihailescu.Threshold. -/

section
namespace Catalan

lemma h8_consequences (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (x : ℤ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) :
    36 ≤ (|x| : ℝ) ∧
    mihRadius p q ε < Real.pi / 2 * ((|x| : ℝ) - 1) ∧
    Real.log (36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ≤
      ε * Real.log (|x| : ℝ) := by
  have hp3 : 3 ≤ p := by
    have hp2' := (Fact.out : p.Prime).two_le
    omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hdpos : 0 < (p : ℝ) - 1 := by linarith
  have hqpos : 0 < (q : ℝ) := by
    exact_mod_cast (Fact.out : q.Prime).pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let B : ℝ := 36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)
  have hBpow : ((p - 1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (p - 1) :=
    even_degree_power_bound p hp2
  have hBsquarepos : 0 < ((p - 1 : ℝ) ^ 2) := sq_pos_of_pos hdpos
  have hB36 : 36 ≤ B := by
    dsimp [B]
    apply (le_div_iff₀ hBsquarepos).2
    exact mul_le_mul_of_nonneg_left hBpow (by norm_num)
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB36
  have hB1 : 1 ≤ B := by linarith
  have hεinv : (1 : ℝ) ≤ 1 / ε := by
    apply (le_div_iff₀ hε0).2
    linarith
  have hB_rpow : B ≤ B ^ (1 / ε) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hB1 hεinv)
  have hXT : B ^ (1 / ε) ≤ (|x| : ℝ) := by
    have hmax := (le_max_left (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)).trans h8
    simpa only [mihThreshold, B] using hmax
  have hX36 : 36 ≤ (|x| : ℝ) := hB36.trans (hB_rpow.trans hXT)
  have hXS : 4 / Real.pi * (q : ℝ) / (p - 1) + 1 ≤ (|x| : ℝ) :=
    (le_max_right (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)).trans h8
  have hXminus : 4 / Real.pi * (q : ℝ) / ((p : ℝ) - 1) ≤
      (|x| : ℝ) - 1 := by
    linarith
  have hradlt : (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) <
      2 * (q : ℝ) / ((p : ℝ) - 1) := by
    apply (div_lt_div_iff_of_pos_right hdpos).2
    exact mul_lt_mul_of_pos_right (by linarith) hqpos
  have hradbound : 2 * (q : ℝ) / ((p : ℝ) - 1) ≤
      Real.pi / 2 * ((|x| : ℝ) - 1) := by
    calc
      2 * (q : ℝ) / ((p : ℝ) - 1) =
          (Real.pi / 2) * (4 / Real.pi * (q : ℝ) / ((p : ℝ) - 1)) := by
            field_simp [ne_of_gt hpi, ne_of_gt hdpos]
            ring
      _ ≤ (Real.pi / 2) * ((|x| : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hXminus (by positivity)
  have hrad : mihRadius p q ε < Real.pi / 2 * ((|x| : ℝ) - 1) := by
    simpa only [mihRadius] using hradlt.trans_le hradbound
  have hlogT : Real.log (B ^ (1 / ε)) ≤ Real.log (|x| : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hBpos _) hXT
  have hlogB : Real.log B ≤ ε * Real.log (|x| : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogT hε0.le
    rw [Real.log_rpow hBpos] at hmul
    calc
      Real.log B = ε * ((1 / ε) * Real.log B) := by
        field_simp [ne_of_gt hε0]
      _ ≤ ε * Real.log (|x| : ℝ) := by
        simpa only [mul_assoc] using hmul
  refine ⟨hX36, hrad, ?_⟩
  simpa only [B] using hlogB

end Catalan
end

/- Adapted from Catalan.Mihailescu.RealContradiction. -/

section
namespace Catalan

lemma prop49_real_contradiction (d : ℕ) (hd : 2 ≤ d)
    (n X ε s H U : ℝ) (hn : 0 < n) (hX : 36 ≤ X)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs0 : 0 < s)
    (hs : s ≤ 2 * ((2 - ε) * n / (d : ℝ)))
    (hthreshold : Real.log (36 * 2 ^ d / ((d : ℝ) ^ 2)) ≤ ε * Real.log X)
    (hH : H ≤ s / (2 * n) * Real.log (X + 1) + Real.log 2)
    (hU0 : 0 ≤ U) (hU : U ≤ (7 / 5 : ℝ) * (s / (n * (X - 1))))
    (hL : Real.exp (-((d : ℝ) * H)) ≤ U ^ 2) : False := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hXpos : 0 < X := by linarith
  have hXmpos : 0 < X - 1 := by linarith
  have hXppos : 0 < X + 1 := by linarith
  have hsd : s * (d : ℝ) ≤ 2 * (2 - ε) * n := by
    calc
      s * (d : ℝ) ≤ (2 * ((2 - ε) * n / (d : ℝ))) * d :=
        mul_le_mul_of_nonneg_right hs hdpos.le
      _ = 2 * (2 - ε) * n := by field_simp
  have hcoef : (d : ℝ) * (s / (2 * n)) ≤ 2 - ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * n)).mpr
    nlinarith
  have hlogXp : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hH' : (d : ℝ) * H ≤ (2 - ε) * Real.log (X + 1) + d * Real.log 2 := by
    calc
      (d : ℝ) * H ≤ d * (s / (2 * n) * Real.log (X + 1) + Real.log 2) :=
        mul_le_mul_of_nonneg_left hH hdpos.le
      _ ≤ (2 - ε) * Real.log (X + 1) + d * Real.log 2 := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef hlogXp) le_rfl
  have hsn : s / n ≤ 4 / (d : ℝ) := by
    apply (div_le_div_iff₀ hn hdpos).mpr
    nlinarith [mul_pos hε0 hn]
  have hUB : U ≤ ((28 / 5 : ℝ) / (d : ℝ)) / (X - 1) := by
    calc
      U ≤ (7 / 5 : ℝ) * (s / (n * (X - 1))) := hU
      _ = ((7 / 5 : ℝ) * (s / n)) / (X - 1) := by
        field_simp
      _ ≤ ((7 / 5 : ℝ) * (4 / (d : ℝ))) / (X - 1) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsn (by norm_num)) hXmpos.le
      _ = ((28 / 5 : ℝ) / (d : ℝ)) / (X - 1) := by ring
  have hUpos : 0 < U := by nlinarith [Real.exp_pos (-((d : ℝ) * H))]
  have hLlog := Real.log_le_log (Real.exp_pos (-((d : ℝ) * H))) hL
  rw [Real.log_exp, Real.log_pow] at hLlog
  have hUlog := Real.log_le_log hUpos hUB
  rw [Real.log_div (by positivity) hXmpos.ne',
    Real.log_div (by norm_num) hdpos.ne'] at hUlog
  have hεlog : ε * Real.log X ≤ ε * Real.log (X + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hXpos (by linarith)) hε0.le
  have hratio : (X + 1) / (X - 1) ≤ (37 / 35 : ℝ) := by
    apply (div_le_iff₀ hXmpos).mpr
    linarith
  have hratioLog : Real.log (X + 1) - Real.log (X - 1) ≤ Real.log (37 / 35 : ℝ) := by
    rw [← Real.log_div hXppos.ne' hXmpos.ne']
    exact Real.log_le_log (div_pos hXppos hXmpos) hratio
  have ht := hthreshold
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at ht
  have hfinal : Real.log 36 ≤ 2 * Real.log (28 / 5 : ℝ) + 2 * Real.log (37 / 35 : ℝ) := by
    norm_num only [Nat.cast_ofNat] at hLlog ht
    nlinarith
  have hconstant : 2 * Real.log (28 / 5 : ℝ) + 2 * Real.log (37 / 35 : ℝ) < Real.log 36 := by
    calc
      _ = Real.log (((28 / 5 : ℝ) * (37 / 35 : ℝ)) ^ 2) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
        norm_num
        ring
      _ < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
  exact (not_lt_of_ge hfinal) hconstant

end Catalan
end

/- Adapted from Catalan.Mihailescu.ExpBound. -/

section
namespace Catalan

lemma expm1_seven_fifths (z : ℂ) (hz : ‖z‖ ≤ Real.pi / 5) :
    ‖Complex.exp z - 1‖ ≤ (7 / 5 : ℝ) * ‖z‖ := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr : ‖z‖ ≤ (63 / 100 : ℝ) := by
    have hpi := Real.pi_lt_d2
    linarith
  have hr1 : ‖z‖ ≤ 1 := by linarith
  have ht := Complex.exp_bound (x := z) hr1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hpoly : ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 2 / 2 + ‖z‖ ^ 3 / 6 := by
    calc
      ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ ≤ ‖z + z ^ 2 / 2‖ + ‖z ^ 3 / 6‖ :=
        norm_add_le _ _
      _ ≤ (‖z‖ + ‖z ^ 2 / 2‖) + ‖z ^ 3 / 6‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by norm_num [norm_div, norm_pow]
  have htotal : ‖Complex.exp z - 1‖ ≤
      ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ +
        ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ := by
    have h := norm_add_le (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
      (z + z ^ 2 / 2 + z ^ 3 / 6)
    convert h using 1
    congr 1
    ring
  have hpow (n : ℕ) : ‖z‖ ^ (n + 1) ≤ ‖z‖ * (63 / 100 : ℝ) ^ n := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) hr0
  have h2 := hpow 1
  have h3 := hpow 2
  have h4 := hpow 3
  norm_num at h2 h3 h4
  nlinarith

end Catalan
end

/- Adapted from Catalan.Cyclotomic.Ramification. -/

section
/-! The prime above p and differences of conjugate primitive p-th roots. -/
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- The same conjugate root, represented in the ring of integers. -/
def zetaConjInt (τ : G p K) : 𝓞 K := ⟨τ (ζ p K), integral_conj_zeta p K τ⟩

/-- The ramified prime in Bilu Proposition 4.6, with generator 1−ζ. -/
def ramifiedPrime : Ideal (𝓞 K) := Ideal.span {1 - zetaConjInt p K 1}

lemma zetaConjInt_one : zetaConjInt p K 1 = (ζ_spec p K).toInteger := by
  apply RingOfIntegers.ext
  rfl

lemma ramifiedPrime_eq_span :
    ramifiedPrime p K = Ideal.span {(ζ_spec p K).toInteger - 1} := by
  rw [ramifiedPrime, zetaConjInt_one, ← neg_sub, Ideal.span_singleton_neg]

lemma ramifiedPrime_facts (_hp2 : p ≠ 2) :
    (ramifiedPrime p K).IsPrime ∧ ramifiedPrime p K ≠ ⊥ ∧
    ramifiedPrime p K ^ (p - 1) = Ideal.span {(p : 𝓞 K)} ∧
    Ideal.absNorm (ramifiedPrime p K) = p := by
  rw [ramifiedPrime_eq_span]
  refine ⟨IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p (ζ_spec p K),
    Ideal.span_singleton_eq_bot.not.mpr (ζ_spec p K).zeta_sub_one_prime'.ne_zero, ?_, ?_⟩
  · rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (ζ_spec p K))
  · have hroot : IsPrimitiveRoot (ζ p K) (p ^ (0 + 1)) := by simpa using ζ_spec p K
    let : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by simpa using
      (inferInstance : IsCyclotomicExtension {p} ℚ K)
    exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p 0 hroot

lemma difference_ideal (hp2 : p ≠ 2) (s t : G p K) (hst : s ≠ t) :
    Ideal.span {zetaConjInt p K s - zetaConjInt p K t} = ramifiedPrime p K := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have htroot : IsPrimitiveRoot (t (ζ p K)) p := (ζ_spec p K).map_of_injective t.injective
  have ht0 : t (ζ p K) ≠ 0 := htroot.ne_zero hp.out.ne_zero
  let ξ : K := s (ζ p K) / t (ζ p K)
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [div_pow, ← map_pow, ← map_pow, (ζ_spec p K).pow_eq_one,
      map_one, map_one, div_one]
  have hξne : ξ ≠ 1 := by
    intro he
    apply hst
    apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {p} ℚ K
    intro n hn _
    have hn' : n = p := Set.mem_singleton_iff.mp hn
    subst n
    exact ⟨ζ p K, ζ_spec p K, (div_eq_one_iff_eq ht0).mp he⟩
  have hξroot : IsPrimitiveRoot ξ p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp.out
      ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mpr hξpow) hξne
  have hunit : IsUnit (zetaConjInt p K t) := by
    have he : zetaConjInt p K t = htroot.toInteger := by apply RingOfIntegers.ext; rfl
    rw [he]
    exact htroot.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  have hdiff : zetaConjInt p K s - zetaConjInt p K t =
      zetaConjInt p K t * (hξroot.toInteger - 1) := by
    apply RingOfIntegers.ext
    change s (ζ p K) - t (ζ p K) = t (ζ p K) * (ξ - 1)
    dsimp [ξ]
    field_simp
  rw [hdiff, Ideal.span_singleton_mul_left_unit hunit, ramifiedPrime_eq_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p (ζ_spec p K) hξroot).symm

lemma eq10 (hp2 : p ≠ 2) (x : ℤ) (σ τ : G p K) (hst : σ ≠ τ) :
    ramifiedPrime p K ≤ Ideal.span
      {((x : 𝓞 K) - zetaConjInt p K σ), ((x : 𝓞 K) - zetaConjInt p K τ)} := by
  rw [← difference_ideal p K hp2 σ τ hst]
  apply Ideal.span_le.mpr
  intro a ha
  have ha' : a = zetaConjInt p K σ - zetaConjInt p K τ :=
    Set.mem_singleton_iff.mp ha
  subst a
  let J : Ideal (𝓞 K) := Ideal.span
    {((x : 𝓞 K) - zetaConjInt p K σ), ((x : 𝓞 K) - zetaConjInt p K τ)}
  have hσ : (x : 𝓞 K) - zetaConjInt p K σ ∈ J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hτ : (x : 𝓞 K) - zetaConjInt p K τ ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsub : ((x : 𝓞 K) - zetaConjInt p K τ) -
      ((x : 𝓞 K) - zetaConjInt p K σ) =
        zetaConjInt p K σ - zetaConjInt p K τ := by ring
  change zetaConjInt p K σ - zetaConjInt p K τ ∈ J
  rw [← hsub]
  exact J.sub_mem hτ hσ

end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.NormSubZeta. -/

section
open NumberField Polynomial
noncomputable section
namespace Catalan

/-- Evaluation of the minimal polynomial computes the norm of a shifted power-basis generator. -/
lemma norm_algebraMap_sub_powerBasis_gen {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (b : PowerBasis R S) (x : R) :
    Algebra.norm R (algebraMap R S x - b.gen) = (minpoly R b.gen).eval x := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- The signed integer norm of `x - ζ` is the prime cyclotomic polynomial evaluated at `x`. -/
lemma norm_x_sub_zeta (x : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 K) - zetaConjInt p K 1) =
      ∑ i ∈ Finset.range p, x ^ i := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  rw [zetaConjInt_one]
  have h := norm_algebraMap_sub_powerBasis_gen (ζ_spec p K).integralPowerBasis x
  simp only [IsPrimitiveRoot.integralPowerBasis_gen, eq_intCast] at h
  rw [h]
  have hmin : minpoly ℤ (ζ_spec p K).toInteger = cyclotomic p ℤ := by
    rw [← RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly (ζ_spec p K) hp.out.pos).symm
  rw [hmin, cyclotomic_prime]
  simp

lemma absNorm_span_x_sub_zeta (x : ℤ) :
    Ideal.absNorm (Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1}) =
      (∑ i ∈ Finset.range p, x ^ i).natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_x_sub_zeta p K]

end Catalan
end
end

/- Adapted from Catalan.IdealAction. -/

section
/-! Fractional-ideal action and group-ring exponentiation.
This module proves the algebraic bridge; Stickelberger's annihilation theorem
is proved separately in `Stickelberger/Annihilation.lean` and is not assumed here. -/

open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

section IdealAction
variable (K : Type*) [Field K] [NumberField K]

/-- Fractional `𝓞 K`-ideals, including zero. -/
abbrev FracIdeal := FractionalIdeal (𝓞 K)⁰ K
/-- Invertible (equivalently, nonzero) fractional `𝓞 K`-ideals. -/
abbrev FracIdealUnit := (FracIdeal K)ˣ

/-- Restriction of a field automorphism to its ring of integers. -/
noncomputable def integerAut (τ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K :=
  NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv

lemma integerAut_preserves_nonZeroDivisors (τ : K ≃ₐ[ℚ] K) :
    (𝓞 K)⁰ ≤ Submonoid.comap (integerAut K τ).toRingHom (𝓞 K)⁰ := by
  exact nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    (integerAut K τ).toRingHom (integerAut K τ).injective

/-- Semilinear transport of fractional ideals along `τ`.
`FractionalIdeal.map` is NOT usable directly: tau is not O_K-linear.
`extendedHom'` changes the base ring along `integerAut tau` as required. -/
noncomputable def fractionalAut (τ : K ≃ₐ[ℚ] K) :
    FracIdeal K →+* FracIdeal K :=
  FractionalIdeal.extendedHom'
    (A := 𝓞 K) (B := 𝓞 K) (K := K)
    (M := (𝓞 K)⁰) (N := (𝓞 K)⁰)
    (f := (integerAut K τ).toRingHom) K
    (integerAut_preserves_nonZeroDivisors K τ)

/-- `τ` acts on the group of nonzero fractional ideals. -/
noncomputable def idealAct (τ : K ≃ₐ[ℚ] K) :
    FracIdealUnit K →* FracIdealUnit K :=
  Units.map (fractionalAut K τ).toMonoidHom

/-- `τ` acts on nonzero field elements. -/
noncomputable def elementAct (τ : K ≃ₐ[ℚ] K) : Kˣ →* Kˣ :=
  Units.map τ.toRingEquiv.toRingHom.toMonoidHom

/-- The principal-ideal homomorphism `γ ↦ (γ)`. -/
noncomputable abbrev principalIdeal : Kˣ →* FracIdealUnit K :=
  toPrincipalIdeal (𝓞 K) K

/-- Embed a nonzero integral ideal in the group of fractional ideals. -/
noncomputable def idealUnit (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    FracIdealUnit K :=
  FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr
    (by simpa only [Ideal.zero_eq_bot] using hI)⟩

lemma coe_idealUnit (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (idealUnit K I hI : FracIdeal K) = (I : FracIdeal K) := by
  rfl

lemma localization_map_integerAut (τ : K ≃ₐ[ℚ] K) :
    IsLocalization.map (S := K) K (integerAut K τ).toRingHom
      (integerAut_preserves_nonZeroDivisors K τ) = τ.toRingEquiv.toRingHom := by
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  rw [IsLocalization.map_eq]
  rfl

lemma ideal_pointwise_smul_eq_map (τ : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    τ • I = Ideal.map (integerAut K τ).toRingHom I := by
  rw [Ideal.pointwise_smul_def]
  congr 1

lemma idealAct_idealUnit (τ : K ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (idealAct K τ (idealUnit K I hI) : FracIdeal K) =
      ((Ideal.map (integerAut K τ).toRingHom I : Ideal (𝓞 K)) : FracIdeal K) := by
  change fractionalAut K τ (I : FracIdeal K) = _
  exact FractionalIdeal.extended_coeIdeal_eq_map K
    (integerAut_preserves_nonZeroDivisors K τ) I

lemma idealAct_principalIdeal (τ : K ≃ₐ[ℚ] K) (γ : Kˣ) :
    idealAct K τ (principalIdeal K γ) =
      principalIdeal K (elementAct K τ γ) := by
  apply Units.ext
  change fractionalAut K τ (↑(toPrincipalIdeal (𝓞 K) K γ)) =
    ↑(toPrincipalIdeal (𝓞 K) K (elementAct K τ γ))
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal]
  change (FractionalIdeal.spanSingleton (𝓞 K)⁰ (γ : K)).extended K
    (integerAut_preserves_nonZeroDivisors K τ) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (τ (γ : K))
  rw [FractionalIdeal.extended_spanSingleton, localization_map_integerAut]
  rfl

end IdealAction

section ExponentAction
variable (p : ℕ)
variable (K : Type*) [Field K] [NumberField K]

/-- Group-ring exponentiation of an ideal: J^Theta = product_tau (tau J)^(Theta tau).
The product is over finite support and all exponents are integers.
In v4.33.1 MonoidAlgebra is a structure, so Finsupp.prod receives Theta.coeff. -/
noncomputable def ipow (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (Θ : R p K) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Finsupp.prod Θ.coeff (fun τ m => (idealAct K τ J) ^ m)

lemma ipow_zero (J : FracIdealUnit K) : ipow p K J 0 = 1 := by
  exact Finsupp.prod_zero_index

lemma ipow_add (J : FracIdealUnit K) (Θ Ψ : R p K) :
    ipow p K J (Θ + Ψ) = ipow p K J Θ * ipow p K J Ψ := by
  exact Finsupp.prod_add_index'
    (fun τ => zpow_zero (idealAct K τ J))
    (fun τ m n => zpow_add (idealAct K τ J) m n)

lemma ipow_single (J : FracIdealUnit K) (τ : G p K) (m : ℤ) :
    ipow p K J (MonoidAlgebra.single τ m) = (idealAct K τ J) ^ m := by
  exact Finsupp.prod_single_index (zpow_zero (idealAct K τ J))

lemma ipow_one (Θ : R p K) : ipow p K 1 Θ = 1 := by
  simp only [ipow, map_one, one_zpow, Finsupp.prod_fun_one]

lemma ipow_mul (I J : FracIdealUnit K) (Θ : R p K) :
    ipow p K (I * J) Θ = ipow p K I Θ * ipow p K J Θ := by
  simp only [ipow, Finsupp.prod, map_mul, mul_zpow, Finset.prod_mul_distrib]

/-- For a fixed exponent, ideal exponentiation is a group homomorphism. -/
noncomputable def ipowHom (Θ : R p K) : FracIdealUnit K →* FracIdealUnit K where
  toFun J := ipow p K J Θ
  map_one' := ipow_one p K Θ
  map_mul' I J := ipow_mul p K I J Θ

/-- For a fixed ideal, exponentiation is additive in the group-ring exponent. -/
noncomputable def ipowAddHom (J : FracIdealUnit K) : R p K →+ Additive (FracIdealUnit K) where
  toFun Θ := Additive.ofMul (ipow p K J Θ)
  map_zero' := congrArg Additive.ofMul (ipow_zero p K J)
  map_add' Θ Ψ := congrArg Additive.ofMul (ipow_add p K J Θ Ψ)

lemma ipow_inv (J : FracIdealUnit K) (Θ : R p K) :
    ipow p K J⁻¹ Θ = (ipow p K J Θ)⁻¹ := by
  exact map_inv (ipowHom p K Θ) J

lemma ipow_zpow (J : FracIdealUnit K) (Θ : R p K) (n : ℤ) :
    ipow p K (J ^ n) Θ = (ipow p K J Θ) ^ n := by
  exact map_zpow (ipowHom p K Θ) J n

lemma ipow_zsmul (J : FracIdealUnit K) (Θ : R p K) (n : ℤ) :
    ipow p K J (n • Θ) = (ipow p K J Θ) ^ n := by
  exact congrArg Additive.toMul (map_zsmul (ipowAddHom p K J) n Θ)

lemma ipow_sum {ι : Type*} (s : Finset ι)
    (J : FracIdealUnit K) (E : ι → R p K) :
    ipow p K J (∑ i ∈ s, E i) = ∏ i ∈ s, ipow p K J (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, ipow_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ipow_add, ih]

lemma ipow_principalIdeal (γ : Kˣ) (Θ : R p K) :
    ipow p K (principalIdeal K γ) Θ =
      principalIdeal K (Θ.coeff.prod (fun τ m => (elementAct K τ γ) ^ m)) := by
  unfold ipow
  rw [map_finsuppProd]
  apply Finsupp.prod_congr
  intro τ hτ
  rw [idealAct_principalIdeal, map_zpow]

/-- The exponents taking a fixed ideal into the principal subgroup form a `ℤ`-submodule. -/
noncomputable def principalExponentSubmodule (J : FracIdealUnit K) :
    Submodule ℤ (R p K) where
  carrier := {Θ | ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ}
  zero_mem' := ⟨1, by rw [ipow_zero, map_one]⟩
  add_mem' := by
    rintro Θ Ψ ⟨γ, hγ⟩ ⟨δ, hδ⟩
    exact ⟨γ * δ, by rw [ipow_add, hγ, hδ, map_mul]⟩
  smul_mem' := by
    rintro n Θ ⟨γ, hγ⟩
    exact ⟨γ ^ n, by rw [ipow_zsmul, hγ, map_zpow]⟩

lemma coe_ipow_nat_sum {ι : Type*} [Fintype ι]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (τ : ι → G p K) (n : ι → ℕ) :
    (ipow p K (idealUnit K I hI)
      (∑ i, MonoidAlgebra.single (τ i) (n i : ℤ)) : FracIdeal K) =
      ((∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i :
        Ideal (𝓞 K)) : FracIdeal K) := by
  classical
  rw [ipow_sum]
  simp only [ipow_single, zpow_natCast]
  change (Units.coeHom (FracIdeal K))
    (∏ i, idealAct K (τ i) (idealUnit K I hI) ^ n i) =
      (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K)
        (∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i)
  simp only [map_prod, map_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun A : FracIdeal K => A ^ n i)
    (idealAct_idealUnit K (τ i) I hI)

lemma principal_of_integral_factorization {ι : Type*} [Fintype ι]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (τ : ι → G p K) (n : ι → ℕ)
    (Γ : 𝓞 K) (hΓ : (Γ : K) ≠ 0)
    (hfactor : Ideal.span {Γ} =
      ∏ i, (Ideal.map (integerAut K (τ i)).toRingHom I) ^ n i) :
    ipow p K (idealUnit K I hI)
      (∑ i, MonoidAlgebra.single (τ i) (n i : ℤ)) =
      principalIdeal K (Units.mk0 (Γ : K) hΓ) := by
  apply Units.ext
  rw [coe_ipow_nat_sum, ← hfactor, coe_toPrincipalIdeal,
    FractionalIdeal.coeIdeal_span_singleton]
  rfl

end ExponentAction

end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.ValueBound. -/

section
open scoped BigOperators

noncomputable section
namespace Catalan

variable (p : ℕ) [hp : Fact p.Prime]

lemma cyclotomic_pow_growth (n : ℕ) (hn : 5 ≤ n) :
    (n : ℤ) < (2 : ℤ) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ, Nat.cast_succ]
      have hpow : 0 ≤ (2 : ℤ) ^ (n - 2) := pow_nonneg (by norm_num) _
      nlinarith

lemma cyclotomic_neg_sum_bound (t : ℤ) (ht : 2 ≤ t) (m : ℕ) :
    t ^ (3 + 2 * m) ≤
      ∑ i ∈ Finset.range (5 + 2 * m), (-t) ^ i := by
  have ht0 : 0 ≤ t := by omega
  have hbase : t ^ 3 ≤ ∑ i ∈ Finset.range 5, (-t) ^ i := by
    norm_num [Finset.sum_range_succ]
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t * (t - 1))]
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
      let n : ℕ := 5 + 2 * m
      have hnodd : Odd n := by
        dsimp [n]
        exact ⟨2 + m, by omega⟩
      have hrec :
          (∑ i ∈ Finset.range (n + 2), (-t) ^ i) =
            (∑ i ∈ Finset.range n, (-t) ^ i) + (-t) ^ n + (-t) ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hpair : (-t) ^ n + (-t) ^ (n + 1) = t ^ n * (t - 1) := by
        rw [hnodd.neg_pow, pow_succ, hnodd.neg_pow]
        ring
      have htn : 0 ≤ t ^ n := pow_nonneg ht0 _
      have hpairge : t ^ n ≤ (-t) ^ n + (-t) ^ (n + 1) := by
        rw [hpair]
        have htminus : (1 : ℤ) ≤ t - 1 := by omega
        nlinarith
      have hstep : t ^ n ≤ ∑ i ∈ Finset.range (n + 2), (-t) ^ i := by
        rw [hrec]
        have hi : t ^ (3 + 2 * m) ≤
            ∑ i ∈ Finset.range n, (-t) ^ i := by
          simpa [n] using ih
        have hpowold : 0 ≤ t ^ (3 + 2 * m) := pow_nonneg ht0 _
        have hsum : 0 ≤ ∑ i ∈ Finset.range n, (-t) ^ i := by
          nlinarith
        nlinarith [hpairge, hsum]
      dsimp [n] at hstep ⊢
      convert hstep using 1 <;> ring_nf

lemma cyclotomic_value_large (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    (p : ℤ) < |∑ i ∈ Finset.range p, x ^ i| := by
  have hp3_or_hp5 : p = 3 ∨ 5 ≤ p := by
    have hpprime : p.Prime := hp.out
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    · right
      by_contra hnot
      have hple : p ≤ 4 := by omega
      have hpge : 2 ≤ p := hp.out.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · exact (hp3 rfl).elim
      · norm_num at hpprime
  rcases hp3_or_hp5 with rfl | hp5
  · have hxne : x ≠ -2 := hexc rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one]
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx
      have hpoly : 0 ≤ 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1)]
      rw [abs_of_nonneg hpoly]
      have hstrict : (3 : ℤ) < 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x - 2)]
      exact hstrict
    · have hxneg : x < 0 := by omega
      rw [abs_of_neg hxneg] at hx
      have hxle : x ≤ -2 := by omega
      have hxle3 : x ≤ -3 := by
        by_contra h
        have : x = -2 := by omega
        exact hxne this
      have hpoly : 0 ≤ 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x + 1)]
      rw [abs_of_nonneg hpoly]
      have hstrict : (3 : ℤ) < 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x + 3)]
      exact hstrict
  · by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx
      have hsum : 0 ≤ ∑ i ∈ Finset.range p, x ^ i := by
        exact Finset.sum_nonneg (fun i hi => pow_nonneg hx0 _)
      have hlast : x ^ (p - 1) ≤ ∑ i ∈ Finset.range p, x ^ i := by
        apply Finset.single_le_sum
        · intro i hi
          exact pow_nonneg hx0 _
        · exact Finset.mem_range.mpr (by omega)
      have hgrowth := cyclotomic_pow_growth p hp5
      have hpow : (2 : ℤ) ^ (p - 2) ≤ x ^ (p - 1) := by
        calc
          (2 : ℤ) ^ (p - 2) ≤ x ^ (p - 2) :=
            pow_le_pow_left₀ (by norm_num) hx (p - 2)
          _ ≤ x ^ (p - 1) := by
            apply pow_le_pow_right₀
            · omega
            · omega
      rw [abs_of_nonneg hsum]
      exact lt_of_lt_of_le hgrowth (hpow.trans hlast)
    · have hxneg : x < 0 := by omega
      have ht : 2 ≤ -x := by
        rw [abs_of_neg hxneg] at hx
        exact hx
      have hpodd : Odd p := hp.out.odd_of_ne_two hp2
      obtain ⟨k, hpk⟩ := hpodd
      have hk2 : 2 ≤ k := by omega
      obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le hk2
      have hpm : p = 5 + 2 * m := by omega
      have hsub : p - 2 = 3 + 2 * m := by omega
      have hbound : (-x) ^ (p - 2) ≤
          ∑ i ∈ Finset.range p, x ^ i := by
        rw [hsub, hpm]
        simpa using cyclotomic_neg_sum_bound (-x) ht m
      have hgrowth := cyclotomic_pow_growth p hp5
      have hpow : (2 : ℤ) ^ (p - 2) ≤ (-x) ^ (p - 2) :=
        pow_le_pow_left₀ (by norm_num) ht (p - 2)
      have hsum : 0 ≤ ∑ i ∈ Finset.range p, x ^ i := by
        have htpos : 0 ≤ (-x) ^ (p - 2) := pow_nonneg (by omega) _
        nlinarith [hbound]
      rw [abs_of_nonneg hsum]
      exact lt_of_lt_of_le hgrowth (hpow.trans hbound)


end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.OtherPrime. -/

section
open NumberField
noncomputable section
namespace Catalan

lemma ideal_eq_prime_pow_of_prime_divisors {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P I : Ideal A) (hI : I ≠ ⊥)
    (honly : ∀ Q : Ideal A, Prime Q → Q ∣ I → Q = P) :
    ∃ n : ℕ, I = P ^ n := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ I hu =>
    exact ⟨0, by simpa only [pow_zero] using isUnit_iff_eq_one.mp hu⟩
  | h₃ I Q hI0 hQ ih =>
    have hQP : Q = P := honly Q hQ (dvd_mul_right Q I)
    obtain ⟨n, hn⟩ := ih hI0 (fun Q' hQ' hQI => honly Q' hQ' (hQI.trans (dvd_mul_left I Q)))
    exact ⟨n + 1, by rw [hQP, hn, pow_succ, mul_comm]⟩

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma map_ramifiedPrime (s : G p K) :
    Ideal.map (integerAut K s).toRingHom (ramifiedPrime p K) = ramifiedPrime p K := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hsroot : IsPrimitiveRoot (s (ζ p K)) p := (ζ_spec p K).map_of_injective s.injective
  rw [ramifiedPrime_eq_span, Ideal.map_span, Set.image_singleton]
  have he : integerAut K s ((ζ_spec p K).toInteger - 1) = hsroot.toInteger - 1 := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_one]
    rfl
  change Ideal.span {integerAut K s ((ζ_spec p K).toInteger - 1)} = _
  rw [he]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p (ζ_spec p K) hsroot).symm

lemma exists_other_prime_divisor_of_absNorm_gt (hp2 : p ≠ 2) (x : ℤ)
    (hnorm : p < Ideal.absNorm (Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1})) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ≠ ramifiedPrime p K ∧
      (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1}
  have hI0 : I ≠ ⊥ := by
    apply Ideal.span_singleton_eq_bot.not.mpr
    intro he
    apply x_sub_ζ_ne_zero p K x hp2
    have hc := congrArg (fun a : 𝓞 K => (a : K)) he
    change (x : K) - ζ p K = 0 at hc
    exact hc
  by_contra hno
  have honly (Q : Ideal (𝓞 K)) (hQ : Prime Q) (hQI : Q ∣ I) : Q = ramifiedPrime p K := by
    by_contra hne
    apply hno
    exact ⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero, hne,
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hQI)⟩
  obtain ⟨n, hn⟩ := ideal_eq_prime_pow_of_prime_divisors (ramifiedPrime p K) I hI0 honly
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let : Fintype (G p K) := Fintype.ofFinite _
  have hcard : 1 < Fintype.card (G p K) := by
    rw [Fintype.card_eq_nat_card]
    change 1 < Nat.card (K ≃ₐ[ℚ] K)
    rw [IsGalois.card_aut_eq_finrank, cyclotomic_degree p K]
    have := hp.out.two_le
    omega
  let : Nontrivial (G p K) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨s, hs⟩ := exists_ne (1 : G p K)
  have hxI : (x : 𝓞 K) - zetaConjInt p K 1 ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have helem : integerAut K s ((x : 𝓞 K) - zetaConjInt p K 1) =
      (x : 𝓞 K) - zetaConjInt p K s := by
    apply RingOfIntegers.ext
    change s ((x : K) - ζ p K) = (x : K) - s (ζ p K)
    simp only [map_sub, map_intCast]
  have hxmap : (x : 𝓞 K) - zetaConjInt p K s ∈
      Ideal.map (integerAut K s).toRingHom I := by
    rw [← helem]
    exact Ideal.mem_map_of_mem _ hxI
  rw [hn, Ideal.map_pow, map_ramifiedPrime] at hxmap
  have hle : ramifiedPrime p K ≤ ramifiedPrime p K ^ n := by
    apply (eq10 p K hp2 x 1 s hs.symm).trans
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · change (x : 𝓞 K) - zetaConjInt p K 1 ∈ ramifiedPrime p K ^ n
      rw [← hn]
      exact hxI
    · exact hxmap
  have hdiv : Ideal.absNorm I ∣ p := by
    rw [hn]
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [(ramifiedPrime_facts p K hp2).2.2.2] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd hp.out.pos hdiv)) hnorm

/-- Bilu Proposition 4.6: a conjugate factor has a prime divisor other than (1−ζ). -/
lemma exists_other_prime_divisor (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ≠ ramifiedPrime p K ∧
      (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q := by
  apply exists_other_prime_divisor_of_absNorm_gt p K hp2 x
  rw [absNorm_span_x_sub_zeta]
  have h := cyclotomic_value_large p hp2 x hx hexc
  have h' : (p : ℤ) < ((∑ i ∈ Finset.range p, x ^ i).natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast h'

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.Orders. -/

section
/-! Integer-valued multiplicative orders of a group-ring power. -/
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]
local instance ordersFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma order_upow (v : Kˣ →* Multiplicative ℤ) (a : Kˣ) (Θ : R p K) :
    (v (upow p K a Θ)).toAdd =
      ∑ τ : G p K, Θ.coeff τ * (v (actUnit p K τ a)).toAdd := by
  rw [upow_fintype, map_prod]
  simp only [map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.PrimeOrder. -/

section
/-! Positive integer orders on field units at a nonzero prime ideal. -/
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
namespace Catalan
variable (K : Type*) [Field K] [NumberField K]

/-- The exponent of a prime in the principal fractional ideal of a field unit. -/
def primeOrder (Q : HeightOneSpectrum (𝓞 K)) : Kˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd
    (FractionalIdeal.count K Q (principalIdeal K a : FracIdeal K))
  map_one' := by
    change Multiplicative.ofAdd (FractionalIdeal.count K Q _) = 1
    rw [map_one, Units.val_one, FractionalIdeal.count_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Units.val_mul, FractionalIdeal.count_mul K Q
      (Units.ne_zero _) (Units.ne_zero _)]
    rfl

lemma primeOrder_integral (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) :
    (primeOrder K Q a).toAdd = FractionalIdeal.count K Q (Ideal.span {z} : FracIdeal K) := by
  change FractionalIdeal.count K Q (principalIdeal K a : FracIdeal K) = _
  rw [coe_toPrincipalIdeal, hz, FractionalIdeal.coeIdeal_span_singleton]

lemma primeOrder_integral_nonneg (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) : 0 ≤ (primeOrder K Q a).toAdd := by
  rw [primeOrder_integral K Q a z hz]
  exact FractionalIdeal.count_coe_nonneg K Q _

lemma primeOrder_integral_pos_iff (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) : 0 < (primeOrder K Q a).toAdd ↔ z ∈ Q.asIdeal := by
  have hz0 : z ≠ 0 := by
    intro h
    apply Units.ne_zero a
    rw [hz, h]
    rfl
  have hI0 : Ideal.span {z} ≠ (0 : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr hz0
  rw [primeOrder_integral K Q a z hz, FractionalIdeal.count_coe K Q hI0,
    Nat.cast_pos, Nat.pos_iff_ne_zero, Associates.count_ne_zero_iff_dvd hI0 Q.irreducible,
    Ideal.dvd_span_singleton]

lemma primeOrder_integral_eq_zero (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) (hnot : z ∉ Q.asIdeal) : (primeOrder K Q a).toAdd = 0 := by
  have hn := primeOrder_integral_nonneg K Q a z hz
  have hp := (primeOrder_integral_pos_iff K Q a z hz).not.mpr hnot
  omega

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.Separation. -/

section
/-! Separation of the conjugate factors x−σ(ζ) by integer-valued orders. -/
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance separationDecidableEqG : DecidableEq (G p K) := Classical.decEq _

lemma coe_actUnit_xmζ (hp2 : p ≠ 2) (x : ℤ) (s : G p K) :
    (actUnit p K s (xmζ p K x hp2) : K) =
      ((x : 𝓞 K) - zetaConjInt p K s : 𝓞 K) := by
  change s ((x : K) - ζ p K) = (x : K) - s (ζ p K)
  simp only [map_sub, map_intCast]

lemma other_prime_not_mem_conjugate (hp2 : p ≠ 2) (x : ℤ)
    (Q : HeightOneSpectrum (𝓞 K)) (hQP : Q.asIdeal ≠ ramifiedPrime p K)
    (hxQ : (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q.asIdeal)
    (s : G p K) (hs : s ≠ 1) :
    (x : 𝓞 K) - zetaConjInt p K s ∉ Q.asIdeal := by
  intro hxs
  have hle : ramifiedPrime p K ≤ Q.asIdeal := by
    apply (eq10 p K hp2 x 1 s hs.symm).trans
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxQ
    · exact hxs
  have hf := ramifiedPrime_facts p K hp2
  exact hQP ((hf.1.isMaximal hf.2.1).eq_of_le Q.isPrime.ne_top hle).symm

lemma exists_separating_orders (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ ∃ v : G p K → (Kˣ →* Multiplicative ℤ),
      ∀ s t : G p K,
        (v s (actUnit p K t (xmζ p K x hp2))).toAdd = if s = t then ℓ else 0 := by
  classical
  obtain ⟨Q, hQ, hQ0, hQP, hxQ⟩ := exists_other_prime_divisor p K hp2 x hx hexc
  let P : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ, hQ0⟩
  let w := primeOrder K P
  let u := xmζ p K x hp2
  let ℓ : ℤ := (w u).toAdd
  have hupos : 0 < ℓ := by
    apply (primeOrder_integral_pos_iff K P u ((x : 𝓞 K) - zetaConjInt p K 1) ?_).mpr hxQ
    change (x : K) - ζ p K = (x : K) - ζ p K
    rfl
  let v : G p K → (Kˣ →* Multiplicative ℤ) := fun s => w.comp (actUnit p K s⁻¹)
  refine ⟨ℓ, hupos, v, ?_⟩
  intro s t
  change (w (actUnit p K s⁻¹ (actUnit p K t u))).toAdd = _
  rw [← actUnit_mul]
  by_cases hst : s = t
  · subst t
    rw [inv_mul_cancel, if_pos rfl]
    rfl
  · rw [if_neg hst]
    have hne : s⁻¹ * t ≠ 1 := by
      intro h
      exact hst (inv_mul_eq_one.mp h)
    exact primeOrder_integral_eq_zero K P _
      ((x : 𝓞 K) - zetaConjInt p K (s⁻¹ * t))
      (coe_actUnit_xmζ p K hp2 x (s⁻¹ * t))
      (other_prime_not_mem_conjugate p K hp2 x P hQP hxQ (s⁻¹ * t) hne)

local instance separationFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma upow_eq_one_iff (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) (Θ : R p K) :
    upow p K (xmζ p K x hp2) Θ = 1 ↔ Θ = 0 := by
  constructor
  · intro h
    obtain ⟨ℓ, hℓ, v, hv⟩ := exists_separating_orders p K hp2 x hx hexc
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro σ
    have hc := order_upow p K (v σ) (xmζ p K x hp2) Θ
    rw [h, map_one] at hc
    have hsum : (∑ τ : G p K, Θ.coeff τ *
        (v σ (actUnit p K τ (xmζ p K x hp2))).toAdd) = Θ.coeff σ * ℓ := by
      simp only [hv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hsum] at hc
    have hmul : Θ.coeff σ * ℓ = 0 := hc.symm
    have hz := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hℓ)
    simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hz
  · rintro rfl
    exact upow_zero p K _

variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma alpha_ne_one (hp2 : p ≠ 2) (hx : 2 ≤ |x|)
    (hexc : p = 3 → x ≠ -2) (Θ : mihIdeal p K q x hp2) (hΘ : Θ.val ≠ 0) :
    alpha p K q x hp2 Θ ≠ 1 := by
  intro ha
  have h := alpha_pow p K q x hp2 Θ
  rw [ha, one_pow] at h
  exact hΘ ((upow_eq_one_iff p K hp2 x hx hexc Θ.val).mp h.symm)

end Catalan
end
end

/- Adapted from Catalan.Counting.SmallBall. -/

section
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime]

lemma augBall_eq_singleton_of_lt_two
    (x : ℤ) (hp2 : p ≠ 2) (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r < 2) :
    augBall p K q x hp2 r = {0} := by
  ext Θ
  constructor
  · intro hΘ
    exact Set.mem_singleton_iff.mpr
      (aug_size_lt_two p K Θ hΘ.2.1 (hΘ.2.2.trans_lt hr2))
  · intro hΘ
    have hΘ0 : Θ = 0 := Set.mem_singleton_iff.mp hΘ
    subst Θ
    exact ⟨(mihIdeal p K q x hp2).zero_mem, weight_zero p K,
      by simpa only [size_zero, Int.cast_zero] using hr0⟩

lemma card_aug_ball_le_of_q_eq_two
    (x : ℤ) (hp2 : p ≠ 2) (hq : q = 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (augBall p K q x hp2 ((2 - ε) * (q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hr0 : 0 ≤ (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg q)) (by linarith)
  have hr2 : (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) < 2 := by
    apply (div_lt_iff₀ (show 0 < (p : ℝ) - 1 by linarith)).mpr
    rw [hq]
    norm_num
    nlinarith
  rw [augBall_eq_singleton_of_lt_two p K q x hp2 _ hr0 hr2, Set.ncard_singleton, hq]
  norm_num



end Catalan
end
end

/- Adapted from Catalan.Mihailescu.KernelCardinality. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma phase_kernel (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (φ : K →+* ℂ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (hx : 1 < (|x| : ℝ)) (Θ : mihAug p K q x hp2)
    (hs : (size p K Θ.val : ℝ) ≤ 2 * mihRadius p q ε)
    (hξ : xi p K q x φ hp2 hx Θ = 1) : Θ.val = 0 := by
  by_contra hΘ
  obtain ⟨hX, hr, ht⟩ := h8_consequences p q hp2 x ε hε0 hε1 h8
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hd : 2 ≤ p - 1 := by omega
  have hdcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hs0 : (0 : ℝ) < size p K Θ.val := by
    have hn := size_nonneg p K Θ.val
    have hz : size p K Θ.val ≠ 0 := by
      intro hz; exact hΘ ((size_eq_zero_iff p K Θ.val).mp hz)
    exact_mod_cast (lt_of_le_of_ne hn (Ne.symm hz))
  let A : Kˣ := augAlpha p K q x hp2 Θ
  have hAunit : A ≠ 1 := by
    apply alpha_ne_one p K q x hp2
    · exact_mod_cast (show (2 : ℝ) ≤ (|x| : ℝ) by linarith)
    · intro _ heq
      have hX' := hX
      rw [heq] at hX'
      norm_num at hX'
    · exact hΘ
  have hA : (A : K) ≠ 1 := by
    intro ha; exact hAunit (Units.ext ha)
  have hAc : φ (A : K) ≠ 0 := by
    intro ha
    have : (A : K) = 0 := φ.injective (by rw [map_zero]; exact ha)
    exact A.ne_zero this
  have hb := (xi_small_log p K q x φ hp2 hx (mihRadius p q ε) hr Θ hs).1
  have hlog : ‖Complex.log (φ (A : K))‖ ≤
      (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) := by
    simpa only [hξ, OneMemClass.coe_one, Units.val_one, div_one, alphaC] using hb
  have hrat := small_ratio_le ((p : ℝ) - 1) (q : ℝ) (|x| : ℝ) ε
    (size p K Θ.val : ℝ) (by
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith) hq0 hX hε0 (le_of_lt hs0) hs
  have hlogπ : ‖Complex.log (φ (A : K))‖ ≤ Real.pi / 5 := by
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hU : ‖φ ((A : K) - 1)‖ ≤ (7 / 5 : ℝ) *
      ((size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1))) := by
    rw [map_sub, map_one, ← Complex.exp_log hAc]
    exact (expm1_seven_fifths _ hlogπ).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hHa := prop47_height p K q x hp2 ⟨Θ.val, Θ.property.1⟩
  have hw : weight p K Θ.val = 0 := Θ.property.2
  simp only [hw, Int.cast_zero, abs_zero, add_zero] at hHa
  have hH : logHeight ((A : K) - 1) ≤
      (size p K Θ.val : ℝ) / (2 * (q : ℝ)) * Real.log ((|x| : ℝ) + 1) +
        Real.log 2 := by
    have h := height_sub_le (A : K) 1
    rw [height_one] at h
    change logHeight (A : K) ≤ _ at hHa
    linarith
  have hL := height_liouville_complex φ (embedding_isComplex p K hp2 φ)
    ((A : K) - 1) (sub_ne_zero.mpr hA)
  rw [cyclotomic_degree p K] at hL
  apply prop49_real_contradiction (p - 1) hd (q : ℝ) (|x| : ℝ) ε
    (size p K Θ.val : ℝ) (logHeight ((A : K) - 1)) ‖φ ((A : K) - 1)‖
    hq0 hX hε0 hε1 hs0
  · simpa only [hdcast, mihRadius] using hs
  · simpa only [hdcast] using ht
  · exact hH
  · exact norm_nonneg _
  · exact hU
  · exact hL

lemma phase_injective_ball (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (φ : K →+* ℂ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) (hx : 1 < (|x| : ℝ)) :
    Function.Injective (fun Θ : augBall p K q x hp2 (mihRadius p q ε) =>
      xi p K q x φ hp2 hx ⟨Θ.val, Θ.property.1, Θ.property.2.1⟩) := by
  intro Θ Ψ heq
  let A : mihAug p K q x hp2 := ⟨Θ.val, Θ.property.1, Θ.property.2.1⟩
  let B : mihAug p K q x hp2 := ⟨Ψ.val, Ψ.property.1, Ψ.property.2.1⟩
  have hs : (size p K (A - B).val : ℝ) ≤ 2 * mihRadius p q ε := by
    have h := size_sub_le p K Θ.val Ψ.val
    have hc : (size p K (Θ.val - Ψ.val) : ℝ) ≤
        (size p K Θ.val : ℝ) + (size p K Ψ.val : ℝ) := by exact_mod_cast h
    have hΘ := Θ.property.2.2
    have hΨ := Ψ.property.2.2
    change (size p K (Θ.val - Ψ.val) : ℝ) ≤ _
    linarith
  have hξ : xi p K q x φ hp2 hx (A - B) = 1 := by
    rw [xi_sub p K q x φ hp2 hpq hq2 hx]
    change xi p K q x φ hp2 hx A = xi p K q x φ hp2 hx B at heq
    rw [heq, div_self']
  have hz := phase_kernel p K q x hp2 hpq hq2 φ ε hε0 hε1 h8 hx (A - B) hs hξ
  apply Subtype.ext
  exact sub_eq_zero.mp hz

/-- Bilu (2005), Theorem 4.1. The frozen statement, including its q=2 case. -/
lemma card_aug_ball_le (hp2 : p ≠ 2) (hpq : p ≠ q) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max ((36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ^ (1 / ε))
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) :
    Set.ncard {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧
      (size p K Θ : ℝ) ≤ (2 - ε) * q / (p - 1)} ≤ q := by
  classical
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hqp : q < p
  · have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    have hqp' : (q : ℝ) ≤ (p : ℝ) - 1 := by
      have h : (q : ℝ) + 1 ≤ p := by exact_mod_cast (show q + 1 ≤ p by omega)
      linarith
    have hr : (2 - ε) * q / (p - 1 : ℝ) < 2 := by
      apply (div_lt_iff₀ hd).mpr
      nlinarith [mul_pos hε0 hq0]
    have hsub : {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧
        (size p K Θ : ℝ) ≤ (2 - ε) * q / (p - 1)} ⊆ {0} := by
      intro Θ hΘ
      exact Set.mem_singleton_iff.mpr
        (aug_size_lt_two p K Θ hΘ.2.1 (hΘ.2.2.trans_lt hr))
    calc
      _ ≤ Set.ncard ({0} : Set (R p K)) :=
        Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton _
      _ ≤ q := (Fact.out : q.Prime).one_le
  · have hpq' : p < q := by omega
    have hq2 : q ≠ 2 := by omega
    have h8' : (|x| : ℝ) ≥ max (mihThreshold p ε)
        (4 / Real.pi * (q : ℝ) / (p - 1) + 1) := h8
    have hx : 1 < (|x| : ℝ) := by
      have hX := (h8_consequences p q hp2 x ε hε0 hε1 h8').1
      linarith
    let φ : K →+* ℂ := (Classical.choice (inferInstance : Nonempty (InfinitePlace K))).embedding
    let S := augBall p K q x hp2 (mihRadius p q ε)
    let instKernelBallFintype : Fintype S := (finite_aug_ball p K q x hp2 (mihRadius p q ε)).fintype
    let instKernelRootsFintype : Fintype (rootsOfUnity q ℂ) := Fintype.ofFinite _
    change Set.ncard S ≤ q
    rw [← Set.fintypeCard_eq_ncard]
    calc
      Fintype.card S ≤ Fintype.card (rootsOfUnity q ℂ) :=
        Fintype.card_le_of_injective _
          (phase_injective_ball p K q x hp2 hpq hq2 φ ε hε0 hε1 h8' hx)
      _ = Nat.card (rootsOfUnity q ℂ) := (Nat.card_eq_fintype_card).symm
      _ ≤ q := card_rootsOfUnity (k := q) (R := ℂ)


end Catalan
end
end

/- Adapted from Catalan.Height.LocalBounds. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_lt_of_local_bounds (a : L) (C D : ℝ) (hC : 1 < C)
    (harch : ∀ w : InfinitePlace L, w a < C)
    (hf : (∑ᶠ v : FinitePlace L, Real.log (max (v a) 1)) ≤ D) :
    logHeight a < Real.log C + D / (Module.finrank ℚ L : ℝ) := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have harch_sum :
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) <
        (Module.finrank ℚ L : ℝ) * Real.log C := by
    have hterm (w : InfinitePlace L) :
        (w.mult : ℝ) * Real.log (max (w a) 1) <
          (w.mult : ℝ) * Real.log C := by
      have hmax : max (w a) 1 < C := max_lt (harch w) hC
      have hmax_pos : 0 < max (w a) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right (w a) 1)
      have hlog : Real.log (max (w a) 1) < Real.log C :=
        Real.log_lt_log hmax_pos hmax
      have hmult : (0 : ℝ) < (w.mult : ℝ) := by
        exact_mod_cast (NumberField.InfinitePlace.mult_pos : 0 < w.mult)
      exact mul_lt_mul_of_pos_left hlog hmult
    have hsum := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (InfinitePlace L)))
      (Finset.univ_nonempty) (fun w _hw => hterm w)
    calc
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) <
          ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log C := hsum
      _ = (Module.finrank ℚ L : ℝ) * Real.log C := by
        rw [← Finset.sum_mul, ← Nat.cast_sum,
          NumberField.InfinitePlace.sum_mult_eq]
  have htotal :
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) +
          ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1) <
        (Module.finrank ℚ L : ℝ) * Real.log C + D :=
    add_lt_add_of_lt_of_le harch_sum hf
  have hscaled := mul_lt_mul_of_pos_left htotal (inv_pos.mpr hd)
  unfold logHeight
  calc
    (↑(Module.finrank ℚ L))⁻¹ *
          ((∑ w : InfinitePlace L,
              (w.mult : ℝ) * Real.log (max (w a) 1)) +
            ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1)) <
        (↑(Module.finrank ℚ L))⁻¹ *
          ((Module.finrank ℚ L : ℝ) * Real.log C + D) := hscaled
    _ = Real.log C + D / (Module.finrank ℚ L : ℝ) := by
      field_simp

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.FiniteLogSum. -/

section
namespace Catalan
open NumberField

lemma finite_log_inverse_sum_le_of_lower
    (K : Type*) [Field K] [NumberField K]
    (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) (a : K) (ha : a ≠ 0)
    (hlower : ∀ v : FinitePlace K, (v (m : K)) ^ r ≤ v a) :
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤
      r * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmp (v : FinitePlace K) : 0 < v (m : K) := FinitePlace.pos_iff.mpr hmK
  have hml (v : FinitePlace K) : v (m : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (fun x y => FinitePlace.add_le v x y)
  have hpoint (v : FinitePlace K) :
      Real.log (max (v a⁻¹) 1) ≤ -r * Real.log (v (m : K)) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hmp v) r) (hlower v)
    rw [Real.log_rpow (hmp v)] at hlog
    have hmLog : Real.log (v (m : K)) ≤ 0 := Real.log_nonpos (hmp v).le (hml v)
    by_cases hv : v a⁻¹ ≤ 1
    · rw [max_eq_right hv, Real.log_one]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr) hmLog
    · rw [max_eq_left (le_of_not_ge hv), map_inv₀, Real.log_inv]
      linarith
  have hfa : Function.HasFiniteSupport
      (fun v : FinitePlace K => Real.log (max (v a⁻¹) 1)) := by
    apply (FinitePlace.hasFiniteMulSupport (inv_ne_zero ha)).subset
    intro v hv
    change v a⁻¹ ≠ 1
    intro h
    have hv' : Real.log (max (v a⁻¹) 1) ≠ 0 := hv
    exact hv' (by simp [h])
  have hfm : Function.HasFiniteSupport
      (fun v : FinitePlace K => -r * Real.log (v (m : K))) := by
    apply (FinitePlace.hasFiniteMulSupport hmK).subset
    intro v hv
    change v (m : K) ≠ 1
    intro h
    have hv' : -r * Real.log (v (m : K)) ≠ 0 := hv
    exact hv' (by simp [h])
  have hsum : (∑ᶠ v : FinitePlace K, Real.log (v (m : K))) =
      -(Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
    rw [← Real.log_finprod hmp, FinitePlace.prod_eq_inv_abs_norm hmK, Algebra.norm_natCast]
    simp [Real.log_inv, Real.log_pow]
  calc
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤
        ∑ᶠ v : FinitePlace K, -r * Real.log (v (m : K)) :=
      finsum_le_finsum' hfa hfm hpoint
    _ = -r * (∑ᶠ v : FinitePlace K, Real.log (v (m : K))) :=
      (mul_finsum _ _).symm
    _ = r * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by rw [hsum]; ring

end Catalan
end

/- Adapted from Catalan.Mihailescu.RadiusTwoArithmetic. -/

section
noncomputable section
namespace Catalan

lemma prop42_real_contradiction (d n P X H : ℝ) (hd : 0 < d)
    (hn : 0 < n) (hP : 0 < P) (hX : 0 < X)
    (hH : H < Real.log (0.8 * n) + Real.log P / d)
    (hrec : Real.log X ≤ n * H + 3 * Real.log 2)
    (hbig : 8 * (0.8 * n * P ^ (1 / d)) ^ n ≤ X) : False := by
  have hn08 : 0 < 0.8 * n := mul_pos (by norm_num) hn
  have hPpow : 0 < P ^ (1 / d) := Real.rpow_pos_of_pos hP _
  have hbase : 0 < 0.8 * n * P ^ (1 / d) := mul_pos hn08 hPpow
  have hpown : 0 < (0.8 * n * P ^ (1 / d)) ^ n := Real.rpow_pos_of_pos hbase _
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 8) hpown) hbig
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hpown.ne', Real.log_rpow hbase,
    Real.log_mul hn08.ne' hPpow.ne', Real.log_rpow hP, hlog8] at hlog
  have hh := mul_lt_mul_of_pos_left hH hn
  simp only [div_eq_mul_inv, one_mul] at hlog hH hh
  nlinarith

lemma cor43_power_domination (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p < q) :
    36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2) ≤ 8 * (0.8 * q) ^ q := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hqr : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have hd0 : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have ht : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
  have hleft : 36 * (2 : ℝ) ^ (p - 1) / ((p - 1 : ℝ) ^ 2) ≤
      9 * (2 : ℝ) ^ (p - 1) := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd4 ht]
  have hb : (2 : ℝ) ≤ 0.8 * q := by linarith
  have hr : 2 * (2 : ℝ) ^ (p - 1) ≤ (0.8 * q) ^ q := by
    calc
      2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hpq.le
      _ ≤ (0.8 * q) ^ q := pow_le_pow_left₀ (by norm_num) hb q
  exact hleft.trans (by nlinarith)

/-- Bilu's p' in equation (9). -/
def pPrime (p : ℕ) (x : ℤ) : ℕ := if x ≡ 1 [ZMOD p] then 1 else p

lemma pPrime_pos (p : ℕ) [Fact p.Prime] (x : ℤ) : 0 < pPrime p x := by
  unfold pPrime
  split_ifs
  · norm_num
  · exact (Fact.out : p.Prime).pos

lemma radius_ge_one (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ε : ℝ)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1) : 1 ≤ mihRadius p q ε := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold mihRadius
  apply (le_div_iff₀ hd).mpr
  linarith

lemma h9_implies_h8 (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : ℤ)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h9 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q)) :
    (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1) := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hq3 : 3 ≤ q := by have h := (Fact.out : q.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpp : 1 ≤ (pPrime p x : ℝ) := by exact_mod_cast pPrime_pos p x
  have hppr : 1 ≤ (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) :=
    Real.one_le_rpow hpp (le_of_lt (one_div_pos.mpr hd))
  have hb : 0.8 * (q : ℝ) ≤ 0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) :=
    le_mul_of_one_le_right (by positivity) hppr
  have hb1 : 1 ≤ 0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) := by
    linarith
  have hpow : 0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) ≤
      (0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q := by
    exact le_self_pow₀ hb1 (Fact.out : q.Prime).ne_zero
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoef : 4 / Real.pi ≤ (2 : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  have hquot : 4 / Real.pi * (q : ℝ) / (p - 1) ≤ q := by
    apply (div_le_iff₀ hd).mpr
    have h1 := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ q)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ p - 1 by linarith)
      (by positivity : (0 : ℝ) ≤ q)
    nlinarith
  apply max_le_iff.mpr
  refine ⟨(max_le_iff.mp h9).1, ?_⟩
  have hlarge := (max_le_iff.mp h9).2
  nlinarith

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.FiniteValues. -/

section
noncomputable section
namespace Catalan
open NumberField

lemma finitePlace_integral_le_one (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a : 𝓞 K) : v (a : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal a

lemma finitePlace_le_of_dvd (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a b : 𝓞 K) (hab : a ∣ b) : v (b : K) ≤ v (a : K) := by
  obtain ⟨c, rfl⟩ := hab
  change v ((a : K) * (c : K)) ≤ v (a : K)
  rw [map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (finitePlace_integral_le_one K v c)

lemma finitePlace_eq_of_span_eq (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a b : 𝓞 K)
    (hab : Ideal.span {a} = Ideal.span {b}) : v (a : K) = v (b : K) := by
  have h : Associated a b := Ideal.span_singleton_eq_span_singleton.mp hab
  exact le_antisymm (finitePlace_le_of_dvd K v b a h.symm.dvd)
    (finitePlace_le_of_dvd K v a b h.dvd)

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma finitePlace_root_distance_pow (v : FinitePlace K) (τ : G p K) :
    v (1 - τ (ζ p K)) ^ (p - 1) = v (p : K) := by
  have hz : IsPrimitiveRoot (τ (ζ p K)) p := (ζ_spec p K).map_of_injective τ.injective
  have hspan : Ideal.span {((hz.toInteger - 1) ^ (p - 1))} =
      Ideal.span {(p : 𝓞 K)} :=
    Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz)
  have h := finitePlace_eq_of_span_eq K v _ _ hspan
  change v ((τ (ζ p K) - 1) ^ (p - 1)) = v (p : K) at h
  rw [map_pow, ← neg_sub (1 : K) (τ (ζ p K)), map_neg_eq_map v] at h
  exact h

lemma finitePlace_root_difference_pow (hp2 : p ≠ 2) (v : FinitePlace K)
    (σ τ : G p K) (hst : σ ≠ τ) :
    v (τ (ζ p K) - σ (ζ p K)) ^ (p - 1) = v (p : K) := by
  have hspan : Ideal.span {(zetaConjInt p K τ - zetaConjInt p K σ) ^ (p - 1)} =
      Ideal.span {(p : 𝓞 K)} := by
    rw [← Ideal.span_singleton_pow, difference_ideal p K hp2 τ σ hst.symm,
      (ramifiedPrime_facts p K hp2).2.2.1]
  have h := finitePlace_eq_of_span_eq K v _ _ hspan
  change v ((τ (ζ p K) - σ (ζ p K)) ^ (p - 1)) = v (p : K) at h
  rwa [map_pow] at h

end Cyclotomic
end Catalan
end
end

/- Adapted from Catalan.Mihailescu.PowerDifference. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_power_difference (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (σ τ : G p K)
    (hshape : Θ.val = MonoidAlgebra.single σ 1 - MonoidAlgebra.single τ 1) :
    (((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q) - 1 =
      (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
  let u : Kˣ := xmζ p K x hp2
  have hαpowU : (augAlpha p K q x hp2 Θ) ^ q = upow p K u Θ.val := by
    simpa only [augAlpha, u] using
      (alpha_pow p K q x hp2 ⟨Θ.val, Θ.property.1⟩)
  have hαpowK : ((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      (upow p K u Θ.val : K) := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun a : Kˣ => (a : K)) hαpowU
  have hupowU : upow p K u Θ.val =
      actUnit p K σ u * (actUnit p K τ u)⁻¹ := by
    rw [hshape, sub_eq_add_neg, upow_add, upow_neg, upow_single, upow_single]
    simp only [zpow_one]
  have hσval : (actUnit p K σ u : K) = σ ((x : K) - ζ p K) := by
    change σ ((x : K) - ζ p K) = _
    rfl
  have hτval : (actUnit p K τ u : K) = τ ((x : K) - ζ p K) := by
    change τ ((x : K) - ζ p K) = _
    rfl
  have hτden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun z : K => τ.symm z) hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
  have hratio : ((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      ((x : K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
    rw [hαpowK, hupowU]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, hσval, hτval]
    rw [map_sub, map_intCast, map_sub, map_intCast]
    simp only [div_eq_mul_inv]
  rw [hratio]
  field_simp [hτden]
  ring

end Catalan
end
end

/- Adapted from Catalan.Cyclotomic.Augmentation. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

private lemma nonneg_size_one_single (A : R p K)
    (hA : ∀ τ, 0 ≤ A.coeff τ) (hs : size p K A = 1) :
    ∃ σ : G p K, A = MonoidAlgebra.single σ 1 := by
  classical
  let : Fintype (G p K) := Fintype.ofFinite _
  have hsum : ∑ τ : G p K, A.coeff τ = 1 := by
    simpa only [size_eq_sum, abs_of_nonneg (hA _)] using hs
  obtain ⟨σ, _, hσpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun τ (_ : τ ∈ (Finset.univ : Finset (G p K))) => hA τ)).mp
      (show (0 : ℤ) < ∑ τ : G p K, A.coeff τ by omega)
  have hσle : A.coeff σ ≤ 1 := by
    simpa only [hsum] using Finset.single_le_sum (fun τ _ => hA τ) (Finset.mem_univ σ)
  have hσ : A.coeff σ = 1 := by omega
  have herase : ∑ τ ∈ (Finset.univ : Finset (G p K)).erase σ, A.coeff τ = 0 := by
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (G p K)))
      (f := fun τ => A.coeff τ) (Finset.mem_univ σ)
    omega
  refine ⟨σ, ?_⟩
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro τ
  by_cases hτσ : τ = σ
  · subst τ
    simpa using hσ
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hA τ)).mp herase
      τ (Finset.mem_erase.mpr ⟨hτσ, Finset.mem_univ τ⟩)
    simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply, hτσ, Ne.symm hτσ] using hzero

lemma aug_size_two_shape (Θ : R p K) (hw : weight p K Θ = 0)
    (hs : size p K Θ ≤ 2) (hΘ : Θ ≠ 0) :
    ∃ σ τ : G p K, σ ≠ τ ∧
      Θ = MonoidAlgebra.single σ 1 - MonoidAlgebra.single τ 1 := by
  obtain ⟨hparts, hspl, hwpl⟩ := part_identities p K Θ
  have hp := size_nonneg p K (posPart p K Θ)
  have hn := size_nonneg p K (negPart p K Θ)
  have hsize : size p K Θ ≠ 0 := (size_eq_zero_iff p K Θ).not.mpr hΘ
  have hpone : size p K (posPart p K Θ) = 1 := by omega
  have hnone : size p K (negPart p K Θ) = 1 := by omega
  obtain ⟨σ, hσ⟩ := nonneg_size_one_single p K (posPart p K Θ)
    (fun τ => le_max_right (Θ.coeff τ) 0) hpone
  obtain ⟨τ, hτ⟩ := nonneg_size_one_single p K (negPart p K Θ)
    (fun τ => le_max_right (-Θ.coeff τ) 0) hnone
  refine ⟨σ, τ, ?_, ?_⟩
  · intro heq
    apply hΘ
    rw [hparts, hσ, hτ, heq, sub_self]
  · rw [hparts, hσ, hτ]
end Catalan
end
end

/- Adapted from Catalan.Mihailescu.NearOne. -/

section
namespace Catalan
open NumberField

lemma finite_power_near_one (K : Type*) [Field K] [NumberField K]
    (q : ℕ) (v : FinitePlace K) (a : K)
    (ha : v (a - 1) < 1) : v (a ^ q - 1) ≤ v (a - 1) := by
  have hva : v a ≤ 1 := by
    simpa only [sub_add_cancel, map_one, max_eq_right ha.le] using v.add_le (a - 1) 1
  induction q with
  | zero => simpa only [pow_zero, sub_self, map_zero] using apply_nonneg v (a - 1)
  | succ q ih =>
      have hid : a ^ (q + 1) - 1 = a * (a ^ q - 1) + (a - 1) := by
        rw [pow_succ]
        ring
      rw [hid]
      refine (v.add_le _ _).trans (max_le ?_ le_rfl)
      rw [map_mul]
      calc
        v a * v (a ^ q - 1) ≤ 1 * v (a ^ q - 1) :=
          mul_le_mul_of_nonneg_right hva (apply_nonneg v _)
        _ ≤ v (a - 1) := by simpa only [one_mul] using ih

end Catalan
end

/- Adapted from Catalan.Mihailescu.FiniteLower. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_finite_lower (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (v : FinitePlace K) :
    (v (pPrime p x : K)) ^ (1 / (p - 1 : ℝ)) ≤
      v (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hpn : p - 1 ≠ 0 := by omega
  have hpR : 0 < (p : ℝ) - 1 := by exact_mod_cast (show 0 < (p : ℤ) - 1 by omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  let a : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  change (v (pPrime p x : K)) ^ (1 / (p - 1 : ℝ)) ≤ v (a - 1)
  have hpp : v (pPrime p x : K) ≤ 1 := by
    simpa using finitePlace_integral_le_one K v (pPrime p x : 𝓞 K)
  by_cases ha : v (a - 1) < 1
  · obtain ⟨σ, τ, hστ, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
    have hden0 : (x : K) - τ (ζ p K) ≠ 0 := by
      intro hzero
      have hzero' := congrArg (fun z : K => τ.symm z) hzero
      apply x_sub_ζ_ne_zero p K x hp2
      simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
    have hdpos : 0 < v ((x : K) - τ (ζ p K)) := FinitePlace.pos_iff.mpr hden0
    have hdle : v ((x : K) - τ (ζ p K)) ≤ 1 := by
      have hh := finitePlace_integral_le_one K v ((x : 𝓞 K) - zetaConjInt p K τ)
      change v ((x : K) - τ (ζ p K)) ≤ 1 at hh
      exact hh
    have heq : a ^ q - 1 = (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) :=
      prop42_power_difference p K q x hp2 Θ σ τ hshape
    have hnear := finite_power_near_one K q v a ha
    rw [heq, map_div₀] at hnear
    have hnumle : v (τ (ζ p K) - σ (ζ p K)) ≤ v (a - 1) := by
      apply le_trans _ hnear
      apply (le_div_iff₀ hdpos).mpr
      exact mul_le_of_le_one_right (apply_nonneg v _) hdle
    have hnum : v (τ (ζ p K) - σ (ζ p K)) ^ (p - 1) = v (p : K) :=
      finitePlace_root_difference_pow p K hp2 v σ τ hστ
    by_cases hx1 : x ≡ 1 [ZMOD p]
    · have ht : v (τ (ζ p K) - σ (ζ p K)) = v (1 - τ (ζ p K)) := by
        apply (pow_left_inj₀ (apply_nonneg v _) (apply_nonneg v _) hpn).mp
        rw [hnum, finitePlace_root_distance_pow]
      have ht0 : 0 < v (1 - τ (ζ p K)) := by
        apply FinitePlace.pos_iff.mpr
        exact sub_ne_zero.mpr
          (((ζ_spec p K).map_of_injective τ.injective).ne_one (Fact.out : p.Prime).one_lt).symm
      have ht1 : v (1 - τ (ζ p K)) < 1 := by
        rw [ht] at hnumle
        exact hnumle.trans_lt ha
      have hplt : v (p : K) < v (1 - τ (ζ p K)) := by
        rw [← finitePlace_root_distance_pow p K v τ]
        exact pow_lt_self_of_lt_one₀ ht0 ht1 (by omega)
      have hdiv : (p : 𝓞 K) ∣ (x : 𝓞 K) - 1 := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx1.symm
        refine ⟨(k : 𝓞 K), ?_⟩
        exact_mod_cast hk
      have hxv : v ((x : K) - 1) ≤ v (p : K) := by
        simpa using finitePlace_le_of_dvd K v (p : 𝓞 K) ((x : 𝓞 K) - 1) hdiv
      have hd : v ((x : K) - τ (ζ p K)) = v (1 - τ (ζ p K)) := by
        have hid : (x : K) - τ (ζ p K) = ((x : K) - 1) + (1 - τ (ζ p K)) := by ring
        rw [hid]
        exact IsNonarchimedean.add_eq_right_of_lt (fun y z => v.add_le y z) (hxv.trans_lt hplt)
      rw [ht, hd, div_self ht0.ne'] at hnear
      exact (not_lt_of_ge hnear ha).elim
    · rw [pPrime, if_neg hx1]
      have hroot : (v (p : K)) ^ (1 / (p - 1 : ℝ)) =
          v (τ (ζ p K) - σ (ζ p K)) := by
        rw [← hnum, ← hcast, one_div]
        exact Real.pow_rpow_inv_natCast (apply_nonneg v _) hpn
      rw [hroot]
      exact hnumle
  · apply le_trans _ (le_of_not_gt ha)
    exact Real.rpow_le_one (apply_nonneg v _) hpp (le_of_lt (one_div_pos.mpr hpR))

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.FiniteSum. -/

section
noncomputable section
namespace Catalan
open NumberField

lemma finite_inverse_sum_bound_for_cyclotomic
    (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (hlower : ∀ v : FinitePlace K, (v (m : K)) ^ (1 / (p - 1 : ℝ)) ≤ v a) :
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤ Real.log (m : ℝ) := by
  have hd : (0 : ℝ) < p - 1 := by
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have h := finite_log_inverse_sum_le_of_lower K m hm (1 / (p - 1 : ℝ))
    (by positivity) a ha hlower
  rw [cyclotomic_degree p K, Nat.cast_sub hp.out.one_le, Nat.cast_one] at h
  simpa only [one_div, inv_mul_cancel₀ hd.ne', one_mul] using h

lemma augAlpha_sub_one_ne_zero_of_size_two
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) [Fact q.Prime] (x : ℤ) (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) ≠ 0 := by
  obtain ⟨σ, τ, hst, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
  have hnumI : zetaConjInt p K τ - zetaConjInt p K σ ≠ 0 := by
    apply Ideal.span_singleton_eq_bot.not.mp
    rw [difference_ideal p K hp2 τ σ hst.symm]
    exact (ramifiedPrime_facts p K hp2).2.1
  have hnum : τ (ζ p K) - σ (ζ p K) ≠ 0 := by
    intro h
    apply hnumI
    apply RingOfIntegers.ext
    exact h
  have hden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using
      congrArg τ.symm hzero
  have heq := prop42_power_difference p K q x hp2 Θ σ τ hshape
  intro ha
  rw [sub_eq_zero.mp ha, one_pow, sub_self] at heq
  exact div_ne_zero hnum hden heq.symm

section RadiusTwo
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_nonarch_ge_one (hp2 : p ≠ 2) (hx1 : x ≡ 1 [ZMOD p])
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (v : FinitePlace K) :
    1 ≤ v (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  have h := prop42_finite_lower p K q x hp2 Θ hs hΘ v
  simpa only [pPrime, if_pos hx1, Nat.cast_one, map_one, Real.one_rpow] using h

lemma prop42_finite_inverse_sum (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    (∑ᶠ v : FinitePlace K, Real.log
      (max (v ((((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1)⁻¹)) 1)) ≤
      Real.log (pPrime p x : ℝ) := by
  exact finite_inverse_sum_bound_for_cyclotomic p K (pPrime p x) (pPrime_pos p x) _
    (augAlpha_sub_one_ne_zero_of_size_two p K q x hp2 Θ hs hΘ)
    (fun v => prop42_finite_lower p K q x hp2 Θ hs hΘ v)

end RadiusTwo
end Catalan
end
end

/- Adapted from Catalan.Mihailescu.RootPhase. -/

section
namespace Catalan
variable (q : ℕ) [Fact q.Prime]

private lemma phase_sin_pi_div_lower (q : ℕ) (hq3 : 3 ≤ q) :
    (5 / 2 : ℝ) / q < Real.sin (Real.pi / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have ht0 : 0 < Real.pi / q := div_pos Real.pi_pos hq
  have ht : Real.pi / q ≤ (21 / 20 : ℝ) := by
    have h := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3) hq3R
    have hp := Real.pi_lt_d2
    linarith
  have ht2 := pow_le_pow_left₀ ht0.le ht 2
  have ht3 : (Real.pi / q) ^ 3 ≤ (441 / 400 : ℝ) * (Real.pi / q) := by
    have h := mul_le_mul_of_nonneg_right ht2 ht0.le
    nlinarith only [h]
  have hc : (5 / 2 : ℝ) / q < (1959 / 2400 : ℝ) * (Real.pi / q) := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hq]
    have hp := Real.pi_gt_d2
    nlinarith only [hp]
  have hb : (1959 / 2400 : ℝ) * (Real.pi / q) ≤
      Real.pi / q - (Real.pi / q) ^ 3 / 6 := by
    nlinarith only [ht3]
  exact hc.trans_le (hb.trans (Real.sin_ge_sub_cube ht0.le))

private lemma phase_abs_sin_arg_le (a : ℂ) :
    |Real.sin a.arg| ≤ ‖a - 1‖ := by
  have hd : ‖a - 1‖ ^ 2 = ‖a‖ ^ 2 - 2 * a.re + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hc := Complex.norm_mul_cos_arg a
  have htrig := Real.sin_sq_add_cos_sq a.arg
  have hs : (Real.sin a.arg) ^ 2 ≤ ‖a - 1‖ ^ 2 := by
    nlinarith only [hd, hc, htrig, sq_nonneg (‖a‖ - Real.cos a.arg)]
  simpa only [abs_norm] using (sq_le_sq.mp hs)

lemma root_phase_separation (hq2 : q ≠ 2) (a : ℂ) (ha : a ≠ 0)
    (η : rootsOfUnity q ℂ) (hη : η ≠ 1)
    (hlog : ‖Complex.log (a / ((η : ℂˣ) : ℂ))‖ < Real.pi / q) :
    (5 / 2 : ℝ) / q < ‖a - 1‖ := by
  have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have ht0 : 0 < Real.pi / q := div_pos Real.pi_pos hq
  have ht2 : Real.pi / q ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  by_contra! hclose
  have hdist1 : ‖a - 1‖ < 1 := by
    have hrad : (5 / 2 : ℝ) / q < 1 := (div_lt_one hq).mpr (by linarith)
    exact hclose.trans_lt hrad
  have hre : 0 < a.re := by
    have hh := Complex.abs_re_le_norm (a - 1)
    simp only [Complex.sub_re, Complex.one_re] at hh
    have := (abs_lt.mp (hh.trans_lt hdist1)).1
    linarith
  have harg2 : |a.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hsin : Real.sin |a.arg| < Real.sin (Real.pi / q) := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi a)]
    exact (phase_abs_sin_arg_le a).trans_lt (hclose.trans_lt (phase_sin_pi_div_lower q hq3))
  have harg : |a.arg| < Real.pi / q := by
    by_contra! hge
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / q) harg2.le hge
    exact (not_lt_of_ge hmono) hsin
  have hη0 : ((η : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hηq : (((η : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp η.property
  let u := Complex.log a
  let v := Complex.log (a / ((η : ℂˣ) : ℂ))
  have hu : |((q : ℂ) * u).im| < Real.pi := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, u, Complex.log_im, abs_mul, abs_of_pos hq]
    have hh := (lt_div_iff₀ hq).mp harg
    nlinarith only [hh]
  have hv : |((q : ℂ) * v).im| < Real.pi := by
    apply (Complex.abs_im_le_norm _).trans_lt
    rw [norm_mul, Complex.norm_natCast]
    have hh := (lt_div_iff₀ hq).mp hlog
    dsimp [v]
    nlinarith only [hh]
  have hexp : Complex.exp ((q : ℂ) * u) = Complex.exp ((q : ℂ) * v) := by
    simp only [Complex.exp_nat_mul, u, v, Complex.exp_log ha,
      Complex.exp_log (div_ne_zero ha hη0), div_pow, hηq, div_one]
  have huv : u = v := by
    apply mul_left_cancel₀ hqC
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (abs_lt.mp hu).1 (abs_lt.mp hu).2.le (abs_lt.mp hv).1 (abs_lt.mp hv).2.le hexp
  have hdiv : a = a / ((η : ℂˣ) : ℂ) := by
    simpa only [u, v, Complex.exp_log ha, Complex.exp_log (div_ne_zero ha hη0)]
      using congrArg Complex.exp huv
  apply hη
  apply rootsOfUnity.coe_injective
  have he : a * ((η : ℂˣ) : ℂ) = a := (eq_div_iff hη0).mp hdiv
  apply mul_left_cancel₀ ha
  simpa only [OneMemClass.coe_one, Units.val_one, mul_one] using he

end Catalan
end

/- Adapted from Catalan.Mihailescu.RadiusTwoHeight. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_arch_bound (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (w : InfinitePlace K) :
    (5 / 2 : ℝ) / q < w (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  obtain ⟨hX, hr, _⟩ := h8_consequences p q hp2 x ε hε0 hε1 h8
  have hx : 1 < (|x| : ℝ) := by linarith
  have hr1 := radius_ge_one p q hp2 ε hdim
  have hs' : (size p K Θ.val : ℝ) ≤ 2 * mihRadius p q ε := by
    have hc : (size p K Θ.val : ℝ) ≤ 2 := by exact_mod_cast hs
    linarith
  let φ : K →+* ℂ := w.embedding
  let η := xi p K q x φ hp2 hx Θ
  have hη : η ≠ 1 := by
    intro h
    exact hΘ (phase_kernel p K q x hp2 hpq hq2 φ ε hε0 hε1 h8 hx Θ hs' h)
  have hb := xi_small_log p K q x φ hp2 hx (mihRadius p q ε) hr Θ hs'
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    have h' : ((augAlpha p K q x hp2 Θ : Kˣ) : K) = 0 :=
      φ.injective (by rw [map_zero]; exact h)
    exact (augAlpha p K q x hp2 Θ).ne_zero h'
  have h := root_phase_separation q hq2 (alphaC p K q x φ hp2 Θ) ha η hη
    (hb.1.trans_lt hb.2)
  rw [← InfinitePlace.norm_embedding_eq]
  simpa only [map_sub, map_one, alphaC] using h


lemma prop42_height_lt (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    logHeight ((augAlpha p K q x hp2 Θ : Kˣ) : K) <
      Real.log (0.8 * q) + Real.log (pPrime p x : ℝ) / (p - 1) := by
  let A : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < q := by linarith
  have harch (w : InfinitePlace K) : w ((A - 1)⁻¹) < (0.4 : ℝ) * q := by
    have hw := prop42_arch_bound p K q x hp2 hpq hq2 ε hε0 hε1 hdim h8 Θ hs hΘ w
    change (5 / 2 : ℝ) / q < w (A - 1) at hw
    have hpos : 0 < w (A - 1) := (div_pos (by norm_num) hqpos).trans hw
    rw [map_inv₀]
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hpos).mpr
    have hh := (div_lt_iff₀ hqpos).mp hw
    nlinarith
  have hf := prop42_finite_inverse_sum p K q x hp2 Θ hs hΘ
  have hh := height_lt_of_local_bounds ((A - 1)⁻¹) ((0.4 : ℝ) * q)
    (Real.log (pPrime p x : ℝ)) (by linarith) harch hf
  rw [height_inv, cyclotomic_degree p K] at hh
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one] at hh
  have hmone : logHeight (-1 : K) = 0 := by
    exact height_root_unity (-1 : K) 2 (by norm_num) (by norm_num)
  have hsub := height_sub_le (A - 1) (-1)
  rw [hmone] at hsub
  have hrecover : A - 1 - (-1) = A := by ring
  rw [hrecover] at hsub
  have hlog : Real.log ((0.4 : ℝ) * q) + Real.log 2 = Real.log ((0.8 : ℝ) * q) := by
    rw [← Real.log_mul (by positivity : (0.4 : ℝ) * q ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  change logHeight A < _
  linarith

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.ReconstructHeight. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_reconstruct_height (hp2 : p ≠ 2) (hx : x ≠ 0)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    Real.log (|x| : ℝ) ≤
      (q : ℝ) * logHeight ((augAlpha p K q x hp2 Θ : Kˣ) : K) + 3 * Real.log 2 := by
  obtain ⟨σ, τ, hστ, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
  let a : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  have heq : a ^ q - 1 =
      (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
    simpa only [a] using prop42_power_difference p K q x hp2 Θ σ τ hshape
  have hden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun z : K => τ.symm z) hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
  have hnum : τ (ζ p K) - σ (ζ p K) ≠ 0 := by
    intro hzero
    have hz : τ (ζ p K) = σ (ζ p K) := sub_eq_zero.mp hzero
    apply hστ
    apply AlgEquiv.ext
    intro z
    have hpb : σ.toAlgHom = τ.toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simpa only [IsPrimitiveRoot.powerBasis_gen, AlgEquiv.coe_toAlgHom] using hz.symm
    have hz' := congrArg (fun f : K →ₐ[ℚ] K => f z) hpb
    simpa only [AlgEquiv.coe_toAlgHom] using hz'
  have hpow_sub : a ^ q - 1 ≠ 0 := by
    rw [heq]
    exact div_ne_zero hnum hden
  have hfrac :
      (τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) =
        (x : K) - τ (ζ p K) := by
    rw [heq]
    field_simp [hnum, hden]
  have hxrecon : (x : K) =
      (τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K) := by
    rw [hfrac]
    ring
  have hτpow : (τ (ζ p K)) ^ p = 1 := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  have hσpow : (σ (ζ p K)) ^ p = 1 := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  have hτheight : logHeight (τ (ζ p K)) = 0 :=
    height_root_unity (τ (ζ p K)) p (Fact.out : p.Prime).pos hτpow
  have hσheight : logHeight (σ (ζ p K)) = 0 :=
    height_root_unity (σ (ζ p K)) p (Fact.out : p.Prime).pos hσpow
  have hnegpow : (-τ (ζ p K)) ^ (2 * p) = 1 := by
    rw [neg_pow, Even.neg_one_pow ⟨p, by omega⟩, one_mul]
    rw [show 2 * p = p * 2 by omega, pow_mul, hτpow, one_pow]
  have hnegheight : logHeight (-τ (ζ p K)) = 0 :=
    height_root_unity (-τ (ζ p K)) (2 * p)
      (Nat.mul_pos (by norm_num) (Fact.out : p.Prime).pos) hnegpow
  have hnum_height : logHeight (τ (ζ p K) - σ (ζ p K)) ≤ Real.log 2 := by
    simpa [hτheight, hσheight] using height_sub_le (τ (ζ p K)) (σ (ζ p K))
  have hpow_height : logHeight (a ^ q - 1) ≤
      (q : ℝ) * logHeight a + Real.log 2 := by
    calc
      logHeight (a ^ q - 1) ≤ logHeight (a ^ q) + logHeight (1 : K) + Real.log 2 :=
        height_sub_le (a ^ q) 1
      _ = (q : ℝ) * logHeight a + Real.log 2 := by
        rw [height_pow, height_one]
        ring
  have hquot_height :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
        logHeight (τ (ζ p K) - σ (ζ p K)) + logHeight (a ^ q - 1) :=
    height_div_le _ _
  have hquot_bound :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
        (q : ℝ) * logHeight a + 2 * Real.log 2 := by
    calc
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
          logHeight (τ (ζ p K) - σ (ζ p K)) + logHeight (a ^ q - 1) := hquot_height
      _ ≤ Real.log 2 + ((q : ℝ) * logHeight a + Real.log 2) :=
        add_le_add hnum_height hpow_height
      _ = (q : ℝ) * logHeight a + 2 * Real.log 2 := by ring
  have hadd_bound :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K)) ≤
        logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) + Real.log 2 := by
    simpa [sub_neg_eq_add, hnegheight] using
      height_sub_le ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) (-τ (ζ p K))
  have hbound : logHeight (x : K) ≤
      (q : ℝ) * logHeight a + 3 * Real.log 2 := by
    rw [hxrecon]
    calc
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K)) ≤
          logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) + Real.log 2 := hadd_bound
      _ ≤ ((q : ℝ) * logHeight a + 2 * Real.log 2) + Real.log 2 :=
        by linarith [hquot_bound]
      _ = (q : ℝ) * logHeight a + 3 * Real.log 2 := by ring
  rw [height_intCast x hx] at hbound
  simpa only [a] using hbound

end Catalan
end
end

/- Adapted from Catalan.Mihailescu.RadiusTwoExclusion. -/

section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma aug_two_eq_zero_of_h9 (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h9 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q))
    (Θ : R p K) (hΘ : Θ ∈ mihIdeal p K q x hp2)
    (hw : weight p K Θ = 0) (hs : size p K Θ ≤ 2) : Θ = 0 := by
  by_contra hne
  have h8 := h9_implies_h8 p q x hp2 hq2 ε hε0 hε1 h9
  have hX := (h8_consequences p q hp2 x ε hε0 hε1 h8).1
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at hX
    norm_num at hX
  let A : mihAug p K q x hp2 := ⟨Θ, hΘ, hw⟩
  have hH := prop42_height_lt p K q x hp2 hpq hq2 ε hε0 hε1 hdim h8 A hs hne
  have hr := prop42_reconstruct_height p K q x hp2 hx A hs hne
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hn : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hP : (0 : ℝ) < pPrime p x := by exact_mod_cast pPrime_pos p x
  apply prop42_real_contradiction ((p : ℝ) - 1) (q : ℝ) (pPrime p x : ℝ)
    (|x| : ℝ) (logHeight ((augAlpha p K q x hp2 A : Kˣ) : K))
    (by linarith) hn hP (by linarith) hH hr
  have hb := (max_le_iff.mp h9).2
  simpa only [Real.rpow_natCast] using hb


lemma aug_two_eq_zero (hp2 : p ≠ 2) (hpq : p < q) (hx1 : x ≡ 1 [ZMOD p])
    (hx : (|x| : ℝ) ≥ 8 * (0.8 * q) ^ q) (Θ : R p K)
    (hΘ : Θ ∈ mihIdeal p K q x hp2)
    (hw : weight p K Θ = 0) (hs : size p K Θ ≤ 2) : Θ = 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq2 : q ≠ 2 := by omega
  have hdim : (p : ℝ) ≤ (2 - (1 : ℝ)) * q + 1 := by
    have hpqr : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have ht : mihThreshold p 1 ≤ (|x| : ℝ) := by
    simp only [mihThreshold, div_one, Real.rpow_one]
    exact (cor43_power_domination p q hp2 hpq).trans hx
  have hb : 8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q ≤
      (|x| : ℝ) := by
    simpa only [pPrime, if_pos hx1, Nat.cast_one, Real.one_rpow, mul_one] using hx
  exact aug_two_eq_zero_of_h9 p K q x hp2 (ne_of_lt hpq) hq2 1
    (by norm_num) (by norm_num) hdim (max_le_iff.mpr ⟨ht, hb⟩) Θ hΘ hw hs


end Catalan
end
end

/- Adapted from Catalan.Cassels.Defs. -/

section
open scoped BigOperators

namespace Catalan

/-- The geometric-sum factor in `x ^ n - 1`, used in Cassels' divisibility
argument. -/
def casselsCyclo (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i

/-- The rational coefficient `binom(p/q, k)` in Cassels' expansion. -/
def casselsCoeff (p q k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) /
    ((q : ℚ) ^ k * (k.factorial : ℚ))

/-- The truncation index `floor(p/q) + 1`. -/
def casselsIndex (p q : ℕ) : ℕ := p / q + 1

/-- The denominator exponent `k + v_q(k!)` used in the identity proved
in `Catalan.Cassels.Denominator`. -/
def casselsDenExp (q k : ℕ) : ℕ := k + padicValNat q k.factorial

/-- The integer denominator-clearing scale used by the Cassels error term. -/
def casselsScale (p q : ℕ) : ℤ :=
  (q : ℤ) ^ casselsDenExp q (casselsIndex p q)

/-- Cassels' real function `((1+t)^p - t^p)^(1/q)`, with Real.rpow. -/
noncomputable def casselsF (p q : ℕ) (t : ℝ) : ℝ :=
  Real.rpow ((1 + t) ^ p - t ^ p) (1 / (q : ℝ))

/-- The finite Taylor polynomial in Cassels' expansion. -/
noncomputable def casselsTaylor (p q m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (casselsCoeff p q k : ℝ) * t ^ k

/-- The rational error used in the final Cassels contradiction. -/
def casselsError (p q : ℕ) (a y : ℤ) : ℚ :=
  (a : ℚ) ^ (casselsIndex p q * q - p) * (y : ℚ) -
    ∑ k ∈ Finset.range (casselsIndex p q + 1),
      casselsCoeff p q k * (a : ℚ) ^ (q * (casselsIndex p q - k))

end Catalan
end

/- Adapted from Catalan.Cassels.Valuation. -/

section
namespace Catalan

/-- If the odd prime `p` divides `x - 1`, the geometric-sum factor has
exactly one factor of `p`. This includes `x = 1` and negative integers. -/
lemma cassels_cyclo_exact_valuation (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x : ℤ) (hx : (p : ℤ) ∣ x - 1) :
    padicValInt p (casselsCyclo p x) = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro hpx
    apply hpZ.not_dvd_one
    simpa only [sub_sub_cancel] using dvd_sub hpx hx
  have hm : emultiplicity (p : ℤ) (casselsCyclo p x) = 1 := by
    simpa [casselsCyclo] using
      (emultiplicity_geom_sum₂_eq_one hpZ (hp.odd_of_ne_two hp2) hx hpx)
  have hs : casselsCyclo p x ≠ 0 := by
    intro hzero
    simp [hzero] at hm
  rw [padicValInt.of_ne_one_ne_zero hp.ne_one hs]
  exact multiplicity_eq_of_emultiplicity_eq_some hm


end Catalan
end

/- Adapted from Catalan.Cassels.PowerFactors. -/

section
namespace Catalan

/-- An integer whose absolute value is an odd power is itself that power,
after choosing the sign of the root. -/
lemma int_eq_odd_pow_of_natAbs_eq_pow (n : ℕ) (hn : Odd n)
    (z : ℤ) (r : ℕ) (h : z.natAbs = r ^ n) :
    ∃ a : ℤ, z = a ^ n := by
  have habs : |z| = (r : ℤ) ^ n := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℤ)) h
  by_cases hz : 0 ≤ z
  · exact ⟨r, by simpa only [abs_of_nonneg hz] using habs⟩
  · refine ⟨-(r : ℤ), ?_⟩
    rw [hn.neg_pow]
    rw [abs_of_neg (lt_of_not_ge hz)] at habs
    omega

/-- Cassels' coprime-factor step: both coprime integer factors of an odd
perfect power are perfect powers. -/
lemma cassels_coprime_power_factors (n : ℕ) (hn : Odd n)
    (A B C : ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hg : Int.gcd A B = 1) (h : A * B = C ^ n) :
    ∃ a b : ℤ, A = a ^ n ∧ B = b ^ n := by
  have hnat : A.natAbs * B.natAbs = C.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hgNat : IsUnit (GCDMonoid.gcd A.natAbs B.natAbs) := by
    change IsUnit (Nat.gcd A.natAbs B.natAbs)
    change Int.gcd A B = 1 at hg
    rw [show Nat.gcd A.natAbs B.natAbs = 1 from hg]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgNat hnat
  have hgNat' : IsUnit (GCDMonoid.gcd B.natAbs A.natAbs) := by
    simpa only [gcd_comm] using hgNat
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgNat' (by
    simpa only [Nat.mul_comm] using hnat)
  obtain ⟨a', ha'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn A a ha
  obtain ⟨b', hb'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn B b hb
  exact ⟨a', b', ha', hb'⟩


end Catalan
end

/- Adapted from Catalan.Cassels.Elementary. -/

section
open scoped BigOperators

namespace Catalan

lemma int_pow_sub_one_factor (n : ℕ) (x : ℤ) :
    x ^ n - 1 = (x - 1) * casselsCyclo n x := by
  exact (mul_geom_sum x n).symm

lemma cassels_cyclo_sub_dvd (n : ℕ) (x : ℤ) :
    x - 1 ∣ casselsCyclo n x - (n : ℤ) := by
  induction n with
  | zero =>
      simp only [casselsCyclo, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ n ih =>
      have he : casselsCyclo (n + 1) x - ((n + 1 : ℕ) : ℤ) =
          (casselsCyclo n x - (n : ℤ)) + (x ^ n - 1) := by
        simp only [casselsCyclo, Finset.sum_range_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [he]
      exact dvd_add ih (sub_one_dvd_pow_sub_one x n)

lemma gcd_x_sub_one_cyclotomic (p : ℕ) (hp : p.Prime) (x : ℤ) :
    Int.gcd (x - 1) (casselsCyclo p x) = 1 ∨
      Int.gcd (x - 1) (casselsCyclo p x) = p := by
  let g : ℕ := Int.gcd (x - 1) (casselsCyclo p x)
  have hgx : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left _ _
  have hgs : (g : ℤ) ∣ casselsCyclo p x := Int.gcd_dvd_right _ _
  have hgd : (g : ℤ) ∣ casselsCyclo p x - (p : ℤ) :=
    dvd_trans hgx (cassels_cyclo_sub_dvd p x)
  have hgp : (g : ℤ) ∣ (p : ℤ) := by
    have ht := dvd_sub hgs hgd
    have he : casselsCyclo p x - (casselsCyclo p x - (p : ℤ)) = p := by ring
    rwa [he] at ht
  have hgpN : g ∣ p := by exact_mod_cast hgp
  exact (Nat.dvd_prime hp).mp hgpN

lemma cassels_emultiplicity_eq (p : ℕ) (hp : p.Prime)
    (a : ℤ) (ha : a ≠ 0) :
    emultiplicity (p : ℤ) a = (padicValInt p a : ℕ∞) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Int.emultiplicity_natAbs p a]
  exact (padicValNat_eq_emultiplicity (p := p)
    (Int.natAbs_ne_zero.mpr ha)).symm

lemma cassels_padicValInt_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) :
    padicValInt p (a ^ n) = n * padicValInt p a := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [padicValInt, Int.natAbs_pow] using
    (padicValNat.pow (p := p) a.natAbs n)

lemma cassels_padicValInt_mul (p : ℕ) (hp : p.Prime)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b := by
  letI : Fact p.Prime := ⟨hp⟩
  exact padicValInt.mul ha hb

lemma cassels_prime_dvd_of_dvd_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

lemma cassels_bad_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (x y : ℤ) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hpy : ¬ (p : ℤ) ∣ y) :
    ∃ a : ℤ, a ≠ 0 ∧ x - 1 = a ^ q := by
  have hprod : (x - 1) * casselsCyclo p x = y ^ q := by
    rw [← int_pow_sub_one_factor p x]
    linarith
  have hA : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hB : casselsCyclo p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hg : Int.gcd (x - 1) (casselsCyclo p x) = 1 := by
    rcases gcd_x_sub_one_cyclotomic p hp x with hg | hg
    · exact hg
    · exfalso
      have hpA : (p : ℤ) ∣ x - 1 := by
        have ht := Int.gcd_dvd_left (x - 1) (casselsCyclo p x)
        rwa [hg] at ht
      have hpPow : (p : ℤ) ∣ y ^ q := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hpA _
      exact hpy (cassels_prime_dvd_of_dvd_pow p hp y q hpPow)
  obtain ⟨a, b, ha, hb⟩ := cassels_coprime_power_factors q
    (hq.odd_of_ne_two hq2) (x - 1) (casselsCyclo p x) y hA hB hg hprod
  refine ⟨a, ?_, ha⟩
  intro ha0
  rw [ha0, zero_pow hq.ne_zero] at ha
  exact hA ha

lemma cassels_solution_symm (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  rw [hq.neg_pow, hp.neg_pow]
  linarith

lemma cassels_consecutive_gap (n : ℕ) (z : ℤ) (hz : 1 ≤ z) :
    (n : ℤ) ≤ (z + 1) ^ n - z ^ n := by
  have hpow : ∀ k : ℕ, (1 : ℤ) ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ k ih =>
        rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by omega)
        nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ z + 1 by omega)
      have hnz : 0 ≤ (n : ℤ) * z :=
        mul_nonneg (Nat.cast_nonneg n) (by omega)
      have hzpow := hpow n
      rw [pow_succ, pow_succ, Nat.cast_succ]
      nlinarith

lemma cassels_equal_exponents_false (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ p + 1) : False := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpos : ∀ X Y : ℤ, 1 ≤ Y → X ^ p = Y ^ p + 1 → False := by
    intro X Y hY H
    have hYX : Y < X := ho.pow_lt_pow.mp (by omega)
    have hmon : (Y + 1) ^ p ≤ X ^ p := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap p Y hY
    omega
  by_cases hypos : 0 < y
  · exact hpos x y (by omega) h
  · have hyn : y < 0 := by omega
    have hyp : y ^ p < 0 := ho.pow_neg hyn
    have hxp : x ^ p ≤ 0 := by omega
    have hxn : x < 0 := by
      have ht : x ≤ 0 := ho.pow_nonpos_iff.mp hxp
      omega
    exact hpos (-y) (-x) (by omega)
      (cassels_solution_symm p p ho ho x y h)



end Catalan
end

/- Adapted from Catalan.Cassels.BetweenPowers. -/

section
namespace Catalan

private lemma pow_lt_pow_rev {p q : ℕ} (hqp : q < p) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) : a ^ p < a ^ q := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hqp)
  have hr0 : r ≠ 0 := by omega
  have hrr : a ^ r < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 hr0
  have hmul := mul_lt_mul_of_pos_left hrr (pow_pos ha0 q)
  rw [hr, pow_add]
  simpa only [mul_one] using hmul

private lemma real_pos_between {p q : ℕ} (hqp : q < p) (hq0 : 0 < q)
    {B : ℝ} (hB : 1 < B) :
    (B ^ q - 1) ^ p < (B ^ p - 1) ^ q := by
  let t : ℝ := B⁻¹
  have hB0 : 0 < B := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hB0
  have ht1 : t < 1 := by
    dsimp [t]
    exact inv_lt_one_of_one_lt₀ hB
  have htp : t ^ p < t ^ q := pow_lt_pow_rev hqp ht0 ht1
  have h1q : 0 < 1 - t ^ q := by
    have hq1 : t ^ q < 1 :=
      pow_lt_one₀ (le_of_lt ht0) ht1 (Nat.ne_of_gt hq0)
    linarith
  have hbase : 1 - t ^ q < 1 - t ^ p := by linarith [htp]
  have hpow1 : (1 - t ^ q) ^ p < (1 - t ^ q) ^ q := by
    have hbase1 : 1 - t ^ q < 1 := sub_lt_self 1 (pow_pos ht0 q)
    exact pow_lt_pow_rev hqp h1q hbase1
  have hpow2 : (1 - t ^ q) ^ q < (1 - t ^ p) ^ q := by
    exact pow_lt_pow_left₀ hbase (le_of_lt h1q) (Nat.ne_of_gt hq0)
  have hnorm : (1 - t ^ q) ^ p < (1 - t ^ p) ^ q := lt_trans hpow1 hpow2
  have hscale : 0 < B ^ (p * q) := pow_pos hB0 _
  have hleft : (B ^ q - 1) ^ p / B ^ (p * q) = (1 - t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hright : (B ^ p - 1) ^ q / B ^ (p * q) = (1 - t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hnorm' : (B ^ q - 1) ^ p / B ^ (p * q) <
      (B ^ p - 1) ^ q / B ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

private lemma real_neg_between {p q : ℕ} (hqp : q < p)
    {C : ℝ} (hC : 1 ≤ C) :
    (C ^ p + 1) ^ q < (C ^ q + 1) ^ p := by
  let t : ℝ := C⁻¹
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hC0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (inv_le_one₀ hC0).mpr hC
  have htp : t ^ p ≤ t ^ q :=
    pow_le_pow_of_le_one (le_of_lt ht0) ht1 (Nat.le_of_lt hqp)
  have hbase : 1 + t ^ p ≤ 1 + t ^ q := by linarith
  have hpowle : (1 + t ^ p) ^ q ≤ (1 + t ^ q) ^ q :=
    pow_le_pow_left₀ (by positivity) hbase q
  have hbasepos : 1 < 1 + t ^ q := by
    have : 0 < t ^ q := pow_pos ht0 q
    linarith
  have hpowlt : (1 + t ^ q) ^ q < (1 + t ^ q) ^ p :=
    pow_lt_pow_right₀ hbasepos hqp
  have hnorm : (1 + t ^ p) ^ q < (1 + t ^ q) ^ p :=
    lt_of_le_of_lt hpowle hpowlt
  have hscale : 0 < C ^ (p * q) := pow_pos hC0 _
  have hleft : (C ^ p + 1) ^ q / C ^ (p * q) = (1 + t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hright : (C ^ q + 1) ^ p / C ^ (p * q) = (1 + t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hnorm' : (C ^ p + 1) ^ q / C ^ (p * q) <
      (C ^ q + 1) ^ p / C ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

lemma cassels_between_powers (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (hq3 : 3 ≤ q) (hqp : q < p) (b : ℤ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (b ^ q - 1) ^ p < (b ^ p - 1) ^ q + 1 ∧
      (b ^ p - 1) ^ q + 1 < (b ^ q) ^ p := by
  have hq0 : 0 < q := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  by_cases hbpos : 2 ≤ b
  · have hB : (1 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show (1 : ℤ) < b by omega)
    have hreal := real_pos_between hqp hq0 hB
    have hmid : (b ^ q - 1) ^ p < (b ^ p - 1) ^ q := by
      exact_mod_cast hreal
    have hp0 : 0 < p := by omega
    have hpow : (2 : ℤ) ≤ b ^ p := by
      calc
        (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ b ^ p := pow_le_pow_left₀ (by norm_num) hbpos p
    have hz : 1 ≤ b ^ p - 1 := by omega
    have hgap := cassels_consecutive_gap q (b ^ p - 1) hz
    have hgap' : (q : ℤ) ≤ (b ^ p) ^ q - (b ^ p - 1) ^ q := by
      simpa only [sub_add_cancel] using hgap
    have hupper : (b ^ p - 1) ^ q + 1 < (b ^ p) ^ q := by
      linarith
    constructor
    · linarith
    · have heq : (b ^ p) ^ q = (b ^ q) ^ p := by
        calc
          (b ^ p) ^ q = b ^ (p * q) := (pow_mul b p q).symm
          _ = b ^ (q * p) := by rw [Nat.mul_comm]
          _ = (b ^ q) ^ p := pow_mul b q p
      rw [heq] at hupper
      exact hupper
  · have hbneg : b ≤ -1 := by omega
    let c : ℤ := -b
    have hc : 1 ≤ c := by
      dsimp [c]
      omega
    have hC : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hreal := real_neg_between hqp hC
    have hmid : (c ^ p + 1) ^ q < (c ^ q + 1) ^ p := by
      exact_mod_cast hreal
    have hcp : 1 ≤ c ^ p := one_le_pow₀ hc
    have hgap := cassels_consecutive_gap q (c ^ p) hcp
    have hgap' : (q : ℤ) ≤ (c ^ p + 1) ^ q - (c ^ p) ^ q := by
      simpa only [add_comm] using hgap
    have hupperc : (c ^ p) ^ q + 1 < (c ^ p + 1) ^ q := by
      linarith
    have hbq : b ^ q = - c ^ q := by
      dsimp [c]
      rw [hq.neg_pow]
      simp
    have hbp : b ^ p = - c ^ p := by
      dsimp [c]
      rw [hp.neg_pow]
      simp
    have hleft : (b ^ q - 1) ^ p = - (c ^ q + 1) ^ p := by
      rw [hbq]
      have he : -c ^ q - 1 = -(c ^ q + 1) := by ring
      rw [he, hp.neg_pow]
    have hmiddle : (b ^ p - 1) ^ q + 1 = -(c ^ p + 1) ^ q + 1 := by
      rw [hbp]
      have he : -c ^ p - 1 = -(c ^ p + 1) := by ring
      rw [he, hq.neg_pow]
    have hright : (b ^ q) ^ p = -(c ^ q) ^ p := by
      rw [hbq, hp.neg_pow]
    constructor
    · rw [hleft, hmiddle]
      linarith
    · rw [hmiddle, hright]
      have hpoweq : (c ^ q) ^ p = (c ^ p) ^ q := by
        calc
          (c ^ q) ^ p = c ^ (q * p) := (pow_mul c q p).symm
          _ = c ^ (p * q) := by rw [Nat.mul_comm]
          _ = (c ^ p) ^ q := pow_mul c p q
      rw [hpoweq]
      linarith


end Catalan
end

/- Adapted from Catalan.Cassels.EasyDivisibility. -/

section
namespace Catalan

lemma cassels_easy_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  by_contra hqx
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hs := cassels_solution_symm p q hop hoq x y h
  have hn : ¬ (q : ℤ) ∣ -x := by simpa only [dvd_neg] using hqx
  obtain ⟨a, ha0, ha⟩ := cassels_bad_factor q p hq hp hp2
    (-y) (-x) (neg_ne_zero.mpr hx) hs hn
  let b : ℤ := -a
  have hb0 : b ≠ 0 := neg_ne_zero.mpr ha0
  have hbpow : y + 1 = b ^ p := by
    dsimp [b]
    rw [hop.neg_pow]
    linarith
  have hb1 : b ≠ 1 := by
    intro hb
    rw [hb, one_pow] at hbpow
    exact hy (by linarith)
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hbnd := cassels_between_powers p q hop hoq hq3 hqp b hb0 hb1
  have hyb : y = b ^ p - 1 := by linarith
  have hlo : (b ^ q - 1) ^ p < x ^ p := by
    rw [h, hyb]
    exact hbnd.1
  have hhi : x ^ p < (b ^ q) ^ p := by
    rw [h, hyb]
    exact hbnd.2
  have hlo' := hop.pow_lt_pow.mp hlo
  have hhi' := hop.pow_lt_pow.mp hhi
  omega



end Catalan
end

/- Adapted from Catalan.Cassels.Relations. -/

section
namespace Catalan

lemma cassels_partial_q_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    ∃ b u : ℤ, b ≠ 0 ∧ 0 < u ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧
      casselsCyclo q (-y) = (q : ℤ) * u ^ p ∧
      x = (q : ℤ) * b * u := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqA : (q : ℤ) ∣ y + 1 := by
    have hqpow : (q : ℤ) ∣ x ^ p := dvd_pow hqx hp.ne_zero
    have hF := Int.prime_dvd_pow_self_sub hq y
    have he : x ^ p - (y ^ q - y) = y + 1 := by rw [h]; ring
    simpa only [he] using dvd_sub hqpow hF
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hqnegA : (q : ℤ) ∣ -y - 1 := by
    rw [hnegA]
    exact dvd_neg.mpr hqA
  have hprod : (y + 1) * casselsCyclo q (-y) = x ^ p := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hqo.neg_pow, hnegA] at hf
    rw [h]
    linear_combination hf
  have hA : y + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero p hx) hprod.symm
  have hSpos : 0 < casselsCyclo q (-y) := by
    exact hqo.geom_sum_pos
  have hS : casselsCyclo q (-y) ≠ 0 := ne_of_gt hSpos
  have hv := cassels_cyclo_exact_valuation q hq hq2 (-y) hqnegA
  have hqS : (q : ℤ) ∣ casselsCyclo q (-y) := by
    simpa only [hv, pow_one] using (padicValInt_dvd (p := q) (casselsCyclo q (-y)))
  obtain ⟨D, hD⟩ := hqS
  have hnqD : ¬ (q : ℤ) ∣ D := by
    intro hdiv
    have hsq : (q : ℤ) ^ 2 ∣ casselsCyclo q (-y) := by
      rw [hD, pow_two]
      exact mul_dvd_mul_left (q : ℤ) hdiv
    have hval := (padicValInt_dvd_iff_of_ne_one hq.ne_one 2
      (casselsCyclo q (-y))).mp hsq
    simp only [hS, hv, false_or] at hval
    omega
  have hD0 : D ≠ 0 := by
    intro h0
    apply hS
    simp only [hD, h0, mul_zero]
  obtain ⟨c, hc⟩ := hqx
  have hpstep : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  have hqpowstep : (q : ℤ) ^ p = (q : ℤ) * (q : ℤ) ^ (p - 1) := by
    nth_rw 1 [hpstep]
    rw [pow_succ']
  have hprod' : (y + 1) * D = (q : ℤ) ^ (p - 1) * c ^ p := by
    apply mul_left_cancel₀ hqZ.ne_zero
    calc
      (q : ℤ) * ((y + 1) * D) = (y + 1) * casselsCyclo q (-y) := by rw [hD]; ring
      _ = x ^ p := hprod
      _ = (q : ℤ) ^ p * c ^ p := by rw [hc, mul_pow]
      _ = (q : ℤ) * ((q : ℤ) ^ (p - 1) * c ^ p) := by
        rw [hqpowstep]
        ring
  have hqpA : (q : ℤ) ^ (p - 1) ∣ y + 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 1) hnqD
    rw [hprod']
    exact dvd_mul_right _ _
  obtain ⟨E, hE⟩ := hqpA
  have hE0 : E ≠ 0 := by
    intro h0
    apply hA
    simp only [hE, h0, mul_zero]
  have hED : E * D = c ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero (p - 1) hqZ.ne_zero)
    calc
      (q : ℤ) ^ (p - 1) * (E * D) = (y + 1) * D := by rw [hE]; ring
      _ = (q : ℤ) ^ (p - 1) * c ^ p := hprod'
  have hAS : y + 1 ∣ casselsCyclo q (-y) - (q : ℤ) := by
    simpa only [hnegA, neg_dvd] using cassels_cyclo_sub_dvd q (-y)
  have hg : Int.gcd E D = 1 := by
    let g : ℕ := Int.gcd E D
    have hgE : (g : ℤ) ∣ E := Int.gcd_dvd_left E D
    have hgD : (g : ℤ) ∣ D := Int.gcd_dvd_right E D
    have hgA : (g : ℤ) ∣ y + 1 := by
      rw [hE]
      exact dvd_mul_of_dvd_right hgE _
    have hgS : (g : ℤ) ∣ casselsCyclo q (-y) := by
      rw [hD]
      exact dvd_mul_of_dvd_right hgD _
    have hgd : (g : ℤ) ∣ casselsCyclo q (-y) - (q : ℤ) := dvd_trans hgA hAS
    have hgq : (g : ℤ) ∣ (q : ℤ) := by
      have he : casselsCyclo q (-y) - (casselsCyclo q (-y) - (q : ℤ)) = q := by ring
      simpa only [he] using dvd_sub hgS hgd
    have hgqN : g ∣ q := by exact_mod_cast hgq
    rcases (Nat.dvd_prime hq).mp hgqN with hg1 | hgq
    · exact hg1
    · exfalso
      apply hnqD
      simpa only [hgq] using hgD
  obtain ⟨b, u, hb, hu⟩ := cassels_coprime_power_factors p hpo E D c hE0 hD0 hg hED
  have hb0 : b ≠ 0 := by
    intro h0
    apply hE0
    simp only [hb, h0, zero_pow hp.ne_zero]
  have hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p := by rw [hE, hb]
  have hSu : casselsCyclo q (-y) = (q : ℤ) * u ^ p := by rw [hD, hu]
  have hu0 : 0 < u := by
    apply hpo.pow_pos_iff.mp
    have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    rw [hSu] at hSpos
    exact (mul_pos_iff_of_pos_left hqpos).mp hSpos
  have hxu : x = (q : ℤ) * b * u := by
    apply hpo.pow_injective
    calc
      x ^ p = (y + 1) * casselsCyclo q (-y) := hprod.symm
      _ = ((q : ℤ) ^ (p - 1) * b ^ p) * ((q : ℤ) * u ^ p) := by rw [hyb, hSu]
      _ = ((q : ℤ) * b * u) ^ p := by
        rw [mul_pow, mul_pow, hqpowstep]
        ring
  exact ⟨b, u, hb0, hu0, hyb, hSu, hxu⟩


end Catalan
end

/- Adapted from Catalan.Cassels.Modular. -/

section
namespace Catalan

/-- In the field with q elements, a p-th root of unity is trivial when
p is prime and larger than q. -/
lemma cassels_prime_root_mod (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (u : ℤ) (hup : (q : ℤ) ∣ u ^ p - 1) :
    (q : ℤ) ∣ u - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (u : ZMod q) ^ p = 1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ p - 1) q).mpr hup
  have hu0 : (u : ZMod q) ≠ 0 := by
    intro h0
    simp [h0, hp.ne_zero] at hz
  have hordp : orderOf (u : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hz
  have hordq : orderOf (u : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hu0
  have hord1 : orderOf (u : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hp).mp hordp with h1 | heq
    · exact h1
    · rw [heq] at hordq
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hordq
      omega
  have hu1 : (u : ZMod q) = 1 := orderOf_eq_one_iff.mp hord1
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) q).mp
  simp only [Int.cast_sub, Int.cast_one, hu1, sub_self]


end Catalan
end

/- Adapted from Catalan.Cassels.LowerBound. -/

section
namespace Catalan

lemma cassels_lower_bound_from_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) (x y b u : ℤ)
    (hb : b ≠ 0) (hu : 0 < u)
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hsu : casselsCyclo q (-y) = (q : ℤ) * u ^ p)
    (hxu : x = (q : ℤ) * b * u) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp4 : 4 ≤ p := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hbabs : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have hbpow : (1 : ℤ) ≤ |b| ^ p := one_le_pow₀ hbabs
  have hyabs : |y + 1| = (q : ℤ) ^ (p - 1) * |b| ^ p := by
    rw [hyb, abs_mul, abs_pow, abs_pow, abs_of_pos hqpos]
  have hqpow : (q : ℤ) ^ (p - 1) ≤ |y + 1| := by
    rw [hyabs]
    nlinarith [pow_pos hqpos (p - 1)]
  have hqsq : (q : ℤ) ^ 2 ≤ |y + 1| :=
    (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by omega : 2 ≤ p - 1)).trans hqpow
  have hyadd : |y + 1| ≤ |y| + 1 := by simpa only [abs_one] using abs_add_le y 1
  have hY : (q : ℤ) + 2 ≤ |y| := by
    nlinarith [sq_nonneg ((q : ℤ) - 2)]
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hu1 : 1 < u := by
    by_contra hle
    have hueq : u = 1 := by omega
    have hf := int_pow_sub_one_factor q (-y)
    rw [hsu, hueq, one_pow, mul_one] at hf
    have heq : (-y) ^ q = (-y - 1) * (q : ℤ) + 1 := by linarith
    have hupper : |y| ^ q ≤ (q : ℤ) * (|y| + 1) + 1 := by
      calc
        |y| ^ q = |(-y) ^ q| := by rw [abs_pow, abs_neg]
        _ = |(-y - 1) * (q : ℤ) + 1| := congrArg abs heq
        _ ≤ |(-y - 1) * (q : ℤ)| + |1| := abs_add_le _ _
        _ = (q : ℤ) * |y + 1| + 1 := by
          rw [abs_mul, hnegA, abs_neg, abs_of_pos hqpos, abs_one]
          ring
        _ ≤ (q : ℤ) * (|y| + 1) + 1 := by gcongr
    have hlower : |y| ^ 2 ≤ |y| ^ q :=
      pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ |y|) hq.two_le
    nlinarith [mul_nonneg (abs_nonneg y) (show 0 ≤ |y| - (q : ℤ) - 2 by omega)]
  have hqpowA : (q : ℤ) ^ (p - 1) ∣ -y - 1 := by
    rw [hnegA, dvd_neg, hyb]
    exact dvd_mul_right _ _
  have hd : (q : ℤ) ^ (p - 1) ∣ (q : ℤ) * (u ^ p - 1) := by
    have he : casselsCyclo q (-y) - (q : ℤ) = (q : ℤ) * (u ^ p - 1) := by
      rw [hsu]
      ring
    simpa only [he] using dvd_trans hqpowA (cassels_cyclo_sub_dvd q (-y))
  have hpstep : p - 1 = (p - 2) + 1 := by omega
  have hqpowstep : (q : ℤ) ^ (p - 1) = (q : ℤ) * (q : ℤ) ^ (p - 2) := by
    rw [hpstep, pow_succ']
  have hd' : (q : ℤ) ^ (p - 2) ∣ u ^ p - 1 := by
    rwa [hqpowstep, mul_dvd_mul_iff_left hqZ.ne_zero] at hd
  have hqup : (q : ℤ) ∣ u ^ p - 1 :=
    dvd_trans (dvd_pow_self (q : ℤ) (by omega : p - 2 ≠ 0)) hd'
  have hqu : (q : ℤ) ∣ u - 1 := cassels_prime_root_mod p q hp hq hqp u hqup
  have hnqS : ¬ (q : ℤ) ∣ casselsCyclo p u := by
    intro hqS
    have hqdiff : (q : ℤ) ∣ casselsCyclo p u - (p : ℤ) :=
      dvd_trans hqu (cassels_cyclo_sub_dvd p u)
    have hqpdvd : (q : ℤ) ∣ (p : ℤ) := by
      have he : casselsCyclo p u - (casselsCyclo p u - (p : ℤ)) = p := by ring
      simpa only [he] using dvd_sub hqS hqdiff
    have hqpdvdN : q ∣ p := by exact_mod_cast hqpdvd
    rcases (Nat.dvd_prime hp).mp hqpdvdN with he | he
    · exact hq.ne_one he
    · omega
  have hdU : (q : ℤ) ^ (p - 2) ∣ u - 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 2) hnqS
    rw [← int_pow_sub_one_factor p u]
    exact hd'
  have hlu : (q : ℤ) ^ (p - 2) + 1 ≤ u := by
    have := Int.le_of_dvd (by omega : 0 < u - 1) hdU
    omega
  have hxabs : |x| = (q : ℤ) * |b| * u := by
    rw [hxu, abs_mul, abs_mul, abs_of_pos hqpos, abs_of_pos hu]
  calc
    (q : ℤ) ^ (p - 1) + q = (q : ℤ) * ((q : ℤ) ^ (p - 2) + 1) := by
      rw [hqpowstep]
      ring
    _ ≤ (q : ℤ) * u := mul_le_mul_of_nonneg_left hlu hqpos.le
    _ = (q : ℤ) * 1 * u := by ring
    _ ≤ (q : ℤ) * |b| * u := by gcongr
    _ = |x| := hxabs.symm


end Catalan
end

/- Adapted from Catalan.Cassels.CoefficientBounds. -/

section
open scoped BigOperators

namespace Catalan

lemma casselsCoeff_real_eq (p q k : ℕ) (hq0 : 0 < q) :
    (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq0)
  have hfactor : ∀ i : ℕ,
      (p : ℚ) - (i : ℚ) * (q : ℚ) =
        (q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ)) := by
    intro i
    field_simp
  have hprod :
      (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        (q : ℚ) ^ k *
          (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) := by
    rw [show (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        ∏ i ∈ Finset.range k,
          ((q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ))) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hfactor i]]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp [Finset.card_range]
  have hrat : casselsCoeff p q k =
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) /
        (k.factorial : ℚ) := by
    unfold casselsCoeff
    rw [hprod]
    field_simp
  rw [hrat]
  rw [Rat.cast_div_of_ne_zero]
  · simp
  · exact_mod_cast (Rat.den_ne_zero
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))))
  · simpa using (Nat.factorial_ne_zero k)

lemma cassels_coeff_cutoff_aux (alpha : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ alpha) (hhi : alpha ≤ (m : ℝ)) :
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hfacpos : 0 < (m.factorial : ℝ) := by positivity
  have hfac_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    norm_num
  have hprod_nonneg :
      0 ≤ ∏ i ∈ Finset.range m, (alpha - (i : ℝ)) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
    have hi_le_alpha : (i : ℝ) ≤ alpha := by
      calc
        (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
        _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
        _ ≤ alpha := hlo
    exact sub_nonneg.mpr hi_le_alpha
  have hprod_le :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤
        ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
      have hi_le_alpha : (i : ℝ) ≤ alpha := by
        calc
          (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
          _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
          _ ≤ alpha := hlo
      exact sub_nonneg.mpr hi_le_alpha
    · intro i hi
      exact sub_le_sub_right hhi _
  have hprod_factorial :
      ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) = (m.factorial : ℝ) := by
    have hterm : ∀ i ∈ Finset.range m,
        ((m : ℝ) - (i : ℝ)) = ((m - i : ℕ) : ℝ) := by
      intro i hi
      have hi_le : i ≤ m := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hi_le]
    rw [show (∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ))) =
        ∏ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) by
      apply Finset.prod_congr rfl
      intro i hi
      exact hterm i hi]
    have hnat : ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
      rw [← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose]
      simp
    exact_mod_cast hnat
  have hprod_le_fac :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤ (m.factorial : ℝ) := by
    rw [← hprod_factorial]
    exact hprod_le
  have hlast_abs : |alpha - (m : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsplit :
      (∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) =
        (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * (alpha - (m : ℝ)) := by
    rw [Finset.prod_range_succ]
  have hdenpos : 0 < ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    positivity
  have hnum :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * |alpha - (m : ℝ)| ≤
        (m.factorial : ℝ) * 1 := by
    exact mul_le_mul hprod_le_fac hlast_abs (abs_nonneg _) hfacpos.le
  calc
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| =
        ((∏ i ∈ Finset.range m, (alpha - (i : ℝ))) *
          |alpha - (m : ℝ)|) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      rw [abs_div, hsplit, abs_mul, abs_of_nonneg hprod_nonneg, hfac_succ,
        abs_of_pos hdenpos]
    _ ≤ ((m.factorial : ℝ) * 1) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      exact div_le_div_of_nonneg_right hnum hdenpos.le
    _ = 1 / ((m : ℝ) + 1) := by
      field_simp

lemma cassels_coeff_cutoff_bound (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ)) :
    |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  rw [casselsCoeff_real_eq p q (m + 1) hq0]
  exact cassels_coeff_cutoff_aux ((p : ℝ) / (q : ℝ)) m hm hlo hhi

end Catalan
end

/- Adapted from Catalan.Cassels.TaylorBound. -/

section
open scoped BigOperators Topology
open Set

namespace Catalan

lemma hasDerivAt_shifted_rpow_product (α : ℝ) (k : ℕ) (s : ℝ)
    (hs : 0 < 1 + s) :
    HasDerivAt
      (fun x : ℝ => (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + x) (α - (k : ℝ)))
      ((∏ i ∈ Finset.range (k + 1), (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - ((k + 1 : ℕ) : ℝ))) s := by
  have h := (((hasDerivAt_id s).const_add 1).rpow_const
    (p := α - (k : ℝ)) (Or.inl (ne_of_gt hs))).const_mul
      (∏ i ∈ Finset.range k, (α - (i : ℝ)))
  simpa only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
    sub_add_eq_sub_sub, Real.rpow_eq_pow, id_eq, one_mul, mul_assoc] using h

lemma iteratedDerivWithin_shifted_rpow (α : ℝ) (k : ℕ) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hpos : ∀ x ∈ S, 0 < 1 + x)
    (s : ℝ) (hs : s ∈ S) :
    iteratedDerivWithin k (fun x : ℝ => Real.rpow (1 + x) α) S s =
      (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - (k : ℝ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun x hx => ih x hx) (ih s hs)]
    exact (hasDerivAt_shifted_rpow_product α k s (hpos s hs)).hasDerivWithinAt.derivWithin
      (hS s hs)

lemma contDiffOn_shifted_rpow (α : ℝ) (n : WithTop ℕ∞) (S : Set ℝ)
    (hpos : ∀ x ∈ S, 0 < 1 + x) :
    ContDiffOn ℝ n (fun x : ℝ => Real.rpow (1 + x) α) S := by
  exact (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
    (fun x hx => ne_of_gt (hpos x hx))

lemma taylorWithinEval_eq_casselsTaylor_of_coeff (p q m : ℕ)
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (S : Set ℝ) (hS : UniqueDiffOn ℝ S)
    (hpos : ∀ x ∈ S, 0 < 1 + x) (hzero : (0 : ℝ) ∈ S) (t : ℝ) :
    taylorWithinEval (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ)))
      m S 0 t = casselsTaylor p q m t := by
  rw [taylor_within_apply, casselsTaylor]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_shifted_rpow _ _ S hS hpos 0 hzero, hformula k]
  simp only [sub_zero, add_zero, Real.rpow_eq_pow, Real.one_rpow, mul_one, smul_eq_mul]
  ring

lemma cassels_rpow_le_inv_sq (x b γ : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbx : b ≤ x)
    (hglo : -2 ≤ γ) (hghi : γ ≤ 0) :
    Real.rpow x γ ≤ 1 / b ^ 2 := by
  calc
    Real.rpow x γ ≤ b ^ γ := Real.rpow_le_rpow_of_nonpos hb hbx hghi
    _ ≤ b ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 hglo
    _ = 1 / b ^ 2 := by norm_num [Real.rpow_neg hb.le, one_div]

lemma cassels_power_taylor_bound_of_coeff
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (hcoeff : |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  clear hq0
  by_cases ht0 : t = 0
  · subst t
    have htaylor0 : casselsTaylor p q m 0 = 1 := by
      rw [casselsTaylor, Finset.sum_eq_single 0]
      · simp [hformula 0]
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    simp [htaylor0]
  have h0t : (0 : ℝ) ≠ t := Ne.symm ht0
  have hb : 0 < 1 - |t| := sub_pos.mpr ht
  have hS : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc h0t
  have hlower : ∀ x ∈ uIcc (0 : ℝ) t, -|t| ≤ x := by
    intro x hx
    exact (le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hx.1
  have hpos : ∀ x ∈ uIcc (0 : ℝ) t, 0 < 1 + x := by
    intro x hx
    have hxlo := hlower x hx
    linarith
  have hf : ContDiffOn ℝ (m + 1)
      (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t) :=
    contDiffOn_shifted_rpow _ _ _ hpos
  have hd : DifferentiableOn ℝ
      (iteratedDerivWithin m
        (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t))
      (uIcc 0 t) := by
    apply hf.differentiableOn_iteratedDerivWithin _ hS
    norm_cast
    omega
  obtain ⟨x, hx, hrem⟩ := taylor_mean_remainder_lagrange h0t hf.of_succ
    (hd.mono Ioo_subset_Icc_self)
  have hxS : x ∈ uIcc (0 : ℝ) t := ⟨hx.1.le, hx.2.le⟩
  rw [taylorWithinEval_eq_casselsTaylor_of_coeff p q m hformula _ hS hpos
    left_mem_uIcc t, iteratedDerivWithin_shifted_rpow _ _ _ hS hpos x hxS] at hrem
  simp only [sub_zero] at hrem
  have hrem' : Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t =
      (casselsCoeff p q (m + 1) : ℝ) *
        Real.rpow (1 + x) ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) *
        t ^ (m + 1) := by
    rw [hrem, hformula (m + 1)]
    ring
  have hrpow : Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ 1 / (1 - |t|) ^ 2 := by
    apply cassels_rpow_le_inv_sq _ _ _ hb
    · linarith [abs_nonneg t]
    · linarith [hlower x hxS]
    · push_cast
      linarith
    · push_cast
      linarith
  have hrpow0 : 0 ≤ Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (hpos x hxS).le _
  rw [hrem', abs_mul, abs_mul, abs_of_nonneg hrpow0, abs_pow]
  calc
    _ ≤ (1 / ((m : ℝ) + 1)) * (1 / (1 - |t|) ^ 2) * |t| ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg t) _)
      exact mul_le_mul hcoeff hrpow hrpow0 (by positivity)
    _ = |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Catalan
end

/- Adapted from Catalan.Cassels.RootCorrection. -/

section
namespace Catalan

lemma cassels_rpow_sub_le {r L A B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hL : 0 < L) (hA : L ≤ A) (hB : L ≤ B) :
    |Real.rpow B r - Real.rpow A r| ≤
      (r * Real.rpow L (r - 1)) * |B - A| := by
  have hd : ∀ x ∈ Set.Ici L,
      HasDerivWithinAt (fun x : ℝ => Real.rpow x r)
        (r * Real.rpow x (r - 1)) (Set.Ici L) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hL.trans_le hx)))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici L,
      ‖r * Real.rpow x (r - 1)‖ ≤ r * Real.rpow L (r - 1) := by
    intro x hx
    simp only [Real.rpow_eq_pow]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hr0 (Real.rpow_nonneg (hL.le.trans hx) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hL hx (sub_nonpos.mpr hr1)) hr0
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici L) hA hB

lemma cassels_root_inputs_lower (p : ℕ) (hpodd : Odd p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    0 < (1 - |t|) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p - t ^ p := by
  have hb : 0 < 1 - |t| := by linarith
  have hb1 : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
  have hba : 1 - |t| ≤ 1 + t := by linarith [neg_abs_le t]
  have hA : (1 - |t|) ^ p ≤ (1 + t) ^ p := pow_le_pow_left₀ hb.le hba p
  refine ⟨pow_pos hb p, hA, ?_⟩
  by_cases ht0 : 0 ≤ t
  · have hp0 : p ≠ 0 := by rcases hpodd with ⟨k, hk⟩; omega
    have hbin := pow_add_pow_le (x := (1 : ℝ)) (y := t) (n := p)
      zero_le_one ht0 hp0
    have hbp : (1 - |t|) ^ p ≤ 1 := pow_le_one₀ hb.le hb1
    simp only [one_pow] at hbin
    linarith
  · have htp : t ^ p ≤ 0 := hpodd.pow_nonpos (le_of_not_ge ht0)
    linarith

lemma cassels_power_absorption (p m : ℕ) (hmp : m + 1 ≤ p)
    (α u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) (hb1 : b ≤ 1) (hub : u ≤ b)
    (hlo : (m : ℝ) - 1 ≤ α) :
    u ^ p * Real.rpow b (α - (p : ℝ)) ≤ u ^ (m + 1) / b ^ 2 := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hmp
  have hcast : (p : ℝ) = (m : ℝ) + 1 + (N : ℝ) := by exact_mod_cast hN
  calc
    u ^ p * b ^ (α - (p : ℝ)) =
        (u ^ (m + 1) * u ^ N) * b ^ (α - (p : ℝ)) := by
      rw [hN, pow_add]
    _ ≤ (u ^ (m + 1) * b ^ N) * b ^ (α - (p : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hub N) (pow_nonneg hu _))
        (Real.rpow_nonneg hb.le _)
    _ = u ^ (m + 1) * b ^ (α - (m : ℝ) - 1) := by
      rw [mul_assoc, ← Real.rpow_natCast b N, ← Real.rpow_add hb]
      congr 2
      linarith
    _ ≤ u ^ (m + 1) * b ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)) (pow_nonneg hu _)
    _ = u ^ (m + 1) / b ^ 2 := by
      rw [Real.rpow_neg hb.le, Real.rpow_ofNat]
      rfl

lemma cassels_root_correction_bound
    (p q m : ℕ) (hpodd : Odd p) (hq0 : 0 < q) (hmp : m + 1 ≤ p)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hr0 : 0 ≤ (1 : ℝ) / q := le_of_lt (one_div_pos.mpr hq)
  have hr1 : (1 : ℝ) / q ≤ 1 := (div_le_one hq).mpr hq1
  have hb : 0 < 1 - |t| := by linarith
  have ha : 0 < 1 + t := by linarith [neg_abs_le t]
  obtain ⟨hL, hA, hB⟩ := cassels_root_inputs_lower p hpodd t ht
  have hroot := cassels_rpow_sub_le hr0 hr1 hL hA hB
  have hAr : Real.rpow ((1 + t) ^ p) ((1 : ℝ) / q) =
      Real.rpow (1 + t) ((p : ℝ) / q) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have hLr : Real.rpow ((1 - |t|) ^ p) ((1 : ℝ) / q - 1) =
      Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ)) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    ring
  have hdiff : |((1 + t) ^ p - t ^ p) - (1 + t) ^ p| = |t| ^ p := by
    rw [sub_sub_cancel_left, abs_neg, abs_pow]
  rw [hAr, hLr, hdiff] at hroot
  have habs := cassels_power_absorption p m hmp ((p : ℝ) / q) |t| (1 - |t|)
    (abs_nonneg t) hb (by linarith [abs_nonneg t]) (by linarith) hlo
  unfold casselsF
  calc
    |Real.rpow ((1 + t) ^ p - t ^ p) ((1 : ℝ) / q) -
        Real.rpow (1 + t) ((p : ℝ) / q)|
      ≤ ((1 : ℝ) / q * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) * |t| ^ p := hroot
    _ = ((1 : ℝ) / q) *
        (|t| ^ p * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) := by ring
    _ ≤ ((1 : ℝ) / q) * (|t| ^ (m + 1) / (1 - |t|) ^ 2) :=
      mul_le_mul_of_nonneg_left habs hr0
    _ = |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

end Catalan
end

/- Adapted from Catalan.Cassels.RemainderArithmetic. -/

section
namespace Catalan

/-- The arithmetic bounds needed by the two analytic estimates. -/
lemma cassels_index_bounds (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    3 ≤ q ∧ Odd p ∧ 2 ≤ casselsIndex p q ∧ casselsIndex p q + 1 ≤ p ∧
      (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) ∧
      (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hd : 1 ≤ p / q := Nat.div_pos (Nat.le_of_lt hqp) hq.pos
  have hmul : q * (p / q) ≤ p := Nat.mul_div_le p q
  have h3d : 3 * (p / q) ≤ q * (p / q) :=
    Nat.mul_le_mul_right (p / q) hq3
  have hm : 2 ≤ casselsIndex p q := by unfold casselsIndex; omega
  have hmp : casselsIndex p q + 1 ≤ p := by unfold casselsIndex; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlo : (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hqR).mpr
    have hmulR : (q : ℝ) * (p / q : ℕ) ≤ (p : ℝ) := by exact_mod_cast hmul
    simp only [casselsIndex, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    nlinarith
  have hupper : p < (p / q + 1) * q := by
    have hmod := Nat.mod_lt p hq.pos
    have hdecomp := Nat.mod_add_div p q
    nlinarith
  have hhi : (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    exact_mod_cast hupper
  exact ⟨hq3, hp.odd_of_ne_two hp2, hm, hmp, hlo, hhi⟩

/-- Combine the two estimates using q≥3 and m+1≥3. -/
lemma cassels_remainder_of_bounds (p q m : ℕ) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (t : ℝ) (ht : |t| < 1)
    (hTaylor : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) -
        casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2))
    (hRoot : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2)) :
    |casselsF p q t - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (1 - |t|) ^ 2 := by
  let R : ℝ := |t| ^ (m + 1) / (1 - |t|) ^ 2
  have hR : 0 ≤ R := div_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show 3 ≤ m + 1 by omega)
  have hRoot' : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤ R / 3 := by
    apply hRoot.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hqR (sq_nonneg _))
  have hTaylor' : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤ R / 3 := by
    apply hTaylor.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hmR (sq_nonneg _))
  have htri := abs_sub_le (casselsF p q t)
    (Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))) (casselsTaylor p q m t)
  change _ ≤ R
  linarith


end Catalan
end

/- Adapted from Catalan.Cassels.Remainder. -/

section
open scoped BigOperators

namespace Catalan

/-- The finite Taylor estimate with its coefficient premises discharged. -/
lemma cassels_power_taylor_bound
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  exact cassels_power_taylor_bound_of_coeff p q m hq0 hm hlo hhi
    (fun k => casselsCoeff_real_eq p q k hq0)
    (cassels_coeff_cutoff_bound p q m hq0 hm hlo hhi) t ht

/-- The uniform Cassels remainder bound, with the original signature.
Both signs of t and both endpoints of the closed half interval are included. -/
lemma cassels_remainder_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - casselsTaylor p q (casselsIndex p q) t| ≤
      |t| ^ (casselsIndex p q + 1) / (1 - |t|) ^ 2 := by
  obtain ⟨hq3, hpodd, hm2, hmp, hlo, hhi⟩ :=
    cassels_index_bounds p q hp hq hp2 hq2 hqp
  have ht1 : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  exact cassels_remainder_of_bounds p q (casselsIndex p q) hq3 hm2 t ht1
    (cassels_power_taylor_bound p q (casselsIndex p q) hq.pos (by omega)
      hlo hhi.le t ht1)
    (cassels_root_correction_bound p q (casselsIndex p q) hpodd hq.pos
      hmp hlo t ht)


end Catalan
end

/- Adapted from Catalan.Cassels.ErrorBound. -/

section
open scoped BigOperators

namespace Catalan

lemma cassels_index_mul_gt (p q : ℕ) (hq : 0 < q) :
    p < casselsIndex p q * q := by
  have hmod := Nat.mod_lt p hq
  have hdecomp := Nat.mod_add_div p q
  unfold casselsIndex
  nlinarith

lemma cassels_scaled_power (a : ℝ) (ha : a ≠ 0) (q m k : ℕ) (hk : k ≤ m) :
    a ^ (m * q) * (1 / a ^ q) ^ k = a ^ (q * (m - k)) := by
  have he : q * (m - k) + q * k = m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm]
  rw [one_div, inv_pow, ← pow_mul, ← he, pow_add]
  exact mul_inv_cancel_right₀ (pow_ne_zero _ ha) _

lemma cassels_error_real_identity (p q : ℕ) (a y : ℤ)
    (ha : (a : ℝ) ≠ 0) (hmq : p ≤ casselsIndex p q * q)
    (hF : casselsF p q (1 / (a : ℝ) ^ q) = (y : ℝ) / (a : ℝ) ^ p) :
    (casselsError p q a y : ℝ) =
      (a : ℝ) ^ (casselsIndex p q * q) *
        (casselsF p q (1 / (a : ℝ) ^ q) -
          casselsTaylor p q (casselsIndex p q) (1 / (a : ℝ) ^ q)) := by
  unfold casselsError casselsTaylor
  push_cast
  rw [hF, mul_sub, Finset.mul_sum]
  congr 1
  · have he := Nat.sub_add_cancel hmq
    conv_rhs => rw [← he, pow_add]
    field_simp
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ casselsIndex p q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← mul_assoc, mul_comm ((a : ℝ) ^ _) (casselsCoeff p q k : ℝ), mul_assoc,
      cassels_scaled_power (a : ℝ) ha q (casselsIndex p q) k hk']

lemma cassels_root_identification (p q : ℕ) (hpodd : Odd p) (hqodd : Odd q)
    (hq0 : q ≠ 0) (x y a : ℝ) (ha : a ≠ 0)
    (hxa : x - 1 = a ^ q) (h : x ^ p = y ^ q + 1)
    (ht : |1 / a ^ q| ≤ (1 : ℝ) / 2) :
    casselsF p q (1 / a ^ q) = y / a ^ p := by
  have hx : 1 + 1 / a ^ q = x / a ^ q := by
    apply (eq_div_iff (pow_ne_zero _ ha)).mpr
    field_simp
    linarith
  have he : (y / a ^ p) ^ q = (1 + 1 / a ^ q) ^ p - (1 / a ^ q) ^ p := by
    rw [hx]
    simp only [div_pow, one_pow, ← pow_mul, Nat.mul_comm p q]
    rw [← sub_div]
    congr 1
    linarith
  obtain ⟨hL, _, hB⟩ := cassels_root_inputs_lower p hpodd (1 / a ^ q) ht
  have hy : 0 < y / a ^ p := hqodd.pow_pos_iff.mp (he ▸ hL.trans_le hB)
  unfold casselsF
  rw [← he, one_div]
  exact Real.pow_rpow_inv_natCast hy.le hq0

lemma cassels_abs_power_lower (a : ℝ) (q : ℕ) (ha : 2 ≤ |a|) (hq : 3 ≤ q) :
    8 ≤ |a| ^ q := by
  have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  have h2 : (2 : ℝ) ^ q ≤ |a| ^ q := pow_le_pow_left₀ (by norm_num) ha q
  norm_num at h1
  exact h1.trans h2

lemma cassels_abs_x_bounds (a x : ℝ) (q : ℕ) (hx : x - 1 = a ^ q) :
    |a| ^ q - 1 ≤ |x| ∧ |x| ≤ |a| ^ q + 1 := by
  have h1 := abs_sub x 1
  have h2 := abs_add_le (x - 1) 1
  rw [hx, abs_pow, abs_one] at h1
  rw [sub_add_cancel, hx, abs_pow, abs_one] at h2
  exact ⟨by linarith, h2⟩

lemma cassels_geometric_scaled_bound (A : ℝ) (m : ℕ) (hA : 8 ≤ A) :
    A ^ m * ((1 / A) ^ (m + 1) / (1 - 1 / A) ^ 2) = A / (A - 1) ^ 2 := by
  have hA0 : A ≠ 0 := by linarith
  have hA1 : A - 1 ≠ 0 := by linarith
  rw [pow_succ, mul_div_assoc, ← mul_assoc]
  have hc : A ^ m * (1 / A) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel hA0, one_pow]
  rw [hc, one_mul]
  field_simp

lemma cassels_geometric_comparison (A X : ℝ) (hA : 8 ≤ A)
    (hXlo : A - 1 ≤ X) (hXhi : X ≤ A + 1) :
    A / (A - 1) ^ 2 ≤ 1 / (X - 3) := by
  have hA1 : 0 < A - 1 := by linarith
  have hA2 : 0 < A - 2 := by linarith
  have hX3 : 0 < X - 3 := by linarith
  calc
    A / (A - 1) ^ 2 ≤ 1 / (A - 2) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hA1) hA2).mpr
      nlinarith
    _ ≤ 1 / (X - 3) := by
      exact one_div_le_one_div_of_le hX3 (by linarith)

lemma cassels_error_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1) :
    |casselsError p q a y| ≤ 1 / (((|x| : ℤ) : ℚ) - 3) := by
  have haR : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at haR
    norm_num at haR
  have hxaR : (x : ℝ) - 1 = (a : ℝ) ^ q := by exact_mod_cast hxa
  have hR : (x : ℝ) ^ p = (y : ℝ) ^ q + 1 := by exact_mod_cast h
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let A : ℝ := |(a : ℝ)| ^ q
  have hA : 8 ≤ A := cassels_abs_power_lower (a : ℝ) q haR hq3
  have hA0 : 0 < A := by linarith
  have htA : |1 / (a : ℝ) ^ q| = 1 / A := by
    simp only [abs_div, abs_one, abs_pow, A]
  have ht : |1 / (a : ℝ) ^ q| ≤ (1 : ℝ) / 2 := by
    rw [htA]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hF := cassels_root_identification p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) hq.ne_zero (x : ℝ) (y : ℝ) (a : ℝ) ha0 hxaR hR ht
  have hE := cassels_error_real_identity p q a y ha0
    (cassels_index_mul_gt p q hq.pos).le hF
  have hrem := cassels_remainder_bound p q hp hq hp2 hq2 hqp
    (1 / (a : ℝ) ^ q) ht
  have hscale : |(a : ℝ) ^ (casselsIndex p q * q)| = A ^ casselsIndex p q := by
    rw [abs_pow, Nat.mul_comm, pow_mul]
  have hbound : |(casselsError p q a y : ℝ)| ≤
      A / (A - 1) ^ 2 := by
    rw [hE, abs_mul, hscale]
    calc
      _ ≤ A ^ casselsIndex p q *
          (|1 / (a : ℝ) ^ q| ^ (casselsIndex p q + 1) /
            (1 - |1 / (a : ℝ) ^ q|) ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (pow_nonneg hA0.le _)
      _ = A / (A - 1) ^ 2 := by
        rw [htA]
        exact cassels_geometric_scaled_bound A (casselsIndex p q) hA
  obtain ⟨hXlo, hXhi⟩ := cassels_abs_x_bounds (a : ℝ) (x : ℝ) q hxaR
  have hfinal := hbound.trans (cassels_geometric_comparison A |(x : ℝ)| hA hXlo hXhi)
  exact_mod_cast hfinal


end Catalan
end

/- Adapted from Catalan.Cassels.DenominatorDefs. -/

section
open scoped BigOperators

namespace Catalan

/-- The signed numerator product of the generalized binomial coefficient. -/
def casselsNumProd (p q k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, ((p : ℤ) - (i : ℤ) * (q : ℤ))

/-- The factorial after removing its full `q`-power. -/
def casselsFactorialCore (q k : ℕ) : ℕ :=
  k.factorial / q ^ padicValNat q k.factorial

/-- The candidate integral numerator; exactness is proved separately. -/
def casselsCoeffNum (p q k : ℕ) : ℤ :=
  casselsNumProd p q k / (casselsFactorialCore q k : ℤ)

end Catalan
end

/- Adapted from Catalan.Cassels.FactorialCore. -/

section
open scoped BigOperators

namespace Catalan

lemma cassels_factorial_core_spec
    (q k : ℕ) (hq : q.Prime) :
    0 < casselsFactorialCore q k ∧
    k.factorial = q ^ padicValNat q k.factorial * casselsFactorialCore q k ∧
    (¬ q ∣ casselsFactorialCore q k) ∧
    q.Coprime (casselsFactorialCore q k) := by
  let n : ℕ := k.factorial
  let e : ℕ := padicValNat q n
  let u : ℕ := n / q ^ e
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.factorial_pos k
  have hpow : q ^ e ∣ n := by
    exact (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hn.ne').2 le_rfl
  have hdecomp : n = q ^ e * u := by
    dsimp [u]
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hpow).symm
  have hu : 0 < u := by
    by_contra h
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos h
    rw [hu0, mul_zero] at hdecomp
    exact hn.ne' hdecomp
  have hnot : ¬ q ∣ u := by
    intro hqu
    have hmul : q ^ e * q ∣ q ^ e * u := Nat.mul_dvd_mul_left _ hqu
    have hs : q ^ (e + 1) ∣ n := by
      rw [pow_succ, hdecomp]
      exact hmul
    have hle : e + 1 ≤ padicValNat q n :=
      (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hn.ne').1 hs
    exact (Nat.not_succ_le_self e) hle
  have hcop : q.Coprime u := hq.coprime_iff_not_dvd.2 hnot
  simpa only [casselsFactorialCore, n, e, u] using ⟨hu, hdecomp, hnot, hcop⟩

lemma cassels_numProd_not_dvd
    (p q k : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsNumProd p q k := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  unfold casselsNumProd
  apply hqZ.not_dvd_finsetProd
  intro i hi hdiv
  apply hqp
  have hqi : (q : ℤ) ∣ (i : ℤ) * (q : ℤ) := by
    exact dvd_mul_of_dvd_right (dvd_refl (q : ℤ)) _
  have hadd : (q : ℤ) ∣ ((p : ℤ) - (i : ℤ) * (q : ℤ)) + (i : ℤ) * (q : ℤ) :=
    dvd_add hdiv hqi
  have hpZ : (q : ℤ) ∣ (p : ℤ) := by simpa using hadd
  simpa using (Int.natCast_dvd.mp hpZ)


end Catalan
end

/- Adapted from Catalan.Cassels.FactorialTransfer. -/

section
open scoped BigOperators

namespace Catalan

/-- A divisor of `k!` coprime to `q` divides the signed numerator product. -/
lemma cassels_factorial_divisor_dvd_numProd (p q d k : Nat) (hd : 0 < d)
    (hdk : d ∣ k.factorial) (hqd : q.Coprime d) :
    (d : Int) ∣ casselsNumProd p q k := by
  obtain ⟨s, hs⟩ := Int.mod_coprime hqd
  let r : Int := (p : Int) * s
  have hpr : (p : Int) ≡ (q : Int) * r [ZMOD (d : Int)] := by
    simpa [r, mul_assoc, mul_comm, mul_left_comm] using (hs.mul_left (p : Int)).symm
  have hprod : casselsNumProd p q k ≡
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) [ZMOD (d : Int)] := by
    unfold casselsNumProd
    apply Int.ModEq.prod
    intro i hi
    convert hpr.sub_right ((i : Int) * (q : Int)) using 1
    ring
  have hdf : (d : Int) ∣ (k.factorial : Int) := by
    exact_mod_cast hdk
  have hfac : (d : Int) ∣ ∏ i ∈ Finset.range k, (-r + (i : Int)) :=
    hdf.trans (Nat.factorial_coe_dvd_prod k (-r))
  have hscaled : (d : Int) ∣
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) := by
    rw [Finset.prod_mul_distrib]
    exact dvd_mul_of_dvd_right hfac _
  exact hprod.dvd_iff.mpr hscaled

end Catalan
end

/- Adapted from Catalan.Cassels.CoefficientReconstruction. -/

section
open scoped BigOperators

namespace Catalan

/-- Casting the signed integer product recovers the rational numerator. -/
lemma casselsCoeff_eq_numProd (p q k : ℕ) :
    casselsCoeff p q k = (casselsNumProd p q k : ℚ) /
      ((q : ℚ) ^ k * (k.factorial : ℚ)) := by
  simp only [casselsCoeff, casselsNumProd, Int.cast_prod, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]

/-- Rational reconstruction once the factorial decomposition and exact
integer numerator division have been established. -/
lemma cassels_coeff_eq_of_factorization (p q k u : ℕ) (B : ℤ)
    (hq : q ≠ 0) (hu : u ≠ 0)
    (hfac : k.factorial = q ^ padicValNat q k.factorial * u)
    (hnum : casselsNumProd p q k = (u : ℤ) * B) :
    casselsCoeff p q k = (B : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hfacQ : (k.factorial : ℚ) =
      (q : ℚ) ^ padicValNat q k.factorial * (u : ℚ) := by
    exact_mod_cast hfac
  have hnumQ : (casselsNumProd p q k : ℚ) = (u : ℚ) * (B : ℚ) := by
    exact_mod_cast hnum
  rw [casselsCoeff_eq_numProd, hnumQ, hfacQ, casselsDenExp, pow_add]
  field_simp


end Catalan
end

/- Adapted from Catalan.Cassels.Denominator. -/

section
namespace Catalan

/-- The prime-to-`q` part of the factorial divides the signed product, so
the candidate integral numerator is an exact quotient. -/
lemma cassels_coeffNum_mul_core (p q k : ℕ) (hq : q.Prime) :
    casselsNumProd p q k =
      (casselsFactorialCore q k : ℤ) * casselsCoeffNum p q k := by
  obtain ⟨hpos, hfac, _, hcop⟩ := cassels_factorial_core_spec q k hq
  have hcoreDvd : casselsFactorialCore q k ∣ k.factorial := by
    exact ⟨q ^ padicValNat q k.factorial, by simpa only [Nat.mul_comm] using hfac⟩
  have hdvd := cassels_factorial_divisor_dvd_numProd
    p q (casselsFactorialCore q k) k hpos hcoreDvd hcop
  unfold casselsCoeffNum
  simpa only [Int.mul_comm] using (Int.ediv_mul_cancel hdvd).symm

/-- The exact denominator identity does not require `q ∤ p`. -/
lemma cassels_coeff_eq_coeffNum (p q k : ℕ) (hq : q.Prime) :
    casselsCoeff p q k =
      (casselsCoeffNum p q k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  obtain ⟨hpos, hfac, _, _⟩ := cassels_factorial_core_spec q k hq
  exact cassels_coeff_eq_of_factorization p q k (casselsFactorialCore q k)
    (casselsCoeffNum p q k) hq.ne_zero hpos.ne' hfac
    (cassels_coeffNum_mul_core p q k hq)

/-- Divisibility of the chosen numerator would imply divisibility of the
original product, contradicting the factorwise prime argument. -/
lemma cassels_coeffNum_not_dvd (p q k : ℕ)
    (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsCoeffNum p q k := by
  intro hdiv
  apply cassels_numProd_not_dvd p q k hq hqp
  rw [cassels_coeffNum_mul_core p q k hq]
  exact dvd_mul_of_dvd_right hdiv _

/-- Cassels' coefficient denominator lemma with the original signature. The
numerator function is given explicitly by integer division. -/
lemma cassels_coeff_denominator (p q : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ∃ B : ℕ → ℤ, (∀ k, ¬ (q : ℤ) ∣ B k) ∧
      ∀ k, casselsCoeff p q k = (B k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  exact ⟨casselsCoeffNum p q, fun k => cassels_coeffNum_not_dvd p q k hq hqp,
    fun k => cassels_coeff_eq_coeffNum p q k hq⟩

/-- The immediate valuation consequence of the coefficient-denominator lemma. -/
lemma cassels_coeff_padicValRat (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (k : ℕ) :
    padicValRat q (casselsCoeff p q k) = -(casselsDenExp q k : ℤ) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  have hb0 : B k ≠ 0 := by
    intro hb
    apply hBunit k
    rw [hb]
    exact dvd_zero _
  have hbQ : (B k : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [hB k, padicValRat.div hbQ (pow_ne_zero _ hqQ),
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hBunit k),
    padicValRat.pow, padicValRat.self hq.one_lt, mul_one]
  simp only [Nat.cast_zero, zero_sub]


end Catalan
end

/- Adapted from Catalan.Cassels.ErrorIntegral. -/

section
open scoped BigOperators

namespace Catalan

lemma cassels_denexp_strictMono (q : ℕ) (hq : q.Prime) :
    StrictMono (casselsDenExp q) := by
  let : Fact q.Prime := ⟨hq⟩
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [casselsDenExp, Nat.factorial_succ,
    padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  omega

lemma cassels_denexp_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    casselsDenExp q (casselsIndex p q) ≤ p - 2 := by
  let : Fact q.Prime := ⟨hq⟩
  let m := casselsIndex p q
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hp5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hm0 : m ≠ 0 := Nat.succ_ne_zero (p / q)
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q hm0
  have hdiv := Nat.div_add_mod p q
  have hmq : m * q ≤ p + q := by
    dsimp [m, casselsIndex]
    have := Nat.div_mul_le_self p q
    nlinarith
  have hp1 : p - 1 + 1 = p := by omega
  have hp2' : p - 2 + 2 = p := by omega
  have hq1 : q - 1 + 1 = q := by omega
  have hq2' : q - 2 + 2 = q := by omega
  have hproduct : 3 ≤ (p - 2) * (q - 2) := by
    have h1 : 3 ≤ p - 2 := by omega
    have h2 : 1 ≤ q - 2 := by omega
    calc
      3 = 3 * 1 := by norm_num
      _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul h1 h2
  have hcomp : p + q ≤ (p - 1) * (q - 1) := by
    have he : (p - 1) * (q - 1) + 3 = p + q + (p - 2) * (q - 2) := by
      calc
        _ = ((p - 2) + 1) * ((q - 2) + 1) + 3 := by
          rw [show p - 1 = (p - 2) + 1 by omega,
            show q - 1 = (q - 2) + 1 by omega]
        _ = ((p - 2) + 2) + ((q - 2) + 2) + (p - 2) * (q - 2) := by ring
        _ = _ := by rw [hp2', hq2']
    omega
  have hmul : (q - 1) * casselsDenExp q m < (q - 1) * (p - 1) := by
    have he : (q - 1) * casselsDenExp q m + m =
        m * q + (q - 1) * padicValNat q m.factorial := by
      dsimp [casselsDenExp]
      calc
        _ = m * ((q - 1) + 1) + (q - 1) * padicValNat q m.factorial := by ring
        _ = _ := by rw [hq1]
    have hfirst : (q - 1) * casselsDenExp q m < m * q := by
      apply Nat.lt_of_add_lt_add_right (n := m)
      rw [he]
      exact Nat.add_lt_add_left hv _
    exact hfirst.trans_le (by simpa only [Nat.mul_comm] using hmq.trans hcomp)
  have hlt : casselsDenExp q m < p - 1 := by
    by_contra hn
    have hn' : p - 1 ≤ casselsDenExp q m := by omega
    have ht := Nat.mul_le_mul_left (q - 1) hn'
    omega
  change casselsDenExp q m ≤ p - 2
  omega

lemma cassels_error_integral_nonzero (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (a y : ℤ) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) =
      (casselsScale p q : ℚ) * casselsError p q a y := by
  classical
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  let m := casselsIndex p q
  let E := casselsDenExp q m
  let D : ℤ := (q : ℤ) ^ E
  let c : ℕ → ℤ := fun k => (q : ℤ) ^ (E - casselsDenExp q k) * B k
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hmono := cassels_denexp_strictMono q hq
  have hclear : ∀ k, k ≤ m → (c k : ℚ) = (D : ℚ) * casselsCoeff p q k := by
    intro k hk
    have hEk : casselsDenExp q k ≤ E := hmono.monotone hk
    have he : E - casselsDenExp q k + casselsDenExp q k = E := by omega
    have hpow : (q : ℚ) ^ E =
        (q : ℚ) ^ (E - casselsDenExp q k) * (q : ℚ) ^ casselsDenExp q k := by
      rw [← pow_add, he]
    dsimp [c, D]
    push_cast
    rw [hB k, hpow]
    field_simp [hq0] <;> ring
  have hcdiv : ∀ k, k < m → (q : ℤ) ∣ c k := by
    intro k hk
    have hEk : casselsDenExp q k < E := hmono hk
    have hdelta := Nat.sub_pos_of_lt hEk
    obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdelta)
    dsimp [c]
    rw [he, pow_succ]
    refine ⟨(q : ℤ) ^ j * B k, ?_⟩
    ring
  have hcmm : c m = B m := by
    simp only [c, E, Nat.sub_self, pow_zero, one_mul]
  have hmpos : 0 < m := Nat.succ_pos (p / q)
  have hE0 : E ≠ 0 := by
    apply Nat.ne_of_gt
    exact Nat.add_pos_left hmpos _
  have hDdiv : (q : ℤ) ∣ D := dvd_pow_self (q : ℤ) hE0
  let L : ℤ := ∑ k ∈ Finset.range m, c k * a ^ (q * (m - k))
  let N : ℤ := D * a ^ (m * q - p) * y -
    ∑ k ∈ Finset.range (m + 1), c k * a ^ (q * (m - k))
  have hLdiv : (q : ℤ) ∣ L := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (hcdiv k (Finset.mem_range.mp hk)) _
  have hfirst : (q : ℤ) ∣ D * a ^ (m * q - p) * y :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hDdiv _) _
  have hNform : N = D * a ^ (m * q - p) * y - (L + B m) := by
    dsimp [N, L]
    rw [Finset.sum_range_succ, hcmm]
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
  have hN0 : N ≠ 0 := by
    intro h0
    have he : D * a ^ (m * q - p) * y - L = B m := by
      rw [hNform] at h0
      linarith
    have ht := dvd_sub hfirst hLdiv
    rw [he] at ht
    exact hBunit m ht
  refine ⟨N, hN0, ?_⟩
  have hsum :
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
      (D : ℚ) * ∑ k ∈ Finset.range (m + 1),
        casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hclear k (by have ht := Finset.mem_range.mp hk; omega)]
    ring
  change (N : ℚ) = (D : ℚ) * casselsError p q a y
  dsimp [N, casselsError]
  push_cast
  change (D : ℚ) * (a : ℚ) ^ (m * q - p) * (y : ℚ) -
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
    (D : ℚ) * ((a : ℚ) ^ (m * q - p) * (y : ℚ) -
      ∑ k ∈ Finset.range (m + 1), casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)))
  rw [hsum]
  ring



end Catalan
end

/- Adapted from Catalan.Cassels.Divisibility. -/

section
namespace Catalan

lemma cassels_lower_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  obtain ⟨b, u, hb, hu, hyb, hsu, hxu⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h hqx
  exact cassels_lower_bound_from_relations p q hp hq hp2 hq2 hqp
    x y b u hb hu hyb hsu hxu

lemma cassels_scaled_error_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1)
    (hlarge : (q : ℤ) ^ (p - 1) + q ≤ |x|) :
    |(casselsScale p q : ℚ) * casselsError p q a y| < 1 := by
  have hq3N : 3 ≤ q := by have ht := hq.two_le; omega
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3N
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  have hQpos : (0 : ℚ) < (q : ℚ) ^ (p - 1) := pow_pos hqpos _
  have hlargeQ : (q : ℚ) ^ (p - 1) + (q : ℚ) ≤ ((|x| : ℤ) : ℚ) := by
    exact_mod_cast hlarge
  have hden : (q : ℚ) ^ (p - 1) ≤ ((|x| : ℤ) : ℚ) - 3 := by linarith
  have herr := cassels_error_bound p q hp hq hp2 hq2 hqp x y a ha hxa h
  have herr' : |casselsError p q a y| ≤ 1 / (q : ℚ) ^ (p - 1) :=
    le_trans herr (one_div_le_one_div_of_le hQpos hden)
  have hE := cassels_denexp_bound p q hp hq hp2 hq2 hqp
  let E := casselsDenExp q (casselsIndex p q)
  have hscale : (casselsScale p q : ℚ) = (q : ℚ) ^ E := by
    simp only [casselsScale, Int.cast_pow, Int.cast_natCast, E]
  have hDpos : (0 : ℚ) ≤ (casselsScale p q : ℚ) := by
    rw [hscale]
    exact pow_nonneg hqpos.le _
  have hDle : (casselsScale p q : ℚ) ≤ (q : ℚ) ^ (p - 2) := by
    rw [hscale]
    have he : E + (p - 2 - E) = p - 2 := by dsimp [E]; omega
    have hone : (1 : ℚ) ≤ (q : ℚ) ^ (p - 2 - E) := by
      have hbase : (1 : ℚ) ≤ (q : ℚ) := by linarith
      induction (p - 2 - E) with
      | zero => simp only [pow_zero, le_refl]
      | succ n ih =>
          rw [pow_succ]
          have hm := mul_le_mul_of_nonneg_right ih hqpos.le
          nlinarith
    have ht := mul_le_mul_of_nonneg_left hone (pow_nonneg hqpos.le E)
    rw [mul_one, ← pow_add, he] at ht
    exact ht
  calc
    |(casselsScale p q : ℚ) * casselsError p q a y| =
        (casselsScale p q : ℚ) * |casselsError p q a y| := by
          rw [abs_mul, abs_of_nonneg hDpos]
    _ ≤ (q : ℚ) ^ (p - 2) * (1 / (q : ℚ) ^ (p - 1)) :=
      mul_le_mul hDle herr' (abs_nonneg _) (pow_nonneg hqpos.le _)
    _ = 1 / (q : ℚ) := by
      have he : p - 1 = (p - 2) + 1 := by have ht := hp.two_le; omega
      rw [he, pow_succ]
      field_simp [hq0] <;> ring
    _ ≤ (1 : ℚ) / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    _ < 1 := by norm_num

lemma cassels_ordered_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  by_contra hpy
  have hqx := cassels_easy_q_dvd_x p q hp hq hp2 hq2 hqp x y hx hy h
  have hlarge := cassels_lower_bound p q hp hq hp2 hq2 hqp x y hx hy h hqx
  obtain ⟨a, ha0, hxa⟩ := cassels_bad_factor p q hp hq hq2 x y hy h hpy
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have ha1 : a ≠ 1 := by
    intro ha
    rw [ha, one_pow] at hxa
    have hx2 : x = 2 := by linarith
    have hqdiv2 : q ∣ 2 := by
      rw [hx2] at hqx
      exact_mod_cast hqx
    rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv2 with hq1 | hqeq
    · exact hq.ne_one hq1
    · exact hq2 hqeq
  have ham1 : a ≠ -1 := by
    intro ha
    rw [ha, hoq.neg_pow, one_pow] at hxa
    exact hx (by linarith)
  have ha : 2 ≤ |a| := by
    by_contra hn
    have hab : |a| < 2 := by omega
    have ht := abs_lt.mp hab
    omega
  have hqnp : ¬ q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hq1 | hqeq
    · exact hq.ne_one hq1
    · omega
  obtain ⟨N, hN0, hN⟩ := cassels_error_integral_nonzero p q hq hqnp a y
  have hsmall := cassels_scaled_error_small p q hp hq hp2 hq2 hqp
    x y a ha hxa h hlarge
  rw [← hN] at hsmall
  have hNZ : |N| < (1 : ℤ) := by exact_mod_cast hsmall
  have ht := abs_lt.mp hNZ
  exact hN0 (by omega)

lemma cassels_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  rcases lt_trichotomy q p with hqp | hqp | hpq
  · exact cassels_ordered_p_dvd_y p q hp hq hp2 hq2 hqp x y hx hy h
  · subst q
    exact (cassels_equal_exponents_false p hp hp2 x y hx hy h).elim
  · have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
      (hq.odd_of_ne_two hq2) x y h
    have hd := cassels_easy_q_dvd_x q p hq hp hq2 hp2 hpq
      (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
    simpa only [dvd_neg] using hd

lemma cassels_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) x y h
  have hd := cassels_p_dvd_y q p hq hp hq2 hp2
    (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
  simpa only [dvd_neg] using hd



end Catalan
end

/- Adapted from Catalan.Cassels.Factorization. -/

section
namespace Catalan

/-- The integer factorization interface following Cassels' two divisibilities. -/
lemma cassels_factorization (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    ∃ (a b : ℤ) (u v : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ 0 < u ∧ 0 < v ∧
      x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧ y = p * a * u ∧
      (x ^ p - 1) = (x - 1) * (p * u ^ q) ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧ x = q * b * v ∧
      (y ^ q + 1) = (y + 1) * (q * v ^ p) := by
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨b, v, hb, hv, hyb, hSq, hxb⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h
      (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h)
  have hs := cassels_solution_symm p q hop hoq x y h
  have hpd : (p : ℤ) ∣ -y := dvd_neg.mpr
    (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)
  obtain ⟨c, u, hc, hu, hxc, hSp, hyc⟩ :=
    cassels_partial_q_relations q p hq hp hq2 hp2 (-y) (-x)
      (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs hpd
  have hxa : x - 1 = (p : ℤ) ^ (q - 1) * (-c) ^ q := by
    rw [hoq.neg_pow]
    linear_combination -hxc
  have hya : y = (p : ℤ) * (-c) * u := by
    linear_combination -hyc
  have hSp' : casselsCyclo p x = (p : ℤ) * u ^ q := by
    simpa only [neg_neg] using hSp
  have hfactorq : y ^ q + 1 = (y + 1) * casselsCyclo q (-y) := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hoq.neg_pow] at hf
    linear_combination -hf
  refine ⟨-c, b, u, v, neg_ne_zero.mpr hc, hb, hu, hv, hxa, hya, ?_, hyb, hxb, ?_⟩
  · rw [int_pow_sub_one_factor, hSp']
  · rw [hfactorq, hSq]


end Catalan
end

/- Adapted from Catalan.Cassels.Hyyro. -/

section
namespace Catalan

/-- The factor relation and divisibility give a ≡ -1 mod r by Fermat. -/
lemma hyyro_factor_congruence (r : ℕ) (hr : r.Prime) (s z a : ℤ)
    (hz : (r : ℤ) ∣ z) (h : z - 1 = s ^ (r - 1) * a ^ r) :
    (r : ℤ) ∣ a + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hz0 : (z : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z r).mpr hz
  have he : -(1 : ZMod r) = (s : ZMod r) ^ (r - 1) * (a : ZMod r) ^ r := by
    have hh := congrArg (fun t : ℤ => (t : ZMod r)) h
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow, hz0, zero_sub] using hh
  have hs0 : (s : ZMod r) ≠ 0 := by
    intro hs
    rw [hs, zero_pow (by have := hr.one_lt; omega), zero_mul] at he
    exact one_ne_zero (neg_eq_zero.mp he)
  rw [ZMod.pow_card_sub_one_eq_one hs0, one_mul, ZMod.pow_card] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) r).mp
  rw [Int.cast_add, Int.cast_one, ← he, neg_add_cancel]

/-- An integer-power estimate used in the negative case. -/
lemma hyyro_two_pow_le_three (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℤ) ^ n ≤ 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      (2 : ℤ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      _ ≤ 3 ^ (n - 1) * 3 := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (n - 1)]
      _ = 3 ^ (n + 1 - 1) := by rw [← pow_succ]; congr 1; omega

/-- Exclude a = -1 in the negative case without taking real roots. -/
lemma hyyro_small_negative_impossible (p q : ℕ) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hop : Odd p) (hoq : Odd q) (x y b : ℤ)
    (hx : x < 0) (hy : y < 0) (hb : b < 0)
    (h : x ^ p = y ^ q + 1)
    (hx1 : 1 - x = (p : ℤ) ^ (q - 1))
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hbd : (p : ℤ) ∣ b - 1) : False := by
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hbp : (p : ℤ) - 1 ≤ -b := by
    have hd : (p : ℤ) ∣ 1 - b := by simpa only [neg_sub] using dvd_neg.mpr hbd
    have hh := Int.le_of_dvd (by omega : 0 < 1 - b) hd
    omega
  have hlow : (p : ℤ) ^ p ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
    calc
      (p : ℤ) ^ p ≤ (2 * ((p : ℤ) - 1)) ^ p :=
        pow_le_pow_left₀ (by omega) (by omega) _
      _ = (2 : ℤ) ^ p * ((p : ℤ) - 1) ^ p := mul_pow _ _ _
      _ ≤ (3 : ℤ) ^ (p - 1) * ((p : ℤ) - 1) ^ p := by
        exact mul_le_mul_of_nonneg_right (hyyro_two_pow_le_three p hp3)
          (pow_nonneg (by omega) _)
      _ ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by norm_num) hqZ _
        · exact pow_le_pow_left₀ (by omega) hbp _
        · exact pow_nonneg (by omega) _
        · positivity
  have hylarge : (p : ℤ) ^ p < -y := by
    rw [hop.neg_pow] at hlow
    have hprod : (q : ℤ) ^ (p - 1) * -(b ^ p) = -(y + 1) := by nlinarith [hyb]
    rw [hprod] at hlow
    omega
  have hpow : (-y) ^ q = (-x) ^ p + 1 := by
    rw [hoq.neg_pow, hop.neg_pow]
    omega
  have hyupper : (-y) ^ q < ((p : ℤ) ^ p) ^ q := by
    calc
      (-y) ^ q = (-x) ^ p + 1 := hpow
      _ ≤ (-x + 1) ^ p := by
        simpa only [one_pow] using pow_add_pow_le (by omega : 0 ≤ -x) (by norm_num : (0 : ℤ) ≤ 1) (by omega : p ≠ 0)
      _ = ((p : ℤ) ^ (q - 1)) ^ p := by congr 1; omega
      _ < ((p : ℤ) ^ p) ^ q := by
        rw [← pow_mul, ← pow_mul]
        apply pow_lt_pow_right₀ (by omega : (1 : ℤ) < p)
        have he : (q - 1) * p + p = p * q := by
          calc
            (q - 1) * p + p = ((q - 1) + 1) * p := by ring
            _ = p * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
        omega
  have hyupper' : -y < (p : ℤ) ^ p :=
    (pow_lt_pow_iff_left₀ (by omega) (by positivity) (by omega : q ≠ 0)).mp hyupper
  omega

/-- Hyyrö's bound, including the negative-integer case (Bilu 2005, Prop. 5.3). -/
lemma hyyro_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (p : ℤ) ^ (q - 1) * ((q : ℤ) - 1) ^ q + 1 ≤ |x| := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hpPow : 0 < (p : ℤ) ^ (q - 1) := pow_pos (by omega) _
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hxa, hya, _, hyb, hxb, _⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  have had : (q : ℤ) ∣ a + 1 := hyyro_factor_congruence q hq p x a
    (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h) hxa
  have hbd : (p : ℤ) ∣ b - 1 := by
    have hf : -y - 1 = (q : ℤ) ^ (p - 1) * (-b) ^ p := by
      rw [hop.neg_pow]
      linear_combination -hyb
    have hd := hyyro_factor_congruence p hp q (-y) (-b)
      (dvd_neg.mpr (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)) hf
    have he : -(-b + 1) = b - 1 := by ring
    simpa only [he] using dvd_neg.mpr hd
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have haneg : a < 0 := by
      apply hoq.pow_neg_iff.mp
      nlinarith
    have hyneg : y < 0 := by
      apply hoq.pow_neg_iff.mp
      have hxp : x ^ p < 0 := hop.pow_neg_iff.mpr hxneg
      omega
    have hbneg : b < 0 := by
      have hqv : 0 < (q : ℤ) * v := mul_pos (by omega) hv
      have he : x = ((q : ℤ) * v) * b := by nlinarith [hxb]
      nlinarith
    have hane : a ≠ -1 := by
      intro he
      have hx1 : 1 - x = (p : ℤ) ^ (q - 1) := by
        rw [he, hoq.neg_one_pow, mul_neg_one] at hxa
        omega
      exact hyyro_small_negative_impossible p q hp3 hq3 hop hoq x y b
        hxneg hyneg hbneg h hx1 hyb hbd
    have haq : (q : ℤ) + 1 ≤ -a := by
      have hd : (q : ℤ) ∣ -(a + 1) := dvd_neg.mpr had
      have hh := Int.le_of_dvd (by omega : 0 < -(a + 1)) hd
      omega
    have hgap : ((q : ℤ) - 1) ^ q + 1 ≤ (-a) ^ q := by
      have hh := pow_lt_pow_left₀ (by omega : (q : ℤ) - 1 < -a)
        (by omega : 0 ≤ (q : ℤ) - 1) hq.ne_zero
      omega
    have hpp : (2 : ℤ) ≤ (p : ℤ) ^ (q - 1) := by
      have hh := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p)
        (by omega : 1 ≤ q - 1)
      simp only [pow_one] at hh
      omega
    have hxa' : 1 - x = (p : ℤ) ^ (q - 1) * (-a) ^ q := by
      rw [hoq.neg_pow]
      linear_combination -hxa
    rw [abs_of_neg hxneg]
    nlinarith [mul_le_mul_of_nonneg_left hgap hpPow.le]
  · have hapos : 0 < a := by
      have hpow : 0 ≤ a ^ q := by nlinarith
      have ha0 : 0 ≤ a := by
        by_contra hn
        have hh := hoq.pow_neg_iff.mpr (show a < 0 by omega)
        omega
      omega
    have haq : (q : ℤ) - 1 ≤ a := by
      have hh := Int.le_of_dvd (by omega : 0 < a + 1) had
      omega
    have hpow := pow_le_pow_left₀ (by omega : 0 ≤ (q : ℤ) - 1) haq q
    rw [abs_of_pos hxpos]
    nlinarith [mul_le_mul_of_nonneg_left hpow hpPow.le]

end Catalan
end

/- Adapted from Catalan.CaseTwo.HyyroCorollaryInputs. -/

section
namespace Catalan

lemma hyyro_implies_h9
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p < q) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (8 : ℝ) * ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤ (|x| : ℝ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 : 5 ≤ q := by
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hH : (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q + 1 ≤ (|x| : ℝ) := by
    exact_mod_cast hyyro_bound p q hp hq hp2 hq2 x y hx hy h
  have hP : (8 : ℝ) ≤ (p : ℝ) ^ (q - 1) := by
    calc
      (8 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      _ ≤ (p : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQ : ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤ ((q : ℝ) - 1) ^ q :=
    pow_le_pow_left₀ (by positivity) (by linarith) q
  calc
    (8 : ℝ) * ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤
        (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q :=
      mul_le_mul hP hQ (by positivity) (by positivity)
    _ ≤ (|x| : ℝ) := by linarith

lemma cassels_x_mod_one
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    x ≡ 1 [ZMOD (p : ℤ)] := by
  have instPrimeModulus : Fact p.Prime := ⟨hp⟩
  have hy0 : (y : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr
      (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)
  have hmod := congrArg (fun n : ℤ => (n : ZMod p)) h
  have hx1 : (x : ZMod p) = 1 := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_one, hy0,
      zero_pow hq.ne_zero, zero_add, ZMod.pow_card] using hmod
  exact (ZMod.intCast_eq_intCast_iff x 1 p).mp (by simpa using hx1)


end Catalan
end

/- Adapted from Catalan.Wieferich.Defs. -/

section
open scoped BigOperators ComplexConjugate
open NumberField
noncomputable section
namespace Catalan.A1e

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

/-- The minus operator `(1-iota)T`; Bilu, Proposition 3.1.1. -/
def minusPart (T : R p K) : R p K :=
  (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) * T

/-- The single test exponent `(1-iota)Theta_2`; Bilu, p. 6.
The inverses in the frozen definition of `ThetaS` are retained. -/
noncomputable def testTheta : R p K := minusPart p K (ΘS p K 2)

/-- Cassels' lambda as a field unit: `(x-zeta)/(1-zeta)`.
Bilu, Section 3.1, immediately before equation (10). -/
noncomputable def lambdaUnit (x : ℤ) (hp2 : p ≠ 2) : Kˣ :=
  xmζ p K x hp2 /
    Units.mk0 (1 - ζ p K) (by
      simpa only [Int.cast_one] using
        (x_sub_ζ_ne_zero p K (1 : ℤ) hp2))

/-- The integral primitive root; no new mathematical normalization. -/
noncomputable def zetaInteger : 𝓞 K := (ζ_spec p K).toInteger

/-- The integral basis vector `sigma_a^{-1}(zeta^{-1})`, written with
`zeta^(p-1)` so the definition uses no inverse in the integer ring. -/
noncomputable def inverseConjugate (a : (ZMod p)ˣ) : 𝓞 K :=
  RingOfIntegers.mapRingHom
    ((σ p K a)⁻¹).toRingEquiv.toRingHom
    ((zetaInteger p K) ^ (p - 1))

/-- Nonnegative coefficient lift (F1), introduced here:
`m_a=q^2-1` for `2a<p`, and `m_a=1` for `2a>p`.
It is congruent modulo q^2 to the coefficient of `testTheta`. -/
def liftCoefficient (q : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  if 2 * (a : ZMod p).val < p then q ^ 2 - 1 else 1

/-- Integral version of the normalized group-ring power (F2):
`A=prod_a (1-x*sigma_a^{-1}(zeta^{-1}))^m_a`.
This replaces semilocal denominators in Bilu's first-order expansion. -/
noncomputable def liftProduct (q : ℕ) (x : ℤ) : 𝓞 K :=
  ∏ a : (ZMod p)ˣ,
    (1 - (x : 𝓞 K) * inverseConjugate p K a) ^ liftCoefficient p q a

/-- The first-order coefficient (F3):
`L=sum_a m_a*sigma_a^{-1}(zeta^{-1})`. -/
noncomputable def liftLinear (q : ℕ) : 𝓞 K :=
  ∑ a : (ZMod p)ˣ,
    (liftCoefficient p q a : 𝓞 K) * inverseConjugate p K a

lemma theta_two_mem : ΘS p K 2 ∈ stickSpan p K := by
  exact Submodule.subset_span (Or.inl ⟨2, rfl⟩)


end Cyclotomic
end Catalan.A1e
end
end

/- Adapted from Catalan.Wieferich.Coefficient. -/

section
noncomputable section
open scoped BigOperators
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma testTheta_coefficient (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    (testTheta p K).coeff ((σ p K a)⁻¹) =
      if 2 * (a : ZMod p).val < p then -1 else 1
 := by
  classical
  have hinj (b c : (ZMod p)ˣ) : (σ p K b)⁻¹ = (σ p K c)⁻¹ ↔ b = c := by
    rw [inv_inj]
    exact (σ_bijective p K).injective.eq_iff
  have hcoeff (b : (ZMod p)ˣ) :
      (ΘS p K 2).coeff ((σ p K b)⁻¹) = (((b : ZMod p).val * 2 / p : ℕ) : ℤ) := by
    simp [ΘS, Finsupp.single_apply, hinj]
  have hindex : (ι p K)⁻¹ * (σ p K a)⁻¹ = (σ p K (-a))⁻¹ := by
    rw [ι, ← mul_inv_rev, ← σ_mul, mul_neg_one]
  rw [testTheta, minusPart, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_single_one_mul, one_mul,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, hindex, hcoeff, hcoeff]
  have hapos : 0 < (a : ZMod p).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have halt : (a : ZMod p).val < p := ZMod.val_lt _
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp2
  have hmid : 2 * (a : ZMod p).val ≠ p := by omega
  have hneg : ((-a : (ZMod p)ˣ) : ZMod p).val = p - (a : ZMod p).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  split_ifs with h
  · have h0 : (a : ZMod p).val * 2 / p = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : (p - (a : ZMod p).val) * 2 / p = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [h0, h1, Nat.cast_zero, Nat.cast_one, zero_sub]
  · have h1 : (a : ZMod p).val * 2 / p = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have h0 : (p - (a : ZMod p).val) * 2 / p = 0 := Nat.div_eq_of_lt (by omega)
    simp only [h0, h1, Nat.cast_zero, Nat.cast_one, sub_zero]

end Catalan.A1e
end
end

/- Adapted from Catalan.Cyclotomic.GroupRingMul. -/

section
/-! Multiplicativity of weight and submultiplicativity of coefficient size. -/
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]
local instance : Fintype (G p K) := Fintype.ofFinite _

lemma weight_single (τ : G p K) (m : ℤ) :
    weight p K (MonoidAlgebra.single τ m) = m := by
  exact Finsupp.sum_single_index rfl

lemma size_single (τ : G p K) (m : ℤ) :
    size p K (MonoidAlgebra.single τ m) = |m| := by
  exact Finsupp.sum_single_index abs_zero

lemma weight_mul (A B : R p K) :
    weight p K (A * B) = weight p K A * weight p K B := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · rw [zero_mul, weight_zero, zero_mul]
  · intro A A' hA hA'
    rw [add_mul, weight_add, hA, hA', weight_add, add_mul]
  · intro τ m
    refine MonoidAlgebra.induction_linear B ?_ ?_ ?_
    · rw [mul_zero, weight_zero, mul_zero]
    · intro B B' hB hB'
      rw [mul_add, weight_add, hB, hB', weight_add, mul_add]
    · intro υ n
      rw [MonoidAlgebra.single_mul_single, weight_single, weight_single, weight_single]

lemma size_mul_le (A B : R p K) :
    size p K (A * B) ≤ size p K A * size p K B := by
  classical
  have hcoeff (g : G p K) : (A * B).coeff g =
      ∑ h : G p K, A.coeff h * B.coeff (h⁻¹ * g) := by
    rw [MonoidAlgebra.coeff_mul_apply_left]
    exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)
  have hperm (h : G p K) :
      (∑ g : G p K, |B.coeff (h⁻¹ * g)|) = ∑ g : G p K, |B.coeff g| :=
    Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g => |B.coeff g|)
  rw [size_eq_sum, size_eq_sum, size_eq_sum]
  simp_rw [hcoeff]
  calc
    (∑ g : G p K, |∑ h : G p K, A.coeff h * B.coeff (h⁻¹ * g)|) ≤
        ∑ g : G p K, ∑ h : G p K, |A.coeff h| * |B.coeff (h⁻¹ * g)| := by
      apply Finset.sum_le_sum
      intro g _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun h : G p K => A.coeff h * B.coeff (h⁻¹ * g)) Finset.univ
    _ = ∑ h : G p K, |A.coeff h| * (∑ g : G p K, |B.coeff (h⁻¹ * g)|) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (∑ h : G p K, |A.coeff h|) * ∑ g : G p K, |B.coeff g| := by
      simp_rw [hperm]
      rw [Finset.sum_mul]

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.MinusDefs. -/

section
noncomputable section
open scoped BigOperators IsMulCommutative
open NumberField
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

noncomputable def θminus (k : ℕ) : R p K :=
  (ΘS p K (k + 1) - ΘS p K k) * (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1)

lemma ΘS_coeff (k : ℕ) (a : (ZMod p)ˣ) :
    (ΘS p K k).coeff ((σ p K a)⁻¹) = (((a : ZMod p).val * k / p : ℕ) : ℤ) := by
  classical
  have hinj (b c : (ZMod p)ˣ) : (σ p K b)⁻¹ = (σ p K c)⁻¹ ↔ b = c := by
    rw [inv_inj]
    exact (σ_bijective p K).injective.eq_iff
  simp [ΘS, Finsupp.single_apply, hinj]

lemma θminus_coeff (k : ℕ) (a : (ZMod p)ˣ) :
    (θminus p K k).coeff ((σ p K a)⁻¹) =
      ((((a : ZMod p).val * (k + 1) / p : ℕ) : ℤ) -
        (((a : ZMod p).val * k / p : ℕ) : ℤ)) -
      (((((-a : (ZMod p)ˣ) : ZMod p).val * (k + 1) / p : ℕ) : ℤ) -
        ((((-a : (ZMod p)ˣ) : ZMod p).val * k / p : ℕ) : ℤ)) := by
  have hi : (σ p K a)⁻¹ * (ι p K)⁻¹ = (σ p K (-a))⁻¹ := by
    rw [ι, ← mul_inv_rev, ← σ_mul, neg_one_mul]
  simp only [θminus, mul_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one, hi, ΘS_coeff]

lemma θminus_eq_minusPart (k : ℕ) :
    θminus p K k = A1e.minusPart p K (ΘS p K (k + 1) - ΘS p K k) := by
  have instGalComm : IsMulCommutative (G p K) :=
    IsCyclotomicExtension.isMulCommutative {p} ℚ K
  exact mul_comm _ _

lemma θminus_weight (k : ℕ) : weight p K (θminus p K k) = 0 := by
  simp only [θminus, weight_mul, weight_sub, weight_single, sub_self, mul_zero]

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.MinusSmall. -/

section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private lemma minus_basis_coeff (a : (ZMod p)ˣ) :
    (MonoidAlgebra.single 1 (1 : ℤ) - MonoidAlgebra.single (ι p K) 1).coeff ((σ p K a)⁻¹) =
      (if (a : ZMod p).val = 1 then 1 else 0) -
      (if (a : ZMod p).val = p - 1 then 1 else 0) := by
  classical
  let pNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hσone : σ p K 1 = 1 := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_one
  have hσinv : (σ p K a)⁻¹ = σ p K a⁻¹ :=
    ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_inv a).symm
  have hvalOne : a = 1 ↔ (a : ZMod p).val = 1 := by
    constructor
    · rintro rfl
      exact ZMod.val_one'' (Fact.out : p.Prime).ne_one
    · intro h
      exact Units.ext ((ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h)
  have hmOne : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    change (-1 : ZMod p).val = p - 1
    rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  have hvalNeg : a = -1 ↔ (a : ZMod p).val = p - 1 := by
    constructor
    · rintro rfl
      exact hmOne
    · intro h
      apply Units.ext
      exact ZMod.val_injective p (h.trans hmOne.symm)
  have hone : (1 : G p K) = (σ p K a)⁻¹ ↔ (a : ZMod p).val = 1 := by
    rw [hσinv, ← hσone, (σ_bijective p K).injective.eq_iff]
    simpa only [eq_comm, inv_eq_one] using hvalOne
  have hneg : ι p K = (σ p K a)⁻¹ ↔ (a : ZMod p).val = p - 1 := by
    rw [ι, hσinv, (σ_bijective p K).injective.eq_iff]
    have he : (-1 : (ZMod p)ˣ) = a⁻¹ ↔ a = -1 := by
      constructor
      · intro h
        have hh := congrArg Inv.inv h
        simpa using hh.symm
      · rintro rfl
        simp
    exact he.trans hvalNeg
  simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, hone, hneg]

lemma θminus_small_three (hp3 : p = 3) :
    θminus p K 1 = -(MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 3 K).surjective g⁻¹
  have hg : g = (σ 3 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [θminus_coeff, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, minus_basis_coeff]
  have hpos : 0 < (a : ZMod 3).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 3).val < 3 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 3)ˣ) : ZMod 3).val = 3 - (a : ZMod 3).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 3).val <;> norm_num

lemma θminus_small_five (hp5 : p = 5) :
    θminus p K 1 + θminus p K 2 =
      (-2 : ℤ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 5 K).surjective g⁻¹
  have hg : g = (σ 5 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, θminus_coeff,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, minus_basis_coeff, smul_eq_mul]
  have hpos : 0 < (a : ZMod 5).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 5).val < 5 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 5)ˣ) : ZMod 5).val = 5 - (a : ZMod 5).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 5).val <;> norm_num

lemma θminus_small_seven (hp7 : p = 7) :
    θminus p K 2 + θminus p K 3 =
      (-2 : ℤ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) := by
  subst p
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  obtain ⟨a, ha⟩ := (σ_bijective 7 K).surjective g⁻¹
  have hg : g = (σ 7 K a)⁻¹ := by rw [ha]; simp
  rw [hg]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, θminus_coeff,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, minus_basis_coeff, smul_eq_mul]
  have hpos : 0 < (a : ZMod 7).val := ZMod.val_pos.mpr (Units.ne_zero a)
  have hlt : (a : ZMod 7).val < 7 := ZMod.val_lt _
  have hneg : ((-a : (ZMod 7)ˣ) : ZMod 7).val = 7 - (a : ZMod 7).val := by
    rw [Units.val_neg, ZMod.neg_val, if_neg (Units.ne_zero a)]
  rw [hneg]
  interval_cases hval : (a : ZMod 7).val <;> norm_num

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.MinusElement. -/

section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma minus_element_ne_zero (hp2 : p ≠ 2) :
    (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1 : R p K) ≠ 0 := by
  have hs1 : σ p K 1 = 1 := by
    unfold σ
    exact map_one _
  have hiota_ne : ι p K ≠ 1 := by
    intro hi
    have hsig : σ p K (-1 : (ZMod p)ˣ) = σ p K 1 := by
      simpa only [ι, hi, hs1]
    have hunit : (-1 : (ZMod p)ˣ) = 1 := (σ_bijective p K).1 hsig
    have hzmod : (-1 : ZMod p) = 1 :=
      congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hunit
    have htwozero : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = (-1 : ZMod p) + 1 := by rw [hzmod]
        _ = 0 := by ring
    have hpdiv : p ∣ (2 : ℕ) := by
      have htwozero' : ((2 : ℤ) : ZMod p) = 0 := by simpa using htwozero
      exact Int.natCast_dvd_natCast.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp htwozero')
    rcases (Nat.dvd_prime Nat.prime_two).mp hpdiv with hpone | hptwo
    · exact (Fact.out : p.Prime).ne_one hpone
    · exact hp2 hptwo
  intro he
  have hc := congrArg (fun T : R p K => T.coeff (1 : G p K)) he
  simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single] at hc
  change (fun₀ | (1 : G p K) => (1 : ℤ)) (1 : G p K) -
      (fun₀ | ι p K => (1 : ℤ)) (1 : G p K) = 0 at hc
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hiota_ne)] at hc
  norm_num at hc

lemma minus_element_size (hp2 : p ≠ 2) :
    size p K (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) = 2 := by
  let E : R p K := MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1
  have hne : E ≠ 0 := by
    dsimp [E]
    exact minus_element_ne_zero p K hp2
  have hweight : weight p K E = 0 := by
    dsimp [E]
    rw [weight_sub, weight_single, weight_single]
    norm_num
  have hle : size p K E ≤ 2 := by
    have hs := size_sub_le p K (MonoidAlgebra.single 1 1)
      (MonoidAlgebra.single (ι p K) 1)
    rw [size_single, size_single] at hs
    norm_num at hs ⊢
    exact hs
  have hge : 2 ≤ size p K E := by
    by_contra hlt
    have hlt' : (size p K E : ℝ) < 2 := by exact_mod_cast (show size p K E < 2 by omega)
    have hz := aug_size_lt_two p K E hweight hlt'
    exact hne hz
  have hEq : size p K E = 2 := by omega
  exact hEq

end Catalan
end
end

/- Adapted from Catalan.Wieferich.Core. -/

section
open scoped BigOperators ComplexConjugate
open NumberField

namespace Catalan.A1e

/-- The symmetry used in Bilu, equation (2) and the discussion following it. -/
lemma symmetry (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  rw [hq.neg_pow, hp.neg_pow]
  linarith

/-- Candidate for Mathlib upstream: exact first-order binomial expansion,
with an unspecified but integral quadratic remainder. -/
lemma one_add_pow_remainder {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    ∃ r : A, (1 + a) ^ n = 1 + (n : A) * a + a ^ 2 * r := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨(n : A) + r + a * r, ?_⟩
      rw [pow_succ, hr, Nat.cast_succ]
      ring

/-- Candidate for Mathlib upstream: `(1 + q*t)^q = 1 mod q^2`,
valid in any commutative ring and for every natural `q`. -/
lemma one_add_mul_pow_dvd {A : Type*} [CommRing A] (q : ℕ) (t : A) :
    (q : A) ^ 2 ∣ (1 + (q : A) * t) ^ q - 1 := by
  obtain ⟨r, hr⟩ := one_add_pow_remainder ((q : A) * t) q
  refine ⟨t + t ^ 2 * r, ?_⟩
  rw [hr]
  ring

/-- Candidate for Mathlib upstream: a natural power expanded to first order
in `t`, with the exact sign convention `1 - t*z`. -/
lemma one_sub_pow_remainder {A : Type*} [CommRing A]
    (t z : A) (n : ℕ) :
    ∃ r : A, (1 - t * z) ^ n = 1 - t * ((n : A) * z) + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := one_add_pow_remainder (-t * z) n
  refine ⟨z ^ 2 * r, ?_⟩
  calc
    (1 - t * z) ^ n = (1 + (-t * z)) ^ n := by congr 1; ring
    _ = 1 + (n : A) * (-t * z) + (-t * z) ^ 2 * r := hr
    _ = 1 - t * ((n : A) * z) + t ^ 2 * (z ^ 2 * r) := by ring

/-- Candidate for Mathlib upstream: finite-product first-order expansion.
No positivity, convergence, completion, or analytic estimate is involved. -/
lemma prod_one_sub_remainder {A I : Type*} [CommRing A]
    (s : Finset I) (t : A) (z : I → A) (m : I → ℕ) :
    ∃ r : A, (∏ i ∈ s, (1 - t * z i) ^ m i) =
      1 - t * (∑ i ∈ s, (m i : A) * z i) + t ^ 2 * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, sub_zero, add_zero]
  | @insert i s hi ih =>
      obtain ⟨r, hr⟩ := one_sub_pow_remainder t (z i) (m i)
      obtain ⟨r', hr'⟩ := ih
      let c : A := (m i : A) * z i
      let L : A := ∑ j ∈ s, (m j : A) * z j
      refine ⟨c * L + r + r' - t * (c * r' + r * L) + t ^ 2 * r * r', ?_⟩
      rw [Finset.prod_insert hi, Finset.sum_insert hi, hr, hr']
      dsimp only [c, L]
      ring

/-- A lift of Frobenius by an automorphism implies the required primary
property. This isolates the entire local argument as elementary ring algebra. -/
lemma primary_of_frobenius_lift {A : Type*} [CommRing A]
    (q : ℕ) (F : A ≃+* A)
    (hF : ∀ a : A, (q : A) ∣ a ^ q - F a)
    (b : A) (hb : (q : A) ∣ b ^ q - 1) :
    (q : A) ^ 2 ∣ b ^ q - 1 := by
  have hd : (q : A) ∣ F b - 1 := by
    convert dvd_sub hb (hF b) using 1
    ring
  obtain ⟨c, hc⟩ := hd
  have he : b - 1 = (q : A) * F.symm c := by
    have hh := congrArg F.symm hc
    simpa only [map_sub, map_one, map_mul, map_natCast,
      RingEquiv.symm_apply_apply] using hh
  have he' : b = 1 + (q : A) * F.symm c := by
    linear_combination he
  rw [he']
  exact one_add_mul_pow_dvd q (F.symm c)

/-- An algebraic-integer q-th power whose root lies in the field has an
algebraic-integer root. Uses the verified `IsIntegral.of_pow`. -/
lemma integral_qth_root {K : Type*} [Field K] [NumberField K]
    (q : ℕ) (hq : 0 < q) (A : 𝓞 K) (b : K) (hb : b ^ q = (A : K)) :
    ∃ B : 𝓞 K, B ^ q = A := by
  have hi : IsIntegral ℤ b := IsIntegral.of_pow hq (by
    rw [hb]
    exact A.isIntegral_coe)
  let B : 𝓞 K := ⟨b, hi⟩
  refine ⟨B, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact hb

/-- Kronecker's theorem applied to a quotient of two global units related by
complex conjugation under every embedding. This is the part of Kummer's
unit lemma that the double Wieferich proof actually needs. -/
lemma kronecker_unit_pair {K : Type*} [Field K] [NumberField K]
    (u v : (𝓞 K)ˣ)
    (hconj : ∀ φ : K →+* ℂ, φ (v : K) = conj (φ (u : K))) :
    ∃ n : ℕ, 0 < n ∧ ((u : K) / (v : K)) ^ n = 1 := by
  let w : (𝓞 K)ˣ := u / v
  have hw : ((w : 𝓞 K) : K) = (u : K) / (v : K) := by
    change (w : K) = (u : K) / (v : K)
    dsimp only [w]
    calc
      ((u / v : (𝓞 K)ˣ) : K) = ((u * v ^ (-1 : ℤ) : (𝓞 K)ˣ) : K) := by
        simp only [zpow_neg_one, div_eq_mul_inv]
      _ = (u : K) * (v : K) ^ (-1 : ℤ) := by
        rw [NumberField.Units.coe_mul, NumberField.Units.coe_zpow]
      _ = (u : K) / (v : K) := by
        simp only [zpow_neg_one, div_eq_mul_inv]
  have hi : IsIntegral ℤ ((u : K) / (v : K)) :=
    hw ▸ (w : 𝓞 K).isIntegral_coe
  have hn : ∀ φ : K →+* ℂ, ‖φ ((u : K) / (v : K))‖ = 1 := by
    intro φ
    have hu : φ (u : K) ≠ 0 := by
      intro hzero
      apply NumberField.Units.coe_ne_zero u
      apply φ.injective
      simpa only [map_zero] using hzero
    rw [map_div₀, hconj φ, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hu)]
  obtain ⟨n, hn0, he⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hi hn
  exact ⟨n, hn0, he⟩

/-- Candidate for Mathlib upstream: extracting a q-th root from torsion,
with an explicit Bezout identity. -/
lemma qth_root_of_bezout {M : Type*} [CommGroup M]
    (z : M) (N q : ℕ) (r s : ℤ)
    (hN : z ^ N = 1) (hbez : r * (q : ℤ) + s * (N : ℤ) = 1) :
    ∃ w : M, w ^ q = z := by
  have hNz : z ^ (N : ℤ) = 1 := by
    simpa only [zpow_natCast] using hN
  have hh : z ^ (r * (q : ℤ) + s * (N : ℤ)) = z := by
    rw [hbez, zpow_one]
  rw [zpow_add, mul_comm s (N : ℤ),
    zpow_mul z r (q : ℤ), zpow_mul z (N : ℤ) s,
    hNz, one_zpow, mul_one] at hh
  refine ⟨z ^ r, ?_⟩
  simpa only [zpow_natCast] using hh

/-- Candidate for Mathlib upstream: the q-power map is surjective on the
N-torsion whenever q and N are coprime. -/
lemma qth_root_of_coprime {M : Type*} [CommGroup M]
    (z : M) (N q : ℕ) (hN : z ^ N = 1) (hc : Nat.Coprime q N) :
    ∃ w : M, w ^ q = z := by
  apply qth_root_of_bezout z N q (Nat.gcdA q N) (Nat.gcdB q N) hN
  have hg := Nat.gcd_eq_gcd_ab q N
  rw [hc.gcd_eq_one] at hg
  norm_num only [Nat.cast_one] at hg
  nlinarith [hg]


end Catalan.A1e
end

/- Adapted from Catalan.Wieferich.Action. -/

section
noncomputable section
open NumberField
open scoped BigOperators
namespace Catalan.A1e
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma upow_base_div (a b : Kˣ) (T : R p K) :
    upow p K (a / b) T = upow p K a T / upow p K b T := by
  simp only [upow_fintype, map_div, div_zpow, Finset.prod_div_distrib]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma actUnit_one (a : Kˣ) : actUnit p K 1 a = a := by
  apply Units.ext
  rfl

omit hp in
lemma upow_actUnit_commute (a : Kˣ) (T : R p K) (τ : G p K) :
    upow p K (actUnit p K τ a) T = actUnit p K τ (upow p K a T) := by
  classical
  have instGalComm : IsMulCommutative (G p K) :=
    IsCyclotomicExtension.isMulCommutative {p} ℚ K
  simp only [upow_fintype, map_prod, map_zpow]
  apply Finset.prod_congr rfl
  intro σ _
  rw [← actUnit_mul, ← actUnit_mul, mul_comm' σ τ]

lemma upow_minusPart_eq (a : Kˣ) (T : R p K) :
    upow p K a (minusPart p K T) =
      upow p K a T / actUnit p K (ι p K) (upow p K a T) := by
  rw [minusPart, sub_mul, sub_eq_add_neg, upow_add, upow_neg,
    upow_mul_single, upow_mul_single, actUnit_one, div_eq_mul_inv]

lemma upow_minusPart_base (a : Kˣ) (T : R p K) :
    upow p K a (minusPart p K T) = upow p K (a / actUnit p K (ι p K) a) T := by
  rw [upow_minusPart_eq, upow_base_div, upow_actUnit_commute]

omit hp [IsCyclotomicExtension {p} ℚ K] in
lemma upow_pow_eq_one (a : Kˣ) (T : R p K) (n : ℕ) (ha : a ^ n = 1) :
    upow p K a T ^ n = 1 := by
  rw [← upow_pow, ha, upow_base_one]

lemma iota_apply_zeta : ι p K (ζ p K) = (ζ p K)⁻¹ := by
  rw [ι, σ_apply_ζ]
  have hn : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    change (-1 : ZMod p).val = p - 1
    rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one'' hp.out.ne_one]
  rw [hn]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, (ζ_spec p K).pow_eq_one]

lemma minus_root_quotient (d : Kˣ) (hd : (d : K) = 1 - ζ p K) :
    ((d / actUnit p K (ι p K) d : Kˣ) : K) = -ζ p K := by
  simp only [Units.val_div_eq_div_val]
  change (d : K) / ι p K (d : K) = _
  rw [hd, map_sub, map_one, iota_apply_zeta]
  have hz0 : ζ p K ≠ 0 := (ζ_spec p K).ne_zero hp.out.ne_zero
  have hden : 1 - (ζ p K)⁻¹ ≠ 0 := by
    intro h
    have hi : (ζ p K)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact (ζ_spec p K).ne_one hp.out.one_lt (inv_eq_one.mp hi)
  apply (div_eq_iff hden).mpr
  field_simp
  ring

end Catalan.A1e
end
end

/- Adapted from Catalan.Wieferich.Conjugation. -/

section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma iota_on_embeddings (hp2 : p ≠ 2) (φ : K →+* ℂ) (a : K) :
    φ (ι p K a) = conj (φ a) := by
  have hpgt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  have hiota : ι p K (ζ p K) = (ζ p K)⁻¹ := by
    rw [ι, σ_apply_ζ]
    have hn : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
      change (-1 : ZMod p).val = p - 1
      rw [ZMod.neg_val, if_neg one_ne_zero,
        ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    rw [hn]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p),
      (ζ_spec p K).pow_eq_one]
  let f : K →ₐ[ℚ] ℂ := φ.toRatAlgHom.comp (ι p K).toAlgHom
  let g : K →ₐ[ℚ] ℂ :=
    (Complex.conjAe.toRingEquiv.toRingHom.comp φ).toRatAlgHom
  have hfg : f = g := by
    apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    dsimp [f, g]
    rw [hiota]
    rw [map_inv₀]
    have hpow : (φ (ζ p K)) ^ p = 1 := by
      rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow
      (Fact.out : p.Prime).ne_zero)]
  have hfg_a := congrArg (fun h : K →ₐ[ℚ] ℂ => h a) hfg
  exact hfg_a

lemma torsion_order_bound (hp2 : p ≠ 2) (t : Kˣ)
    (ht : ∃ n : ℕ, 0 < n ∧ t ^ n = 1) : t ^ (2 * p) = 1 := by
  have hpgt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  have ht' : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ht
  have htK : IsOfFinOrder (t : K) := Units.isOfFinOrder_val.mpr ht'
  have hord : orderOf (t : K) ≠ 0 := orderOf_ne_zero_iff.mpr htK
  have hdiv : orderOf (t : K) ∣ 2 * p := by
    exact (IsPrimitiveRoot.orderOf (t : K)).dvd_of_isCyclotomicExtension p hord
  apply Units.ext
  exact (orderOf_dvd_iff_pow_eq_one.mp hdiv)

end Catalan.A1e
end
end

/- Adapted from Catalan.IdealAction.Composition. -/

section
/-! Compatibility of the fractional-ideal action with multiplication of automorphisms. -/
open NumberField
open scoped nonZeroDivisors
noncomputable section
namespace Catalan
variable (K : Type*) [Field K] [NumberField K]

lemma integerAut_mul (s t : K ≃ₐ[ℚ] K) :
    (integerAut K (s * t)).toRingHom =
      (integerAut K s).toRingHom.comp (integerAut K t).toRingHom := by
  ext x
  rfl

lemma fractionalAut_mul (s t : K ≃ₐ[ℚ] K) :
    fractionalAut K (s * t) = (fractionalAut K s).comp (fractionalAut K t) := by
  unfold fractionalAut
  rw [FractionalIdeal.extendedHom'_comp]
  congr 1

lemma idealAct_comp (s t : K ≃ₐ[ℚ] K) (J : FracIdealUnit K) :
    idealAct K (s * t) J = idealAct K s (idealAct K t J) := by
  apply Units.ext
  change fractionalAut K (s * t) (J : FracIdeal K) =
    fractionalAut K s (fractionalAut K t (J : FracIdeal K))
  rw [fractionalAut_mul]
  rfl

variable (p : ℕ)
lemma ipow_mul_single_int (J : FracIdealUnit K) (s : G p K) (m : ℤ) (Θ : R p K) :
    ipow p K J (MonoidAlgebra.single s m * Θ) =
      (idealAct K s (ipow p K J Θ)) ^ m := by
  refine MonoidAlgebra.induction_linear Θ ?_ ?_ ?_
  · simp only [mul_zero, ipow_zero, map_one, one_zpow]
  · intro Θ Ψ hΘ hΨ
    rw [mul_add, ipow_add, hΘ, hΨ, ipow_add, map_mul, mul_zpow]
  · intro t n
    rw [MonoidAlgebra.single_mul_single, ipow_single, ipow_single, map_zpow,
      ← idealAct_comp, mul_comm m n, zpow_mul]

lemma ipow_mul_single (J : FracIdealUnit K) (s : G p K) (Θ : R p K) :
    ipow p K J (MonoidAlgebra.single s 1 * Θ) = idealAct K s (ipow p K J Θ) := by
  simpa only [zpow_one] using ipow_mul_single_int K p J s 1 Θ

lemma ipow_exponent_mul (J : FracIdealUnit K) (A Θ : R p K) :
    ipow p K J (A * Θ) = ipow p K (ipow p K J Θ) A := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · simp only [zero_mul, ipow_zero]
  · intro A B hA hB
    rw [add_mul, ipow_add, hA, hB, ipow_add]
  · intro s m
    rw [ipow_mul_single_int, ipow_single]

lemma ipow_neg (J : FracIdealUnit K) (Θ : R p K) :
    ipow p K J (-Θ) = (ipow p K J Θ)⁻¹ :=
  (ipowAddHom p K J).map_neg Θ

lemma ipow_sub (J : FracIdealUnit K) (A Θ : R p K) :
    ipow p K J (A - Θ) = ipow p K J A / ipow p K J Θ := by
  rw [sub_eq_add_neg, ipow_add, ipow_neg, div_eq_mul_inv]

end Catalan
end
end

/- Adapted from Catalan.FactorBridge. -/

section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators nonZeroDivisors Pointwise

/-- `pθ` 的理想幂展开成共轭理想幂之积。 -/
lemma ipow_pθ_eq_prod (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (J : FracIdealUnit K) :
    ipow p K J (pθ p K)
      = ∏ a : (ZMod p)ˣ, (idealAct K (σ p K a)⁻¹ J) ^ (((a : ZMod p).val : ℕ) : ℤ) := by
  simpa only [pθ, ipow_single] using
    (ipow_sum p K (Finset.univ : Finset (ZMod p)ˣ) J
      (fun a => MonoidAlgebra.single (σ p K a)⁻¹
        (((a : ZMod p).val : ℕ) : ℤ)))

/-- 整理想的有限幂积搬到分式理想单位群。 -/
lemma idealUnit_eq_prod_pow {K : Type*} [Field K] [NumberField K]
    {iota : Type*} (s : Finset iota) (Q : iota → Ideal (𝓞 K)) (e : iota → ℕ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hIeq : I = ∏ i ∈ s, Q i ^ e i)
    (J : iota → FracIdealUnit K)
    (hJ : ∀ i ∈ s, ((J i : FracIdeal K)) = ((Q i : Ideal (𝓞 K)) : FracIdeal K)) :
    idealUnit K I hI = ∏ i ∈ s, (J i) ^ e i := by
  apply Units.ext
  rw [coe_idealUnit, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]
  rw [hIeq]
  change (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) (∏ i ∈ s, Q i ^ e i) =
    ∏ i ∈ s, (J i : FracIdeal K) ^ e i
  rw [map_prod]
  simp only [map_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun A : FracIdeal K => A ^ e i) (hJ i hi).symm

/-- 整元素的主理想就是 `principalIdeal`。 -/
lemma idealUnit_span_eq_principalIdeal {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hspan : Ideal.span {γ} ≠ ⊥) :
    idealUnit K (Ideal.span {γ}) hspan = principalIdeal K u := by
  apply Units.ext
  rw [coe_idealUnit, coe_toPrincipalIdeal,
    FractionalIdeal.coeIdeal_span_singleton, hu]

end Catalan
end
end

/- Adapted from Catalan.Cassels.LambdaIdeal. -/

section
open NumberField
noncomputable section
namespace Catalan

/-- If p divides x−1, the normalized cyclotomic factor is integral and coprime to p. -/
lemma lambda_integral_coprime_of_prime_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ℤ) (hpx : (p : ℤ) ∣ x - 1)
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] [Fact p.Prime] :
    ∃ l : 𝓞 K, (l : K) = ((x : K) - ζ p K) / (1 - ζ p K) ∧
      IsCoprime (p : 𝓞 K) l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let η : 𝓞 K := (ζ_spec p K).toInteger
  let π : 𝓞 K := η - 1
  have hπ : Prime π := (ζ_spec p K).zeta_sub_one_prime'
  have hass : Associated (π ^ (p - 1)) (p : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (ζ_spec p K)
  have hπsq : π ^ 2 ∣ (p : 𝓞 K) :=
    (pow_dvd_pow π (by have := hp.two_le; omega)).trans hass.dvd
  have hpx' : (p : 𝓞 K) ∣ (x : 𝓞 K) - 1 := by
    simpa using (map_dvd (Int.castRingHom (𝓞 K)) hpx)
  obtain ⟨t, ht⟩ := hπsq.trans hpx'
  let l : 𝓞 K := 1 - π * t
  have hl : (1 - η) * l = (x : 𝓞 K) - η := by
    dsimp [l, π] at *
    linear_combination -ht
  refine ⟨l, ?_, ?_⟩
  · apply (eq_div_iff (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.one_lt).symm)).2
    have hc : (1 - ζ p K) * (l : K) = (x : K) - ζ p K := by
      have hc := congrArg (fun a : 𝓞 K => (a : K)) hl
      change (1 - ζ p K) * (l : K) = (x : K) - ζ p K at hc
      exact hc
    simpa [mul_comm] using hc
  · apply IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd p (ζ_spec p K)
    intro hd
    have h1 : π ∣ (1 : 𝓞 K) := by
      convert dvd_add hd (dvd_mul_right π t) using 1
      dsimp [l]
      ring
    exact hπ.not_isUnit (isUnit_of_dvd_one h1)


/-- A coprime normalized root factor in a Dedekind domain generates a q-th-power ideal. -/
lemma ideal_pow_of_root_factor {A : Type*} [CommRing A] [IsDedekindDomain A] (p q : ℕ) (η x y l : A)
    (hη : IsPrimitiveRoot η p) (hp : 0 < p)
    (hl : (1 - η) * l = x - η) (hlp : IsCoprime (p : A) l)
    (hπη : 1 - η ∣ (p : A)) (h : x ^ p = y ^ q + 1) :
    ∃ a : Ideal A, Ideal.span {l} = a ^ q := by
  classical
  let B : A := ∑ i ∈ Finset.range p, x ^ i * η ^ (p - 1 - i)
  have hηunit : IsUnit η := hη.isUnit hp.ne'
  have hdiff : x - η ∣ B - (p : A) * η ^ (p - 1) := by
    rw [← geom_sum₂_self η p]
    dsimp [B]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow x η i) _
  have hldiff : l ∣ B - (p : A) * η ^ (p - 1) := by
    apply dvd_trans _ hdiff
    rw [← hl]
    exact dvd_mul_left l (1 - η)
  have hlpη : IsCoprime l ((p : A) * η ^ (p - 1)) :=
    (isCoprime_mul_unit_right_right (hηunit.pow _) _ _).mpr hlp.symm
  obtain ⟨d, hd⟩ := hldiff
  have hlB : IsCoprime l B := by
    have heq : B = (p : A) * η ^ (p - 1) + l * d := by linear_combination hd
    rw [heq]
    exact hlpη.add_mul_left_right d
  have hlπ : IsCoprime l (1 - η) := hlp.symm.of_isCoprime_of_dvd_right hπη
  have hprod : l * ((1 - η) * B) = y ^ q := by
    calc
      l * ((1 - η) * B) = B * (x - η) := by rw [← hl]; ring
      _ = x ^ p - η ^ p := geom_sum₂_mul x η p
      _ = y ^ q := by rw [hη.pow_eq_one, h]; ring
  have hc : IsCoprime (Ideal.span {l}) (Ideal.span {(1 - η) * B}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (hlπ.mul_right hlB)
  have hg : IsUnit (gcd (Ideal.span {l}) (Ideal.span {(1 - η) * B})) := by
    rw [Ideal.isCoprime_iff_gcd.mp hc]
    exact isUnit_one
  apply exists_eq_pow_of_mul_eq_pow hg (c := Ideal.span {y})
  simp only [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hprod]


/-- Bilu Proposition 5.2: the normalized cyclotomic factor generates a q-th-power ideal. -/
lemma lambda_ideal_pow (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] [Fact p.Prime] :
    ∃ (l : 𝓞 K) (𝔞 : Ideal (𝓞 K)),
      (l : K) = ((x : K) - ζ p K) / (1 - ζ p K) ∧ Ideal.span {l} = 𝔞 ^ q := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hxa, hrest⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  have hpx : (p : ℤ) ∣ x - 1 := by
    rw [hxa]
    apply dvd_mul_of_dvd_left
    exact dvd_pow_self _ (by have := hq.two_le; omega)
  obtain ⟨l, hl, hlp⟩ := lambda_integral_coprime_of_prime_dvd p hp hp2 x hpx K
  let η : 𝓞 K := (ζ_spec p K).toInteger
  have hη : IsPrimitiveRoot η p := (ζ_spec p K).toInteger_isPrimitiveRoot
  have hrel : (1 - η) * l = (x : 𝓞 K) - η := by
    apply RingOfIntegers.coe_injective
    change (1 - ζ p K) * (l : K) = (x : K) - ζ p K
    rw [hl, mul_div_cancel₀ _ (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.one_lt).symm)]
  have hπη : 1 - η ∣ (p : 𝓞 K) := by
    simpa only [neg_sub] using ((ζ_spec p K).toInteger_sub_one_dvd_prime').neg_left
  have heq : (x : 𝓞 K) ^ p = (y : 𝓞 K) ^ q + 1 := by
    simpa using congrArg (Int.castRingHom (𝓞 K)) h
  obtain ⟨𝔞, h𝔞⟩ := ideal_pow_of_root_factor p q η (x : 𝓞 K) (y : 𝓞 K) l
    hη hp.pos hrel hlp hπη heq
  exact ⟨l, 𝔞, hl, h𝔞⟩

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.GaussCharacters. -/

section
/-! Concrete finite-field trace Gauss sums, relative Galois action, and descent.
The construction uses Mathlib character and Gauss-sum APIs only. No SKW source
or project-specific Gauss-eigenvector assumption is used. -/

noncomputable section
open scoped BigOperators
namespace Catalan

variable {F K E : Type*} [Field F] [Fintype F] [Field K] [Field E]

local instance gaussCharactersCharPrime : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩

/-- The additive character obtained from the prime-field trace and a root of unity. -/
def traceAddChar [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : ζ ^ ringChar F = 1) : AddChar F E :=
  (AddChar.zmodChar (ringChar F) hζ).compAddMonoidHom
    (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

lemma traceAddChar_primitive [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    (traceAddChar (F := F) hζ.pow_eq_one).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  apply AddChar.ne_one_iff.mpr
  refine ⟨a, fun hf => ha ?_⟩
  exact (AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hζ).zmod_char_eq_one_iff
    (ringChar F) (Algebra.trace (ZMod (ringChar F)) F a) |>.mp hf

/-- Reindexing the actual finite sum gives the automorphism eigenvalue. -/
lemma gaussSum_aut_eq_mul {χ : MulChar F E} {ψ : AddChar F E}
    (τ : E ≃+* E) (a : Fˣ)
    (hχ : ∀ x, τ (χ x) = χ x) (hψ : ∀ x, τ (ψ x) = ψ (a * x)) :
    τ (gaussSum χ ψ) = χ⁻¹ a * gaussSum χ ψ := by
  calc
    τ (gaussSum χ ψ) = gaussSum χ (ψ.mulShift a) := by
      simp only [gaussSum, map_sum, map_mul, hχ, hψ, AddChar.mulShift_apply]
    _ = _ := gaussSum_mulShift_eq χ ψ a

lemma traceAddChar_aut [Algebra (ZMod (ringChar F)) F] {ζ : E}
    (hζ : ζ ^ ringChar F = 1) (τ : E ≃+* E) (a : ZMod (ringChar F))
    (hτ : τ ζ = ζ ^ a.val) (x : F) :
    τ (traceAddChar (F := F) hζ x) =
      traceAddChar (F := F) hζ (algebraMap (ZMod (ringChar F)) F a * x) := by
  change τ (ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val) =
    ζ ^ (Algebra.trace (ZMod (ringChar F)) F
      (algebraMap (ZMod (ringChar F)) F a * x)).val
  rw [map_pow, hτ, ← Algebra.smul_def, map_smul, smul_eq_mul, ZMod.val_mul]
  rw [← pow_mul, pow_eq_pow_mod _ hζ]

lemma gaussSum_trace_ne_zero [Algebra (ZMod (ringChar F)) F] [CharZero E]
    {χ : MulChar F E} (hχ : χ ≠ 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    gaussSum χ (traceAddChar (F := F) hζ.pow_eq_one) ≠ 0 := by
  exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    hχ (traceAddChar_primitive hζ)

/-- Every automorphism acts on the primitive prime-order root by a nonzero exponent. -/
lemma exists_prime_root_aut_exponent {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) (τ : E ≃+* E) :
    ∃ a : (ZMod (ringChar F))ˣ, τ ζ = ζ ^ (a : ZMod (ringChar F)).val := by
  obtain ⟨n, hn, he⟩ := hζ.eq_pow_of_pow_eq_one
    (show (τ ζ) ^ ringChar F = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hn0 : (n : ZMod (ringChar F)) ≠ 0 := by
    intro hz
    have hn0 : n = 0 := by
      have := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_zero] using this
    have hzeta : τ ζ = 1 := by simpa [hn0] using he.symm
    exact hζ.ne_one (CharP.char_is_prime F _).one_lt
      (τ.injective (hzeta.trans τ.map_one.symm))
  refine ⟨Units.mk0 _ hn0, ?_⟩
  simpa only [Units.val_mk0, ZMod.val_natCast_of_lt hn] using he.symm

/-- The finite-field trace Gauss sum, with multiplicative values in the base field. -/
def traceGaussSum [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1) : E :=
  gaussSum (χ.ringHomComp (algebraMap K E)) (traceAddChar (F := F) hζ)

lemma traceGaussSum_ne_zero [Algebra K E] [Algebra (ZMod (ringChar F)) F] [CharZero E]
    {χ : MulChar F K} (hχ : χ ≠ 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    traceGaussSum χ hζ.pow_eq_one ≠ 0 := by
  apply gaussSum_trace_ne_zero _ hζ
  intro h
  apply hχ
  apply MulChar.injective_ringHomComp (algebraMap K E).injective
  simpa using h

/-- The relative Galois eigencharacter is the inverse multiplicative character
of the prime-field exponent describing the action on the additive root. -/
lemma traceGaussSum_aut [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (τ : E ≃ₐ[K] E) (a : (ZMod (ringChar F))ˣ)
    (hτ : τ ζ = ζ ^ (a : ZMod (ringChar F)).val) :
    τ (traceGaussSum χ hζ) =
      algebraMap K E (χ⁻¹ (algebraMap (ZMod (ringChar F)) F a)) *
        traceGaussSum χ hζ := by
  have h := gaussSum_aut_eq_mul (χ := χ.ringHomComp (algebraMap K E))
    (ψ := traceAddChar (F := F) hζ) τ.toRingEquiv
    (Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a)
    (fun x => τ.commutes (χ x))
    (fun x => traceAddChar_aut hζ τ.toRingEquiv a hτ x)
  simpa [MulChar.ringHomComp_inv, traceGaussSum] using h

lemma traceGaussSum_aut_pow [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) (p : ℕ) (hχ : χ ^ p = 1) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) (τ : E ≃ₐ[K] E) :
    τ (traceGaussSum χ hζ.pow_eq_one ^ p) = traceGaussSum χ hζ.pow_eq_one ^ p := by
  obtain ⟨a, ha⟩ := exists_prime_root_aut_exponent (F := F) hζ τ.toRingEquiv
  rw [map_pow, traceGaussSum_aut χ hζ.pow_eq_one τ a ha, mul_pow,
    ← map_pow]
  have hv : χ⁻¹ (algebraMap (ZMod (ringChar F)) F a) ^ p = 1 := by
    let b : Fˣ := Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a
    change χ⁻¹ (b : F) ^ p = 1
    rw [← MulChar.pow_apply_coe, inv_pow, hχ, inv_one, MulChar.one_apply_coe]
  rw [hv, map_one, one_mul]

/-- A genuine nonzero Gauss sum of an exact-order character has its p-th power
in the base field. The character and additive trace character are constructed here. -/
lemma exists_traceGaussSum_descended_power [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (p : ℕ) (hp : 1 < p) (hcard : p ∣ Fintype.card F - 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    ∃ χ : MulChar F K, orderOf χ = p ∧
      traceGaussSum χ hζ.pow_eq_one ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K E (Γ : K) = traceGaussSum χ hζ.pow_eq_one ^ p := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F hcard hμ
  have hχ1 : χ ≠ 1 := by
    intro h
    have : p = 1 := by simpa [h] using hχ.symm
    omega
  have hg := traceGaussSum_ne_zero hχ1 hζ
  refine ⟨χ, hχ, hg, ?_⟩
  obtain ⟨Γ, hΓ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (traceGaussSum χ hζ.pow_eq_one ^ p)).mpr
      (traceGaussSum_aut_pow χ p (hχ ▸ pow_orderOf_eq_one χ) hζ)
  have hΓ0 : Γ ≠ 0 := by
    intro h
    apply pow_ne_zero p hg
    rw [← hΓ, h, map_zero]
  exact ⟨Units.mk0 Γ hΓ0, hΓ⟩

/-- A primitive trace Gauss sum is nonzero also for the trivial multiplicative
character, when its value is minus one. -/
lemma traceGaussSum_ne_zero_any [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    [CharZero E] (χ : MulChar F K) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    traceGaussSum χ hζ.pow_eq_one ≠ 0 := by
  by_cases hχ : χ = 1
  · have hp := traceAddChar_primitive (F := F) hζ
    have hψ : traceAddChar (F := F) hζ.pow_eq_one ≠ 1 := by
      simpa only [AddChar.mulShift_one] using hp one_ne_zero
    simpa only [traceGaussSum, hχ, MulChar.ringHomComp_one,
      gaussSum_one_left hψ, ne_eq, neg_eq_zero] using (one_ne_zero : (1 : E) ≠ 0)
  · exact traceGaussSum_ne_zero hχ hζ

lemma traceGaussSum_powChar_aut [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (τ : E ≃ₐ[K] E) (a : (ZMod (ringChar F))ˣ) (k : ℕ)
    (hτ : τ ζ = ζ ^ (a : ZMod (ringChar F)).val) :
    τ (traceGaussSum (χ ^ k) hζ) =
      (algebraMap K E (χ⁻¹ (algebraMap (ZMod (ringChar F)) F a))) ^ k *
        traceGaussSum (χ ^ k) hζ := by
  rw [traceGaussSum_aut (χ ^ k) hζ τ a hτ, ← inv_pow, ← map_pow]
  congr 2
  let b : Fˣ := Units.map (algebraMap (ZMod (ringChar F)) F).toMonoidHom a
  change (χ⁻¹ ^ k) (b : F) = χ⁻¹ (b : F) ^ k
  exact MulChar.pow_apply_coe _ _ _

/-- The quotient formed with the k-th character power descends directly from
its two finite-sum transformation formulas. -/
lemma exists_traceGaussSum_descended_quotient [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (χ : MulChar F K) {ζ : E} (hζ : IsPrimitiveRoot ζ (ringChar F)) (k : ℕ) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) =
      traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one := by
  have hfixed (τ : E ≃ₐ[K] E) :
      τ (traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one) =
      traceGaussSum χ hζ.pow_eq_one ^ k / traceGaussSum (χ ^ k) hζ.pow_eq_one := by
    obtain ⟨a, ha⟩ := exists_prime_root_aut_exponent (F := F) hζ τ.toRingEquiv
    rw [map_div₀, map_pow, traceGaussSum_aut χ hζ.pow_eq_one τ a ha,
      traceGaussSum_powChar_aut χ hζ.pow_eq_one τ a k ha, mul_pow]
    apply mul_div_mul_left
    apply pow_ne_zero
    exact (((a.isUnit.map (algebraMap (ZMod (ringChar F)) F)).map χ⁻¹).map
      (algebraMap K E)).ne_zero
  obtain ⟨δ, hδ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) _).mpr hfixed
  have hδ0 : δ ≠ 0 := by
    intro h
    have hn := div_ne_zero (pow_ne_zero k (traceGaussSum_ne_zero_any χ hζ))
      (traceGaussSum_ne_zero_any (χ ^ k) hζ)
    apply hn
    rw [← hδ, h, map_zero]
  exact ⟨Units.mk0 δ hδ0, hδ⟩

/-- A base-field automorphism acting on the primitive p-th root by k acts on
any p-torsion multiplicative character by its k-th character power. -/
lemma mulChar_aut_eq_pow (χ : MulChar F K) {p : ℕ} [NeZero p]
    (hχ : χ ^ p = 1) {μ : K} (hμ : IsPrimitiveRoot μ p)
    (σ : K ≃+* K) (k : ℕ) (hσ : σ μ = μ ^ k) (x : F) :
    σ (χ x) = (χ ^ k) x := by
  by_cases hx : x = 0
  · simp only [hx, MulChar.map_zero, map_zero]
  · obtain ⟨j, _, hj⟩ := MulChar.exists_apply_eq_pow hχ hμ hx
    have hp : (χ ^ k) x = χ x ^ k := by
      simpa using MulChar.pow_apply_coe χ k (Units.mk0 x hx)
    rw [hp, hj, map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm k j]

/-- A lift fixing the additive root sends the Gauss sum to that of the
corresponding power of the multiplicative character. -/
lemma traceGaussSum_lift [Algebra K E] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) {p : ℕ} [NeZero p] (hχ : χ ^ p = 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E} (hζ : ζ ^ ringChar F = 1)
    (σ : K ≃+* K) (s : E ≃+* E) (k : ℕ)
    (hσ : σ μ = μ ^ k) (hsζ : s ζ = ζ)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x)) :
    s (traceGaussSum χ hζ) = traceGaussSum (χ ^ k) hζ := by
  have hψ (x : F) : s (traceAddChar (F := F) hζ x) = traceAddChar hζ x := by
    change s (ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val) =
      ζ ^ (Algebra.trace (ZMod (ringChar F)) F x).val
    rw [map_pow, hsζ]
  simp only [traceGaussSum, gaussSum, map_sum, map_mul, MulChar.ringHomComp_apply,
    hlift, mulChar_aut_eq_pow χ hχ hμ σ k hσ, hψ]

/-- The descended quotient supplies the precise p-th-power identity required
for ideal cancellation. Its automorphism hypotheses are only concrete lift data. -/
lemma exists_traceGaussSum_quotient_power [Algebra K E]
    [Algebra (ZMod (ringChar F)) F] [CharZero E]
    [IsGalois K E] [FiniteDimensional K E]
    (χ : MulChar F K) {p : ℕ} [NeZero p] (hχ : χ ^ p = 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ringChar F))
    (σ : K ≃+* K) (s : E ≃+* E) (k : ℕ)
    (hσ : σ μ = μ ^ k) (hsζ : s ζ = ζ)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x))
    (Γ : K) (hΓ : traceGaussSum χ hζ.pow_eq_one ^ p = algebraMap K E Γ) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) =
      traceGaussSum χ hζ.pow_eq_one ^ k / s (traceGaussSum χ hζ.pow_eq_one) ∧
      (δ : K) ^ p = Γ ^ k / σ Γ := by
  obtain ⟨δ, hδ⟩ := exists_traceGaussSum_descended_quotient χ hζ k
  have hs := traceGaussSum_lift χ hχ hμ hζ.pow_eq_one σ s k hσ hsζ hlift
  rw [← hs] at hδ
  refine ⟨δ, hδ, ?_⟩
  apply (algebraMap K E).injective
  change algebraMap K E ((δ : K) ^ p) = _
  rw [map_pow, hδ, div_pow, ← map_pow, ← pow_mul, Nat.mul_comm k p,
    pow_mul, hΓ, hlift, map_div₀, map_pow]

/-- The Gauss sum in the concrete extension K(ζ_ell), where ell is the residue
characteristic. -/
def cyclotomicTraceGaussSum [CharZero K] [Algebra (ZMod (ringChar F)) F]
    (χ : MulChar F K) : CyclotomicField (ringChar F) K :=
  traceGaussSum χ (IsCyclotomicExtension.zeta_pow (ringChar F) K
    (CyclotomicField (ringChar F) K))

/-- No extension or additive-character existence premise remains: the extension
is the cyclotomic field over K and the additive root is its canonical root. -/
lemma exists_cyclotomicTraceGaussSum_descended_power [CharZero K]
    [Algebra (ZMod (ringChar F)) F]
    (p : ℕ) (hp : 1 < p) (hcard : p ∣ Fintype.card F - 1)
    {μ : K} (hμ : IsPrimitiveRoot μ p) :
    ∃ χ : MulChar F K, orderOf χ = p ∧
      cyclotomicTraceGaussSum χ ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K (CyclotomicField (ringChar F) K) (Γ : K) =
        cyclotomicTraceGaussSum χ ^ p := by
  let := IsCyclotomicExtension.isGalois {ringChar F} K (CyclotomicField (ringChar F) K)
  let := IsCyclotomicExtension.finite_of_singleton (ringChar F) K
    (CyclotomicField (ringChar F) K)
  exact exists_traceGaussSum_descended_power p hp hcard hμ
    (IsCyclotomicExtension.zeta_spec (ringChar F) K (CyclotomicField (ringChar F) K))

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.ResidueGauss. -/

section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- Reduction of the fixed cyclotomic root at an ideal. -/
def residueZeta (I : Ideal (𝓞 K)) : 𝓞 K ⧸ I :=
  Ideal.Quotient.mk I (ζ_spec p K).toInteger

lemma residueZeta_isPrimitiveRoot (I : Ideal (𝓞 K)) [I.IsPrime]
    (haway : (p : 𝓞 K) ∉ I) : IsPrimitiveRoot (residueZeta p K I) p := by
  have hpow : residueZeta p K I ^ p = 1 := by
    rw [residueZeta, ← map_pow, (ζ_spec p K).toInteger_isPrimitiveRoot.pow_eq_one,
      map_one]
  have hne : residueZeta p K I ≠ 1 := by
    intro h
    apply haway
    apply I.mem_of_dvd (ζ_spec p K).toInteger_sub_one_dvd_prime'
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr h
  exact isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mpr hpow) hne

/-- Every prime residue field away from p contains a primitive p-th root. -/
lemma prime_dvd_residue_card_sub_one (I : Ideal (𝓞 K))
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (haway : (p : 𝓞 K) ∉ I) :
    p ∣ Nat.card (𝓞 K ⧸ I) - 1 := by
  let : I.IsPrime := hI
  let : I.IsMaximal := hI.isMaximal hI0
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hroot := residueZeta_isPrimitiveRoot p K I haway
  simpa only [Fintype.card_eq_nat_card] using hroot.dvd_of_pow_eq_one
    (Fintype.card (𝓞 K ⧸ I) - 1)
    (FiniteField.pow_card_sub_one_eq_one (residueZeta p K I) (hroot.ne_zero hp.out.ne_zero))

/-- The trace Gauss sum for the actual ideal quotient, in K(ζ_ell).
The finite-field and prime-field algebra structures are supplied internally. -/
def primeResidueGaussSum (I : Ideal (𝓞 K)) [I.IsMaximal]
    (χ : MulChar (𝓞 K ⧸ I) K) : CyclotomicField (ringChar (𝓞 K ⧸ I)) K := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod (ringChar (𝓞 K ⧸ I))) (𝓞 K ⧸ I) := ZMod.algebra _ _
  exact cyclotomicTraceGaussSum χ

/-- At an actual nonzero prime ideal away from p, there is a nonzero Gauss sum
of an exact-order p multiplicative character whose p-th power descends to K. -/
lemma exists_primeResidueGaussSum_descended_power (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      primeResidueGaussSum K I χ ≠ 0 ∧
      ∃ Γ : Kˣ, algebraMap K (CyclotomicField (ringChar (𝓞 K ⧸ I)) K) (Γ : K) =
        primeResidueGaussSum K I χ ^ p := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod (ringChar (𝓞 K ⧸ I))) (𝓞 K ⧸ I) := ZMod.algebra _ _
  have hI0 : I ≠ ⊥ := (I.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have hcard : p ∣ Fintype.card (𝓞 K ⧸ I) - 1 := by
    simpa only [Fintype.card_eq_nat_card] using
      prime_dvd_residue_card_sub_one p K I inferInstance hI0 haway
  exact exists_cyclotomicTraceGaussSum_descended_power p hp.out.one_lt hcard (ζ_spec p K)

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.NormalizedCharacter. -/

section
noncomputable section
open NumberField
namespace Catalan

lemma restrictRootsOfUnity_bijective_of_primitive
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {p : ℕ} [NeZero p] (f : R →+* S) {μ : R}
    (hμ : IsPrimitiveRoot μ p) (hfμ : IsPrimitiveRoot (f μ) p) :
    Function.Bijective (restrictRootsOfUnity f p) := by
  constructor
  · intro x y hxy
    obtain ⟨i, hi, hxi⟩ := hμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp x.prop)
    obtain ⟨j, hj, hyj⟩ := hμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp y.prop)
    have he : (f μ) ^ i = (f μ) ^ j := by
      have h := congrArg (fun z : rootsOfUnity p S => ((z : Sˣ) : S)) hxy
      change f (x : Rˣ) = f (y : Rˣ) at h
      simpa only [← map_pow, hxi, hyj] using h
    apply rootsOfUnity.coe_injective
    change (x : Rˣ).val = (y : Rˣ).val
    rw [← hxi, ← hyj, hfμ.pow_inj hi hj he]
  · intro y
    obtain ⟨i, _, hi⟩ := hfμ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' p _).mp y.prop)
    refine ⟨rootsOfUnity.mkOfPowEq (μ ^ i) (by rw [pow_right_comm, hμ.pow_eq_one, one_pow]), ?_⟩
    apply rootsOfUnity.coe_injective
    change f (μ ^ i) = _
    rwa [map_pow]

/-- Reduction is an isomorphism on the p-th roots of unity at primes away from p. -/
def residueRootsEquiv (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsPrime]
    (haway : (p : NumberField.RingOfIntegers K) ∉ I) :
    rootsOfUnity p (NumberField.RingOfIntegers K) ≃*
      rootsOfUnity p (NumberField.RingOfIntegers K ⧸ I) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  exact MulEquiv.ofBijective (restrictRootsOfUnity (Ideal.Quotient.mk I) p)
    (restrictRootsOfUnity_bijective_of_primitive (Ideal.Quotient.mk I)
      (ζ_spec p K).toInteger_isPrimitiveRoot (residueZeta_isPrimitiveRoot p K I haway))

/-- The power-residue homomorphism on the multiplicative group of a finite field. -/
def residuePowerHom (F : Type*) [Field F] [Fintype F] (p : ℕ)
    (hdiv : p ∣ Fintype.card F - 1) : Fˣ →* rootsOfUnity p F where
  toFun x := ⟨x ^ ((Fintype.card F - 1) / p), by
    classical
    rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hdiv,
      ← Fintype.card_units]
    exact pow_card_eq_one⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp [mul_pow]


/-- A normalized p-th power-residue character, with the orientation fixed by f. -/
lemma exists_normalized_powerResidueChar
    (F : Type*) [Field F] [Fintype F]
    (R : Type*) [CommRing R] [IsDomain R]
    (p : ℕ) [hp : Fact p.Prime] (hdiv : p ∣ Fintype.card F - 1)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ p)
    (hfμ : IsPrimitiveRoot (f μ) p) :
    ∃ χ : MulChar F R, orderOf χ = p ∧
      ∀ x : Fˣ, f (χ x) = (x : F) ^ ((Fintype.card F - 1) / p) := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let e : rootsOfUnity p R ≃* rootsOfUnity p F :=
    MulEquiv.ofBijective (restrictRootsOfUnity f p)
      (restrictRootsOfUnity_bijective_of_primitive f hμ hfμ)
  let h : Fˣ →* Rˣ := (rootsOfUnity p R).subtype.comp
    (e.symm.toMonoidHom.comp (residuePowerHom F p hdiv))
  let χ := MulChar.ofUnitHom h
  have hnorm (x : Fˣ) : f (χ x) = (x : F) ^ ((Fintype.card F - 1) / p) := by
    have hh := e.apply_symm_apply (residuePowerHom F p hdiv x)
    have hh' := congrArg (fun z : rootsOfUnity p F => ((z : Fˣ) : F)) hh
    change f ((e.symm (residuePowerHom F p hdiv x) : Rˣ) : R) = _ at hh'
    change f (MulChar.ofUnitHom h (x : F)) = _
    rw [MulChar.ofUnitHom_coe]
    exact hh'
  have hpow : χ ^ p = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (MulChar.ofUnitHom h (u : F)) ^ p = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' p _).mp (e.symm (residuePowerHom F p hdiv u)).prop
  have hne : χ ≠ 1 := by
    intro hc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have hg' : orderOf g = Fintype.card F - 1 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using hg
    have heq : g ^ ((Fintype.card F - 1) / p) = 1 := by
      apply Units.ext
      have hh := hnorm g
      simpa only [hc, MulChar.one_apply_coe, map_one, Units.val_pow_eq_pow_val,
        Units.val_one] using hh.symm
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd
      (by have := Fintype.one_lt_card (α := F); omega) hdiv) hp.out.pos)
      (orderOf_dvd_of_pow_eq_one heq)
    rw [hg'] at hle
    exact (not_le_of_gt (Nat.div_lt_self
      (by have := Fintype.one_lt_card (α := F); omega) hp.out.one_lt)) hle
  exact ⟨χ, orderOf_eq_prime hpow hne, hnorm⟩


/-- The character has integral values and reduces to the specified power-residue
map. This fixes the orientation that an arbitrary exact-order character leaves open. -/
lemma exists_normalized_primeResidueChar
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      ∀ x : 𝓞 K ⧸ I, ∃ z : 𝓞 K, (z : K) = χ x ∧
        Ideal.Quotient.mk I z = x ^ ((Nat.card (𝓞 K ⧸ I) - 1) / p) := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hI0 : I ≠ ⊥ := (I.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  have hdiv : p ∣ Fintype.card (𝓞 K ⧸ I) - 1 := by
    simpa only [Fintype.card_eq_nat_card] using
      prime_dvd_residue_card_sub_one p K I inferInstance hI0 haway
  obtain ⟨χ₀, hχ₀, hnorm⟩ := exists_normalized_powerResidueChar
    (𝓞 K ⧸ I) (𝓞 K) p hdiv (Ideal.Quotient.mk I)
    (ζ_spec p K).toInteger_isPrimitiveRoot (residueZeta_isPrimitiveRoot p K I haway)
  let χ := χ₀.ringHomComp (algebraMap (𝓞 K) K)
  refine ⟨χ, ?_, ?_⟩
  · exact (orderOf_injective (MulChar.ringHomCompHom (algebraMap (𝓞 K) K))
      (MulChar.injective_ringHomComp RingOfIntegers.coe_injective) χ₀).trans hχ₀
  · intro x
    refine ⟨χ₀ x, rfl, ?_⟩
    by_cases hx : x = 0
    · have hd : 0 < (Nat.card (𝓞 K ⧸ I) - 1) / p := by
        rw [Nat.card_eq_fintype_card]
        exact Nat.div_pos (Nat.le_of_dvd
          (by have := Fintype.one_lt_card (α := 𝓞 K ⧸ I); omega) hdiv) hp.out.pos
      simp only [hx, MulChar.map_zero, map_zero, zero_pow hd.ne']
    · simpa only [Fintype.card_eq_nat_card, Units.val_mk0] using hnorm (Units.mk0 x hx)


/-- The inverse normalization used in the local Gauss-sum valuation formula. -/
lemma exists_inverse_normalized_primeResidueChar
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (I : Ideal (𝓞 K)) [I.IsMaximal]
    (haway : (p : 𝓞 K) ∉ I) :
    ∃ χ : MulChar (𝓞 K ⧸ I) K, orderOf χ = p ∧
      ∀ x : (𝓞 K ⧸ I)ˣ, ∃ z : 𝓞 K, (z : K) = χ x ∧
        Ideal.Quotient.mk I z =
          (((x ^ ((Nat.card (𝓞 K ⧸ I) - 1) / p))⁻¹ : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I) := by
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  obtain ⟨χ, hχ, hnorm⟩ := exists_normalized_primeResidueChar p K I haway
  refine ⟨χ⁻¹, (orderOf_inv χ).trans hχ, ?_⟩
  intro x
  obtain ⟨z, hz, hred⟩ := hnorm (x⁻¹ : (𝓞 K ⧸ I)ˣ)
  refine ⟨z, ?_, ?_⟩
  · rw [MulChar.inv_apply']
    simpa only [Units.val_inv_eq_inv_val] using hz
  · simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow] using hred


end Catalan
end
end

/- Adapted from Catalan.Stickelberger.LocalGauss. -/

section
noncomputable section
open scoped BigOperators
namespace Catalan.Stickelberger

/-! First-order integral trace Gauss sums. The field trace coefficient is
computed using Mathlib finite-field trace and unit power sums. Cyclotomic
reduction maps and uniformizer facts are explicit inputs. -/

lemma sum_inv_mul_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 0 < n) :
    (∑ x : F, x⁻¹ * x ^ n) = ∑ x : Fˣ, (x : F) ^ (n - 1) := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
  simp only [inv_zero, zero_mul, zero_add]
  apply Fintype.sum_equiv unitsEquivNeZero.symm
  intro x
  change x.val⁻¹ * x.val ^ n = x.val ^ (n - 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, mul_comm x.val⁻¹,
    mul_assoc, inv_mul_cancel₀ x.property, mul_one]

/-- The coefficient of the linear term in the inverse-Teichmuller Gauss sum. -/
lemma sum_inv_mul_trace (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] :
    (∑ x : F, x⁻¹ * algebraMap k F (Algebra.trace k F x)) = -1 := by
  classical
  simp_rw [FiniteField.algebraMap_trace_eq_sum_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  simp_rw [hc, sum_inv_mul_pow _ (pow_pos Fintype.card_pos _),
    FiniteField.sum_pow_units]
  have hd : 0 < Module.finrank k F := Module.finrank_pos
  rw [← Nat.succ_pred_eq_of_pos hd, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_self, dvd_zero, ↓reduceIte]
  have hz : ∑ i ∈ Finset.range (Module.finrank k F - 1),
      (if Fintype.card F - 1 ∣ Fintype.card k ^ (i + 1) - 1 then (-1 : F) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    apply Nat.not_dvd_of_pos_of_lt
    · exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) Fintype.one_lt_card)
    · rw [Module.card_eq_pow_finrank (K := k) (V := F)]
      apply Nat.sub_lt_sub_right (Nat.one_le_pow _ _ Fintype.card_pos)
      apply Nat.pow_lt_pow_right Fintype.one_lt_card
      simp only [Finset.mem_range] at hi
      omega
  simp only [Nat.pred_eq_sub_one, hz, zero_add]


lemma pow_eq_one_add_of_sub_one_sq_zero {B : Type*} [CommRing B]
    (z : B) (hz : (z - 1) ^ 2 = 0) (n : ℕ) :
    z ^ n = 1 + n * (z - 1) := by
  have hmul : (z - 1) * z = z - 1 := by
    have h : (z - 1) * z - (z - 1) = 0 := by linear_combination hz
    exact sub_eq_zero.mp h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc
      (1 + (n : B) * (z - 1)) * z = z + n * ((z - 1) * z) := by ring
      _ = 1 + (n + 1) * (z - 1) := by rw [hmul]; ring

/-- An integral trace Gauss sum, with values in any commutative ring. -/
def integralTraceGaussSum {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [CommRing A]
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ p = 1) : A :=
  gaussSum χ ((AddChar.zmodChar p hζ).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom)

/-- Reducing the actual finite Gauss sum to a ring where ζ−1 has square zero
leaves precisely its linear term. The inverse-character reduction determines
that coefficient to be minus one. -/
lemma integralTraceGaussSum_first_order {p : ℕ} [Fact p.Prime]
    {F A B : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDomain A] [CommRing B]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (red : A →+* B) (ι : F →+* B)
    (hred : ∀ x : F, red (χ x) = ι x⁻¹)
    (hsq : (red ζ - 1) ^ 2 = 0) :
    red (integralTraceGaussSum χ hζ) = -(red ζ - 1) := by
  classical
  have hval (x : F) :
      ((Algebra.trace (ZMod p) F x).val : B) =
        ι (algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x)) := by
    have h := ZMod.natCast_zmod_val (Algebra.trace (ZMod p) F x)
    calc
      _ = ι (algebraMap (ZMod p) F ((Algebra.trace (ZMod p) F x).val : ZMod p)) := by rw [map_natCast, map_natCast]
      _ = _ := by rw [h]
  change red (∑ x : F, χ x * ζ ^ (Algebra.trace (ZMod p) F x).val) = _
  simp only [map_sum, map_mul, map_pow,
    pow_eq_one_add_of_sub_one_sq_zero (red ζ) hsq, mul_add, mul_one,
    Finset.sum_add_distrib]
  rw [← map_sum, MulChar.sum_eq_zero_of_ne_one hχ, map_zero, zero_add]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hred, hval, ← map_mul]
  rw [← map_sum, sum_inv_mul_trace, map_neg, map_one, neg_one_mul]


/-- The base Gauss congruence modulo the square of an ideal, from explicit
residue-field reduction data. -/
lemma integralTraceGaussSum_add_uniformizer_mem_sq {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDomain A]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (I : Ideal A) (ι : F →+* A ⧸ I ^ 2)
    (hred : ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹)
    (hmem : ζ - 1 ∈ I) :
    integralTraceGaussSum χ hζ + (ζ - 1) ∈ I ^ 2 := by
  have hsq : (Ideal.Quotient.mk (I ^ 2) ζ - 1) ^ 2 = 0 := by
    rw [← map_one (Ideal.Quotient.mk (I ^ 2)), ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hmem 2)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_add, map_sub, map_one,
    integralTraceGaussSum_first_order χ hχ hζ (Ideal.Quotient.mk (I ^ 2)) ι hred hsq,
    neg_add_cancel]

/-- Once the cyclotomic uniformizer has valuation one, the explicit Gauss
congruence proves that the first Gauss sum also has ideal valuation one. -/
lemma integralTraceGaussSum_emultiplicity_one {p : ℕ} [Fact p.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [CommRing A] [IsDedekindDomain A]
    (χ : MulChar F A) (hχ : χ ≠ 1) {ζ : A} (hζ : ζ ^ p = 1)
    (I : Ideal A) (ι : F →+* A ⧸ I ^ 2)
    (hred : ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹)
    (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    emultiplicity I (Ideal.span {integralTraceGaussSum χ hζ}) = 1 := by
  have hc := integralTraceGaussSum_add_uniformizer_mem_sq χ hχ hζ I ι hred hmem
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, emultiplicity_eq_coe]
  constructor
  · rw [pow_one, Ideal.dvd_span_singleton]
    have hc' : integralTraceGaussSum χ hζ + (ζ - 1) ∈ I :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) hc
    simpa only [add_sub_cancel_right] using I.sub_mem hc' hmem
  · rw [show 1 + 1 = 2 by rfl, Ideal.dvd_span_singleton]
    intro hg
    exact hnot (by simpa only [add_sub_cancel_left] using (I ^ 2).sub_mem hc hg)

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Teichmuller. -/

section
/-!
# Teichmüller characters: the prime-free generalization

This file generalizes the order-`p` normalized power-residue character of
`Catalan/Stickelberger/NormalizedCharacter.lean` from a prime exponent `p` to an
arbitrary exponent `n` with `[NeZero n]`, and specializes it at
`n = Fintype.card F - 1` to obtain the Teichmüller character and its inverse.

The auxiliary declarations `Catalan.restrictRootsOfUnity_bijective_of_primitive`
and `Catalan.residuePowerHom` of that file already assume only `[NeZero n]`, so
they are reused unchanged.
-/

noncomputable section

namespace Catalan.Stickelberger

/-- A normalized `n`-th power-residue character, with the orientation fixed by `f`. -/
lemma exists_normalized_residueChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (n : ℕ) [NeZero n] (hdiv : n ∣ Fintype.card F - 1)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ n) (hfμ : IsPrimitiveRoot (f μ) n) :
    ∃ χ : MulChar F R, χ ^ n = 1 ∧ (∀ x : Fˣ, (χ x) ^ n = 1) ∧
      (∀ x : Fˣ, f (χ x) = (x : F) ^ ((Fintype.card F - 1) / n)) := by
  classical
  let e : rootsOfUnity n R ≃* rootsOfUnity n F :=
    MulEquiv.ofBijective (restrictRootsOfUnity f n)
      (restrictRootsOfUnity_bijective_of_primitive f hμ hfμ)
  let h : Fˣ →* Rˣ := (rootsOfUnity n R).subtype.comp
    (e.symm.toMonoidHom.comp (residuePowerHom F n hdiv))
  let χ := MulChar.ofUnitHom h
  have hnorm (x : Fˣ) : f (χ x) = (x : F) ^ ((Fintype.card F - 1) / n) := by
    have hh := e.apply_symm_apply (residuePowerHom F n hdiv x)
    have hh' := congrArg (fun z : rootsOfUnity n F => ((z : Fˣ) : F)) hh
    change f ((e.symm (residuePowerHom F n hdiv x) : Rˣ) : R) = _ at hh'
    change f (MulChar.ofUnitHom h (x : F)) = _
    rw [MulChar.ofUnitHom_coe]
    exact hh'
  have hptwise (x : Fˣ) : (χ x) ^ n = 1 := by
    change (MulChar.ofUnitHom h (x : F)) ^ n = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' n _).mp (e.symm (residuePowerHom F n hdiv x)).prop
  have hpow : χ ^ n = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact hptwise u
  exact ⟨χ, hpow, hptwise, hnorm⟩

/-- The Teichmüller character: a multiplicative character `F → R` that is a section of `f`
and whose values are `(#F - 1)`-th roots of unity (equivalently, fixed by `x ↦ x ^ #F`). -/
lemma exists_teichmullerChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (f μ) (Fintype.card F - 1)) :
    ∃ τ : MulChar F R, (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, f (τ x) = x) := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  obtain ⟨τ, -, hptwise, hnorm⟩ :=
    exists_normalized_residueChar F R (Fintype.card F - 1) dvd_rfl f hμ hfμ
  refine ⟨τ, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [MulChar.map_zero, zero_pow (by omega)]
    · have hu : (τ x) ^ (Fintype.card F - 1) = 1 := by
        simpa only [Units.val_mk0] using hptwise (Units.mk0 x hx)
      have hcard : Fintype.card F = (Fintype.card F - 1) + 1 := by omega
      rw [hcard, pow_succ, hu, one_mul]
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [MulChar.map_zero, map_zero]
    · have hd : (Fintype.card F - 1) / (Fintype.card F - 1) = 1 :=
        Nat.div_self (by omega)
      simpa only [Units.val_mk0, hd, pow_one] using hnorm (Units.mk0 x hx)

/-- The inverse Teichmüller character: same root-of-unity property, but reducing to `x⁻¹`.
It is nontrivial as soon as `#F > 2`. -/
lemma exists_invTeichmullerChar
    (F : Type*) [Field F] [Fintype F] (R : Type*) [CommRing R] [IsDomain R]
    (hF : 2 < Fintype.card F)
    (f : R →+* F) {μ : R} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (f μ) (Fintype.card F - 1)) :
    ∃ τ : MulChar F R, (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, f (τ x) = x⁻¹) ∧ τ ≠ 1 := by
  classical
  obtain ⟨τ, hpow, hnorm⟩ := exists_teichmullerChar F R f hμ hfμ
  have hinvpow : ∀ x : F, (τ⁻¹ x) ^ Fintype.card F = τ⁻¹ x := by
    intro x
    rw [MulChar.inv_apply']
    exact hpow _
  have hinvnorm : ∀ x : F, f (τ⁻¹ x) = x⁻¹ := by
    intro x
    rw [MulChar.inv_apply']
    exact hnorm _
  refine ⟨τ⁻¹, hinvpow, hinvnorm, ?_⟩
  intro hc
  have hcard : 1 < Fintype.card Fˣ := by
    rw [Fintype.card_units]; omega
  have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
  have h1 : ((u : F))⁻¹ = 1 := by
    rw [← hinvnorm, hc, MulChar.one_apply_coe, map_one]
  exact hu (Units.ext (by rw [Units.val_one, ← inv_inv (u : F), h1, inv_one]))

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.SquareZeroSection. -/

section
noncomputable section
namespace Catalan.Stickelberger

/-- A finite residue field has a coefficient-field section across a square-zero
kernel in equal characteristic. Raising any lift to the residue cardinality
constructs the section. -/
lemma exists_squareZero_residue_section {F B : Type*}
    [Field F] [Fintype F] [CommRing B] (p : ℕ) [CharP F p] [CharP B p]
    (f : B →+* F) (hf : Function.Surjective f)
    (hker : ∀ z : B, f z = 0 → z ^ 2 = 0) :
    ∃ ι : F →+* B,
      (∀ b : B, ι (f b) = b ^ Fintype.card F) ∧ f.comp ι = RingHom.id F := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F p
  let : Fact p.Prime := ⟨hp⟩
  let Φ : B →+* B := iterateFrobenius B p n
  have hΦ (b : B) : Φ b = b ^ Fintype.card F := by
    change b ^ p ^ (n : ℕ) = _
    rw [← hcard]
  have hk : RingHom.ker f ≤ RingHom.ker Φ := by
    intro z hz
    apply RingHom.mem_ker.mpr
    rw [hΦ]
    exact pow_eq_zero_of_le Fintype.one_lt_card (hker z (RingHom.mem_ker.mp hz))
  let ι : F →+* B := f.liftOfSurjective hf ⟨Φ, hk⟩
  have hι (b : B) : ι (f b) = b ^ Fintype.card F := by
    change (f.liftOfSurjective hf) ⟨Φ, hk⟩ (f b) = _
    rw [RingHom.liftOfSurjective_comp_apply, hΦ]
  refine ⟨ι, hι, ?_⟩
  ext x
  obtain ⟨b, rfl⟩ := hf x
  change f (ι (f b)) = f b
  rw [hι, map_pow, FiniteField.pow_card]

/-- The section recovers any lift already fixed by the cardinality power. -/
lemma residue_section_eq_of_pow_card_eq {F B : Type*}
    [Field F] [Fintype F] [CommRing B]
    (f : B →+* F) (ι : F →+* B)
    (hι : ∀ b : B, ι (f b) = b ^ Fintype.card F)
    {z : B} (hz : z ^ Fintype.card F = z) : ι (f z) = z := by
  rw [hι, hz]

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.SectionBridge. -/

section
noncomputable section
namespace Catalan.Stickelberger

/-- The kernel of the reduction `A ⧸ I ^ 2 → A ⧸ I` is square zero. -/
lemma quotient_factor_sq_ker {A : Type*} [CommRing A] (I : Ideal A)
    (z : A ⧸ I ^ 2)
    (hz : Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero : I ^ 2 ≤ I) z = 0) :
    z ^ 2 = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk] at hz
  have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha 2)

/-- Upgrading a residue-field reduction of a multiplicative character to an
exact identity modulo `I ^ 2`: Teichmüller values are fixed by the residue
cardinality power, so the square-zero coefficient section recovers them. -/
lemma exists_residue_section_sq
    {F A : Type*} [Field F] [Fintype F] [CommRing A] (I : Ideal A) (ell : ℕ)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (f : A ⧸ I ^ 2 →+* F) (hf : Function.Surjective f)
    (hker : ∀ z : A ⧸ I ^ 2, f z = 0 → z ^ 2 = 0)
    (χ : MulChar F A)
    (hpow : ∀ x : F, (χ x) ^ Fintype.card F = χ x)
    (hredI : ∀ x : F, f (Ideal.Quotient.mk (I ^ 2) (χ x)) = x⁻¹) :
    ∃ ι : F →+* A ⧸ I ^ 2, ∀ x : F, Ideal.Quotient.mk (I ^ 2) (χ x) = ι x⁻¹ := by
  obtain ⟨ι, hι, -⟩ := exists_squareZero_residue_section ell f hf hker
  refine ⟨ι, fun x => ?_⟩
  have hz : (Ideal.Quotient.mk (I ^ 2) (χ x)) ^ Fintype.card F
      = Ideal.Quotient.mk (I ^ 2) (χ x) := by
    rw [← map_pow, hpow x]
  have hfix := residue_section_eq_of_pow_card_eq f ι hι hz
  rw [hredI x] at hfix
  exact hfix.symm

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.GaussFamily. -/

section
/-! # The integral Gauss family of the inverse Teichmüller character

`gaussFamily τ hζ a` is `g_a = g(τ ^ a)`, the integral trace Gauss sum of the
`a`-th power of the integral inverse Teichmüller character `τ`.

Three things are proved here.

* `invTeichmuller_pow_normalization`: the `d`-th member of the family, with
  `d = (#F - 1)/p`, carries exactly the `p`-torsion and the reduction `(x ^ d)⁻¹`
  fixed by `Catalan.exists_inverse_normalized_primeResidueChar`.  This is the
  link between the full family and the already proved order-`p` character.
* `integralTraceGaussSum_map`: the Gauss sum is natural in the coefficient ring,
  which is how an ideal valuation computed in the tower transfers.
* `integralTraceGaussSum_emultiplicity_one_of_teichmuller` and its existential
  form: the base member `g_1` has ideal valuation one.  Compared with
  `Catalan.Stickelberger.integralTraceGaussSum_emultiplicity_one` this no longer
  takes the coefficient-field section or the reduction identity modulo `I ^ 2` as
  premises; both are constructed.  What remains are premises about the tower
  itself: the equal characteristic of `A ⧸ I ^ 2`, a primitive `(#F - 1)`-th root
  of unity in `A`, and the uniformizer conditions `ζ - 1 ∈ I`, `ζ - 1 ∉ I ^ 2`.
-/


noncomputable section
open scoped BigOperators
namespace Catalan.Stickelberger

variable {ell : ℕ} [Fact ell.Prime]

/-- The Gauss family `g_a = g(τ ^ a)`. -/
def gaussFamily {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) (a : ℕ) : A :=
  integralTraceGaussSum (τ ^ a) hζ

@[simp] lemma gaussFamily_one {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    gaussFamily τ hζ 1 = integralTraceGaussSum τ hζ := by
  rw [gaussFamily, pow_one]

/-- The `d`-th power of the inverse Teichmüller character has `p`-torsion and
reduces to `(x ^ d)⁻¹`: the normalization of the order-`p` residue character. -/
lemma invTeichmuller_pow_normalization
    {F : Type*} [Field F] [Fintype F] {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* F) (τ : MulChar F R) (hred : ∀ x : F, f (τ x) = x⁻¹)
    (p : ℕ) (hdvd : p ∣ Fintype.card F - 1) :
    (τ ^ ((Fintype.card F - 1) / p)) ^ p = 1 ∧
      ∀ x : Fˣ, f ((τ ^ ((Fintype.card F - 1) / p)) x)
        = ((x : F) ^ ((Fintype.card F - 1) / p))⁻¹ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hdvd, ← Fintype.card_units]
    exact τ.pow_card_eq_one
  · intro x
    rw [MulChar.pow_apply_coe, map_pow, hred, inv_pow]

/-- The integral trace Gauss sum is natural in the coefficient ring. -/
lemma integralTraceGaussSum_map
    {F A B : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [CommRing B] (g : A →+* B)
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    g (integralTraceGaussSum χ hζ) =
      integralTraceGaussSum (χ.ringHomComp g)
        (show (g ζ) ^ ell = 1 by rw [← map_pow, hζ, map_one]) := by
  change g (∑ x : F, χ x * ζ ^ (Algebra.trace (ZMod ell) F x).val) =
    ∑ x : F, (χ.ringHomComp g) x * (g ζ) ^ (Algebra.trace (ZMod ell) F x).val
  simp only [map_sum, map_mul, map_pow, MulChar.ringHomComp_apply]

/-- Valuation one for the base Gauss sum of an integral character with
Teichmüller reduction.  The coefficient-field section and the identity modulo
`I ^ 2` are constructed, not assumed. -/
lemma integralTraceGaussSum_emultiplicity_one_of_teichmuller
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDedekindDomain A] (I : Ideal A)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (τ : MulChar F A) (hne : τ ≠ 1)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, π (τ x) = x⁻¹)
    {ζ : A} (hζ : ζ ^ ell = 1) (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    emultiplicity I (Ideal.span {integralTraceGaussSum τ hζ}) = 1 := by
  have hle : ∀ a ∈ I ^ 2, π a = 0 := fun a ha =>
    (hker a).mpr (Ideal.pow_le_self two_ne_zero ha)
  let f : A ⧸ I ^ 2 →+* F := Ideal.Quotient.lift (I ^ 2) π hle
  have hfmk : ∀ a : A, f (Ideal.Quotient.mk (I ^ 2) a) = π a := fun a =>
    Ideal.Quotient.lift_mk (I ^ 2) π hle
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := hπ y
    exact ⟨Ideal.Quotient.mk (I ^ 2) a, hfmk a⟩
  have hfker : ∀ z : A ⧸ I ^ 2, f z = 0 → z ^ 2 = 0 := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hfmk a] at hz
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ((hker a).mp hz) 2)
  have hredI : ∀ x : F, f (Ideal.Quotient.mk (I ^ 2) (τ x)) = x⁻¹ := fun x => by
    rw [hfmk, hred]
  obtain ⟨ι, hι⟩ := exists_residue_section_sq I ell f hfsurj hfker τ hpow hredI
  exact integralTraceGaussSum_emultiplicity_one τ hne hζ I ι hι hmem hnot

/-- Existential form: the inverse Teichmüller character itself is constructed from
a primitive `(#F - 1)`-th root of unity in the coefficient ring. -/
lemma exists_invTeichmuller_gaussFamily_emultiplicity_one
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDedekindDomain A] (I : Ideal A)
    [CharP F ell] [CharP (A ⧸ I ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (hF : 2 < Fintype.card F)
    {μ : A} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (π μ) (Fintype.card F - 1))
    {ζ : A} (hζ : ζ ^ ell = 1) (hmem : ζ - 1 ∈ I) (hnot : ζ - 1 ∉ I ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity I (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨τ, hpow, hred, hne⟩ := exists_invTeichmullerChar F A hF π hμ hfμ
  refine ⟨τ, hpow, hred, hne, ?_⟩
  rw [gaussFamily_one]
  exact integralTraceGaussSum_emultiplicity_one_of_teichmuller I π hπ hker τ hne hpow hred
    hζ hmem hnot

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.TowerArith. -/

section
/-!
# Arithmetic of quotients of the ring of integers

Three small API lemmas used by the Stickelberger tower argument:

* `charP_quotient_pow_of_mem`: the characteristic of `A ⧸ I ^ k` is `ell` as soon as
  `ell` is a prime lying in `I ^ k` and `I ^ k` is proper;
* `absNorm_coprime_of_not_dvd`: the absolute norm of a maximal ideal of residue
  characteristic `ell` is coprime to any `n` not divisible by `ell`;
* `isPrimitiveRoot_quotient_of_not_dvd`: a primitive `n`-th root of unity in `𝓞 K` stays
  primitive modulo such a maximal ideal.
-/

namespace Catalan.Stickelberger

/-- Auxiliary: the quotient by a proper ideal containing a prime `ell` has characteristic
`ell`. -/
lemma charP_quotient_of_mem {A : Type*} [CommRing A] (J : Ideal A) (ell : ℕ)
    (hell : ell.Prime) (hJ : J ≠ ⊤) (hmem : (ell : A) ∈ J) :
    CharP (A ⧸ J) ell := by
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  refine (CharP.charP_iff_prime_eq_zero hell).mpr ?_
  rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

/-- 商环 A ⧸ I^k 的特征：ell 落在 I^k 里且 I^k ≠ ⊤ 就足够。 -/
lemma charP_quotient_pow_of_mem {A : Type*} [CommRing A] (I : Ideal A) (ell : ℕ)
    (hell : ell.Prime) (k : ℕ) (hk : I ^ k ≠ ⊤) (hmem : (ell : A) ∈ I ^ k) :
    CharP (A ⧸ I ^ k) ell :=
  charP_quotient_of_mem (I ^ k) ell hell hk hmem

/-- 极大理想的绝对范数与不被其剩余特征整除的 n 互素。 -/
lemma absNorm_coprime_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsMaximal]
    (ell n : ℕ) (hell : ell.Prime)
    (hmem : (ell : NumberField.RingOfIntegers K) ∈ I) (hdvd : ¬ ell ∣ n) :
    (Ideal.absNorm I).Coprime n := by
  obtain ⟨p, m, -, hpI, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hne : I ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have h1 : CharP (NumberField.RingOfIntegers K ⧸ I) ell :=
    charP_quotient_of_mem I ell hell hne hmem
  have h2 : CharP (NumberField.RingOfIntegers K ⧸ I) p :=
    charP_quotient_of_mem I p hp hne hpI
  have hpe : p = ell := CharP.eq _ h2 h1
  rw [hnorm, hpe]
  exact Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hell).mpr hdvd)

/-- 在整数环里，模去与 n 互素范数的极大理想保持 n 次本原单位根。 -/
lemma isPrimitiveRoot_quotient_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)) [I.IsMaximal]
    (n ell : ℕ) [NeZero n] (hell : ell.Prime)
    (hmem : (ell : NumberField.RingOfIntegers K) ∈ I) (hdvd : ¬ ell ∣ n)
    {μ : NumberField.RingOfIntegers K} (hμ : IsPrimitiveRoot μ n) :
    IsPrimitiveRoot (Ideal.Quotient.mk I μ) n :=
  hμ.idealQuotient_mk
    (Ideal.absNorm_eq_one_iff.not.mpr (Ideal.IsMaximal.ne_top inferInstance))
    (absNorm_coprime_of_not_dvd I ell n hell hmem hdvd)

end Catalan.Stickelberger
end

/- Adapted from Catalan.Stickelberger.GaussGalois. -/

section
/-! # Galois action on the integral trace Gauss sum

If a ring endomorphism `σ` of the coefficient ring fixes the character values and sends the
`ell`-th root of unity `ζ` to `ζ ^ j`, then it multiplies the Gauss sum by `χ(j)⁻¹`.  The
identity is stated multiplicatively, so no inverse and no invertibility of `χ(j)` is needed.

Consequence: if `χ ^ p = 1` then `σ` fixes the `p`-th power of the Gauss sum.  That is the
mechanism by which `g ^ p` descends from `ℚ(ζ_p, ζ_ell)` to `ℚ(ζ_p)`.
-/


noncomputable section
namespace Catalan.Stickelberger

section Twist

variable {ell : ℕ} [NeZero ell] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
  [CommRing A]

omit [Fintype F] in
/-- 把 `ζ` 换成 `ζ ^ j` 后的迹加性特征，就是原特征的 `mulShift`（位移量是 `j` 在 `F` 中的像）。 -/
lemma integralTraceAddChar_pow {ζ : A} (hζ : ζ ^ ell = 1) (j : ℕ) :
    (AddChar.zmodChar ell (show (ζ ^ j) ^ ell = 1 by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow])).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom
      = ((AddChar.zmodChar ell hζ).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom).mulShift ((j : ℕ) : F) := by
  refine AddChar.ext _ _ fun x => ?_
  rw [AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply,
    AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply]
  simp only [LinearMap.toAddMonoidHom_coe]
  -- the two traces differ by the scalar `j`
  have hcast : ((j : ℕ) : F) = algebraMap (ZMod ell) F ((j : ℕ) : ZMod ell) := by
    rw [map_natCast]
  have htrace : Algebra.trace (ZMod ell) F (((j : ℕ) : F) * x)
      = ((j : ℕ) : ZMod ell) * Algebra.trace (ZMod ell) F x := by
    rw [hcast, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [htrace]
  set t : ZMod ell := Algebra.trace (ZMod ell) F x with ht
  -- reduce both sides to the additive character `zmodChar`, where scaling is a power
  have h1 : (ζ ^ j) ^ t.val = (ζ ^ t.val) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h2 : ((j : ℕ) : ZMod ell) * t = j • t := by rw [nsmul_eq_mul]
  have h3 : ζ ^ ((j • t : ZMod ell)).val = (ζ ^ t.val) ^ j := by
    have := AddChar.map_nsmul_eq_pow (AddChar.zmodChar ell hζ) j t
    rwa [AddChar.zmodChar_apply, AddChar.zmodChar_apply] at this
  rw [h1, h2, h3]

end Twist

section Galois

variable {ell : ℕ} [hp : Fact ell.Prime] {F A : Type*} [Field F] [Fintype F]
  [Algebra (ZMod ell) F] [CharP F ell] [CommRing A]

/-- **Galois 扭转恒等式。**  `σ` 固定特征值并把 `ζ` 送到 `ζ ^ j`（`ell ∤ j`），
则它把 Gauss 和乘上 `χ(j)⁻¹`。这里写成乘法形式，故不需要 `χ(j)` 可逆。 -/
lemma integralTraceGaussSum_galois_twist
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (j : ℕ) (hj : ¬ ell ∣ j)
    (hχ : ∀ x : F, σ (χ x) = χ x) (hσζ : σ ζ = ζ ^ j) :
    χ ((j : ℕ) : F) * σ (integralTraceGaussSum χ hζ) = integralTraceGaussSum χ hζ := by
  classical
  have hjF : ((j : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F ell j]
    exact hj
  -- σ pushed through the sum gives the Gauss sum with base `ζ ^ j`
  have hpush : σ (integralTraceGaussSum χ hζ)
      = integralTraceGaussSum χ (show (ζ ^ j) ^ ell = 1 by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]) := by
    simp only [integralTraceGaussSum, gaussSum, map_sum, map_mul, map_pow,
      AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hχ x, hσζ]
  rw [hpush]
  -- and that Gauss sum is the mulShift one
  have hshift : integralTraceGaussSum χ (show (ζ ^ j) ^ ell = 1 by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow])
      = gaussSum χ (((AddChar.zmodChar ell hζ).compAddMonoidHom
          (Algebra.trace (ZMod ell) F).toAddMonoidHom).mulShift ((j : ℕ) : F)) := by
    rw [integralTraceGaussSum, integralTraceAddChar_pow hζ j]
  rw [hshift]
  have := gaussSum_mulShift χ ((AddChar.zmodChar ell hζ).compAddMonoidHom
    (Algebra.trace (ZMod ell) F).toAddMonoidHom) (Units.mk0 ((j : ℕ) : F) hjF)
  simpa only [Units.val_mk0, integralTraceGaussSum] using this

/-- **`p` 次幂被固定。**  若 `χ ^ p = 1`，则扭转因子的 `p` 次幂是 1，于是 `σ` 固定 `g ^ p`。
这正是 `g ^ p` 从 `ℚ(ζ_p, ζ_ell)` 降到 `ℚ(ζ_p)` 的机制。 -/
lemma integralTraceGaussSum_pow_fixed
    (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (j : ℕ) (hj : ¬ ell ∣ j) (P : ℕ)
    (hχP : ∀ x : F, x ≠ 0 → (χ x) ^ P = 1)
    (hχ : ∀ x : F, σ (χ x) = χ x) (hσζ : σ ζ = ζ ^ j) :
    σ ((integralTraceGaussSum χ hζ) ^ P) = (integralTraceGaussSum χ hζ) ^ P := by
  have hjF : ((j : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F ell j]
    exact hj
  have htwist := integralTraceGaussSum_galois_twist χ hζ σ j hj hχ hσζ
  have hpow : (χ ((j : ℕ) : F)) ^ P * (σ (integralTraceGaussSum χ hζ)) ^ P
      = (integralTraceGaussSum χ hζ) ^ P := by
    rw [← mul_pow, htwist]
  rw [map_pow]
  rwa [hχP _ hjF, one_mul] at hpow

end Galois

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Descent. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

/-- Galois 下降：被 `Gal(L/K)` 全体固定的元素来自 `K`。 -/
lemma exists_algebraMap_eq_of_forall_fixed
    (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (x : L) (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    ∃ y : K, algebraMap K L y = x := by
  have hx' : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact hx σ
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hx'
  exact hx'

/-- 整性下降：若 `y : K` 在 `L` 中的像是代数整数，则 `y` 本身是代数整数。 -/
lemma isIntegral_of_algebraMap_isIntegral
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (y : K) (hx : IsIntegral ℤ (algebraMap K L y)) :
    IsIntegral ℤ y := by
  exact IsIntegral.tower_bot (algebraMap K L).injective hx

/-- 合起来：`𝓞 L` 中被 `Gal(L/K)` 全体固定的元素来自 `𝓞 K`。 -/
lemma exists_ringOfIntegers_of_forall_fixed
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    (x : 𝓞 L) (hx : ∀ σ : L ≃ₐ[K] L, σ (x : L) = (x : L)) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = x := by
  have hfd : FiniteDimensional K L := inferInstance
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_forall_fixed K L (x : L) hx
  have hy_int : IsIntegral ℤ (algebraMap K L y) := by
    rw [hy]
    exact RingOfIntegers.isIntegral_coe x
  have hy' : IsIntegral ℤ y := isIntegral_of_algebraMap_isIntegral K L y hy_int
  refine ⟨⟨y, hy'⟩, ?_⟩
  apply RingOfIntegers.ext
  change algebraMap K L y = (x : L)
  exact hy

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.RootDescent. -/

section
/-! # Root-of-unity facts for Galois descent

* `exists_algebraMap_eq_of_pow_eq_one`: if the base field already contains a primitive `p`-th
  root of unity, every `p`-th root of unity upstairs comes from the base.  This is what makes
  the order-`p` character values fixed by `Gal(L/K)`.
* `exists_pow_eq_of_isPrimitiveRoot`: a ring endomorphism that is injective sends a primitive
  `ell`-th root of unity to `ζ ^ j` with `ell ∤ j`.  This supplies the hypothesis `hσζ` of
  `integralTraceGaussSum_galois_twist`.
-/


noncomputable section
namespace Catalan.Stickelberger

/-- 若基域已含 `p` 次本原单位根，则上层的每个 `p` 次单位根都来自基域。 -/
lemma exists_algebraMap_eq_of_pow_eq_one
    (p : ℕ) [NeZero p] (K L : Type*) [Field K] [Field L] [Algebra K L]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (x : L) (hx : x ^ p = 1) :
    ∃ y : K, algebraMap K L y = x := by
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) p :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one hx
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

/-- 单射环同态把 `ell` 次本原单位根送到 `ζ ^ j`，且 `ell ∤ j`。 -/
lemma exists_pow_eq_of_isPrimitiveRoot
    {ell : ℕ} (hell : 1 < ell) {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (σ : A →+* A) (hσ : Function.Injective σ) :
    ∃ j : ℕ, ¬ ell ∣ j ∧ σ ζ = ζ ^ j := by
  have : NeZero ell := ⟨by omega⟩
  have hpow : (σ ζ) ^ ell = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨j, hjlt, hj⟩ := hζ.eq_pow_of_pow_eq_one hpow
  refine ⟨j, ?_, hj.symm⟩
  intro hdvd
  -- `ell ∣ j` together with `j < ell` forces `j = 0`, i.e. `σ ζ = 1 = σ 1`
  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hjlt
  rw [hj0, pow_zero] at hj
  have h1 : σ ζ = σ 1 := by rw [← hj, map_one]
  exact hζ.ne_one hell (hσ h1)


section Combine

open NumberField

variable (p ell : ℕ) [hp : Fact ell.Prime]
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L]

omit [IsScalarTower ℚ K L] in
/-- **Gauss 和的 `p` 次幂被 `Gal(L/K)` 的每个元素固定。**

两个假设都是在调用处兑现的：`hχp` 说特征的值是 `p` 次单位根（阶 `p` 特征自动满足），
`hχK` 说这些值来自 `𝓞 K`（由 `exists_algebraMap_eq_of_pow_eq_one` 给出，因为 `K ⊇ μ_p`）。 -/
lemma gaussSum_pow_fixed_of_algEquiv
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell) (hell : 1 < ell)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x)
    (σ : L ≃ₐ[K] L) :
    (galRestrict (𝓞 K) K L (𝓞 L) σ) ((integralTraceGaussSum χ hζ.pow_eq_one) ^ p)
      = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p := by
  set s := galRestrict (𝓞 K) K L (𝓞 L) σ with hs
  have hinj : Function.Injective (s : 𝓞 L → 𝓞 L) := s.injective
  -- `s` sends the root of unity to a power with exponent prime to `ell`
  obtain ⟨j, hj, hsz⟩ :=
    exists_pow_eq_of_isPrimitiveRoot hell hζ (s : 𝓞 L →+* 𝓞 L) hinj
  -- `s` fixes the character values, because they come from `𝓞 K`
  have hfix : ∀ x : F, (s : 𝓞 L →+* 𝓞 L) (χ x) = χ x := by
    intro x
    obtain ⟨y, hy⟩ := hχK x
    rw [← hy]
    exact s.commutes y
  exact integralTraceGaussSum_pow_fixed χ hζ.pow_eq_one (s : 𝓞 L →+* 𝓞 L) j hj p hχp hfix hsz

/-- **Gauss 和的 Galois 下降。** 阶 `p` 特征的 Gauss 和，其 `p` 次幂来自 `𝓞 K`。

这把 `integralTraceGaussSum_pow_fixed`（每个 `σ` 固定 `g ^ p`）与 Galois 下降
（被全体固定 ⟹ 来自 `𝓞 K`）接了起来。两个假设在调用处兑现：`hχp` 对阶 `p` 特征自动成立，
`hχK` 由 `exists_algebraMap_eq_of_pow_eq_one` 给出（因为 `K` 含 `μ_p`）。 -/
lemma exists_ringOfIntegers_gaussSum_pow [IsGalois K L]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell) (hell : 1 < ell)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y
      = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p := by
  refine exists_ringOfIntegers_of_forall_fixed K L _ fun σ => ?_
  have hfix := gaussSum_pow_fixed_of_algEquiv p ell K L χ hζ hell hχp hχK σ
  have := congrArg (algebraMap (𝓞 L) L) hfix
  rwa [algebraMap_galRestrict_apply] at this

omit [NumberField K] [NumberField L] [IsScalarTower ℚ K L] in
/-- `𝓞 L` 中的 `p` 次单位根来自 `𝓞 K`（只要 `K` 含 `p` 次本原单位根）。
这正是上一条定理 `hχK` 假设的兑现方式。 -/
lemma exists_ringOfIntegers_of_pow_eq_one [NeZero p]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    (x : 𝓞 L) (hx : x ^ p = 1) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = x := by
  have hxL : (x : L) ^ p = 1 := by
    rw [← map_pow, hx, map_one]
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_pow_eq_one p K L hζK (x : L) hxL
  have hy_int : IsIntegral ℤ y :=
    isIntegral_of_algebraMap_isIntegral K L y (by rw [hy]; exact RingOfIntegers.isIntegral_coe x)
  refine ⟨⟨y, hy_int⟩, ?_⟩
  apply RingOfIntegers.ext
  change algebraMap K L y = (x : L)
  exact hy

end Combine

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.CharacterBridge. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

/-- Reduction is injective on roots of a fixed order when a primitive root stays primitive. -/
lemma eq_of_map_eq_of_pow_eq_one
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {p : ℕ} [NeZero p] (π : A →+* B) {μ : A}
    (hμ : IsPrimitiveRoot μ p) (hπμ : IsPrimitiveRoot (π μ) p)
    {x y : A} (hx : x ^ p = 1) (hy : y ^ p = 1) (hxy : π x = π y) : x = y := by
  obtain ⟨i, hi, hxi⟩ := hμ.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, hyj⟩ := hμ.eq_pow_of_pow_eq_one hy
  have he : (π μ) ^ i = (π μ) ^ j := by simpa [← map_pow, hxi, hyj] using hxy
  rw [← hxi, ← hyj, hπμ.pow_inj hi hj he]

/-- An order-p character constructed downstairs is the normalized member of the upstairs family. -/
lemma exists_baseChar_eq_invTeichmuller_pow
    (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsCyclotomicExtension {p} ℚ K]
    {F : Type*} [Field F] [Fintype F]
    (π : 𝓞 L →+* F) (hdiv : p ∣ Fintype.card F - 1)
    (hμ : IsPrimitiveRoot (π (algebraMap (𝓞 K) (𝓞 L) (Catalan.ζ_spec p K).toInteger)) p)
    (τ : MulChar F (𝓞 L)) (hred : ∀ x : F, π (τ x) = x⁻¹) :
    ∃ χ : MulChar F (𝓞 K), orderOf χ = p ∧
      χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ ((Fintype.card F - 1) / p) := by
  have instLocal1 : NeZero p := ⟨hp.out.ne_zero⟩
  let μ := (Catalan.ζ_spec p K).toInteger
  let μL := algebraMap (𝓞 K) (𝓞 L) μ
  have hμL : IsPrimitiveRoot μL p :=
    (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot.map_of_injective
      (RingOfIntegers.algebraMap.injective K L)
  obtain ⟨ψ, hψ, hn⟩ := Catalan.exists_normalized_powerResidueChar F (𝓞 K) p hdiv
    (π.comp (algebraMap (𝓞 K) (𝓞 L))) (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot hμ
  let χ := ψ⁻¹
  have hχord : orderOf χ = p := by simpa [χ] using hψ
  refine ⟨χ, hχord, ?_⟩
  have hχpow : χ ^ p = 1 := hχord ▸ pow_orderOf_eq_one χ
  have ht := (invTeichmuller_pow_normalization π τ hred p hdiv).1
  apply MulChar.ext
  intro u
  apply eq_of_map_eq_of_pow_eq_one π hμL hμ
  · rw [MulChar.ringHomComp_apply, ← map_pow]
    have hu := DFunLike.congr_fun hχpow (u : F)
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe, map_one] using
      congrArg (algebraMap (𝓞 K) (𝓞 L)) hu
  · have hu := DFunLike.congr_fun ht (u : F)
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using hu
  · rw [MulChar.ringHomComp_apply]
    change (π.comp (algebraMap (𝓞 K) (𝓞 L))) (ψ⁻¹ (u : F)) = _
    rw [MulChar.inv_apply']
    have hninv := hn u⁻¹
    simp only [Units.val_inv_eq_inv_val, inv_pow] at hninv
    rw [hninv]
    exact (invTeichmuller_pow_normalization π τ hred p hdiv).2 u |>.symm

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.GaussIdentities. -/

section
noncomputable section
open scoped BigOperators

namespace Catalan.Stickelberger

private lemma integralTraceAddChar_primitive {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    ((AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom).IsPrimitive := by
  letI : CharP F ell := (Algebra.charP_iff (ZMod ell) F ell).mp inferInstance
  have hchar : ringChar F = ell := ringChar.eq F ell
  subst ell
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  apply AddChar.ne_one_iff.mpr
  refine ⟨a, fun hf => ha ?_⟩
  exact (AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hζ).zmod_char_eq_one_iff
    (ringChar F) (Algebra.trace (ZMod (ringChar F)) F a) |>.mp hf

/-- The prime-field trace is Frobenius invariant. -/
lemma integralTraceGaussSum_trace_frobenius {ell : ℕ} [Fact ell.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (x : F) :
    Algebra.trace (ZMod ell) F (x ^ ell) = Algebra.trace (ZMod ell) F x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    (Algebra.trace_eq_of_algEquiv
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod ell) F) x)

/-- Raising to the residue characteristic is bijective on a finite field. -/
lemma integralTraceGaussSum_pow_bijective {ell : ℕ} [Fact ell.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell] :
    Function.Bijective (fun x : F => x ^ ell) := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod ell) F).bijective

/-- 零指标：平凡乘性特征的 Gauss 和等于 −1。 -/
lemma integralTraceGaussSum_one {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    integralTraceGaussSum (1 : MulChar F A) hζ.pow_eq_one = -1 := by
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hp : ψ.IsPrimitive := integralTraceAddChar_primitive hζ
  have hψ : ψ ≠ 1 := by
    simpa only [AddChar.mulShift_one] using hp one_ne_zero
  change gaussSum (1 : MulChar F A) ψ = -1
  exact gaussSum_one_left hψ

/-- Frobenius 不变性：ell 次特征幂的 Gauss 和与原特征的相同。 -/
lemma integralTraceGaussSum_pow_char {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CommRing A] (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    integralTraceGaussSum (χ ^ ell) hζ = integralTraceGaussSum χ hζ := by
  classical
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hχpow (x : F) : (χ ^ ell) x = χ (x ^ ell) := by
    rw [χ.pow_apply' (Fact.out : ell.Prime).ne_zero, ← map_pow]
  have hψpow (x : F) : ψ (x ^ ell) = ψ x := by
    change ζ ^ (Algebra.trace (ZMod ell) F (x ^ ell)).val =
      ζ ^ (Algebra.trace (ZMod ell) F x).val
    rw [integralTraceGaussSum_trace_frobenius]
  have hbij : Function.Bijective (fun x : F => x ^ ell) :=
    integralTraceGaussSum_pow_bijective
  change (∑ x : F, (χ ^ ell) x * ψ x) = ∑ x : F, χ x * ψ x
  calc
    (∑ x : F, (χ ^ ell) x * ψ x) =
        ∑ x : F, χ (x ^ ell) * ψ (x ^ ell) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hχpow x, ← hψpow x]
    _ = ∑ x : F, χ x * ψ x :=
      Fintype.sum_bijective _ hbij _ _ (fun x => rfl)

/-- 互补配对：非平凡特征与其逆的 Gauss 和之积为 χ(−1)·#F。 -/
lemma integralTraceGaussSum_mul_inv {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ : MulChar F A) (hχ : χ ≠ 1)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    integralTraceGaussSum χ hζ.pow_eq_one * integralTraceGaussSum χ⁻¹ hζ.pow_eq_one
      = χ (-1) * Fintype.card F := by
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hp : ψ.IsPrimitive := integralTraceAddChar_primitive hζ
  have hcore : gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * Fintype.card F := by
    rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ, mul_left_comm,
      gaussSum_mul_gaussSum_eq_card hχ hp, MulChar.inv_apply', inv_neg_one]
  simpa only [integralTraceGaussSum, ψ] using hcore

/-- Gauss 和的 `p` 次幂与互补者的 `p` 次幂之积是 `ell ^ (f * p)`。
这给出理想分解所需的范数条件：只有 `ell` 上方的素理想能整除。
-/
lemma integralTraceGaussSum_pow_mul_inv_pow
    {ell : ℕ} [Fact ell.Prime] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ : MulChar F A) (hχ : χ ≠ 1)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (p f : ℕ) (hcard : Fintype.card F = ell ^ f) (hχp : (χ (-1)) ^ p = 1) :
    (integralTraceGaussSum χ hζ.pow_eq_one) ^ p
        * (integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p
      = (ell : A) ^ (f * p) := by
  have hcardpow : ((Fintype.card F : ℕ) : A) = (ell : A) ^ f := by
    rw [hcard, Nat.cast_pow]
  calc
    (integralTraceGaussSum χ hζ.pow_eq_one) ^ p
        * (integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p =
        (integralTraceGaussSum χ hζ.pow_eq_one *
          integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p := by
            rw [mul_pow]
    _ = (χ (-1) * Fintype.card F) ^ p := by
      rw [integralTraceGaussSum_mul_inv χ hχ hζ]
    _ = (χ (-1)) ^ p * ((Fintype.card F : ℕ) : A) ^ p := by
      rw [mul_pow]
    _ = ((Fintype.card F : ℕ) : A) ^ p := by
      rw [hχp, one_mul]
    _ = ((ell : A) ^ f) ^ p := by
      rw [hcardpow]
    _ = (ell : A) ^ (f * p) := by
      rw [pow_mul]

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.ValuesBridge. -/

section
noncomputable section
namespace Catalan.Stickelberger

/-- 积分迹 Gauss 和的 Jacobi 关系。 -/
lemma integralTraceGaussSum_mul_jacobiSum {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ φ : MulChar F A) (hχφ : χ * φ ≠ 1)
    {ζ : A} (hζ : ζ ^ ell = 1) :
    integralTraceGaussSum (χ * φ) hζ * jacobiSum χ φ
      = integralTraceGaussSum χ hζ * integralTraceGaussSum φ hζ := by
  change gaussSum (χ * φ) _ * jacobiSum χ φ = gaussSum χ _ * gaussSum φ _
  exact jacobiSum_mul_nontrivial hχφ _

/-- Gauss 家族的整除形式次可加性。 -/
lemma gaussFamily_dvd_mul {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (a c : ℕ) (h : τ ^ (a + c) ≠ 1) :
    gaussFamily τ hζ (a + c) ∣ gaussFamily τ hζ a * gaussFamily τ hζ c := by
  have hne : τ ^ a * τ ^ c ≠ 1 := by
    simpa [pow_add] using h
  have hrel := integralTraceGaussSum_mul_jacobiSum (τ ^ a) (τ ^ c) hne hζ
  refine ⟨jacobiSum (τ ^ a) (τ ^ c), ?_⟩
  simpa [gaussFamily, pow_add] using hrel.symm

/-- 零指标：家族第 0 项是 −1。 -/
lemma gaussFamily_zero {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    gaussFamily τ hζ.pow_eq_one 0 = -1 := by
  simp only [gaussFamily, pow_zero]
  exact integralTraceGaussSum_one hζ

/-- Frobenius 不变性：指标乘 ell 不改变家族成员。 -/
lemma gaussFamily_natCast_mul {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) (a : ℕ) :
    gaussFamily τ hζ (ell * a) = gaussFamily τ hζ a := by
  change integralTraceGaussSum (τ ^ (ell * a)) hζ =
    integralTraceGaussSum (τ ^ a) hζ
  rw [Nat.mul_comm, pow_mul]
  exact integralTraceGaussSum_pow_char (τ ^ a) hζ

/-- 以 `x⁻¹` 为约化的特征，其阶恰为 `#F − 1`。 -/
lemma orderOf_eq_card_sub_one_of_inv_reduction
    {F A : Type*} [Field F] [Fintype F] [CommRing A] [IsDomain A]
    (f : A →+* F) (τ : MulChar F A)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, f (τ x) = x⁻¹) :
    orderOf τ = Fintype.card F - 1 := by
  have hτne (x : F) (hx : x ≠ 0) : τ x ≠ 0 := by
    intro h
    have hz : x⁻¹ = 0 := by
      rw [← hred x, h, map_zero]
    exact (inv_ne_zero hx) hz
  have hpow_sub (x : F) (hx : x ≠ 0) :
      (τ x) ^ (Fintype.card F - 1) = 1 := by
    apply mul_right_cancel₀ (hτne x hx)
    rw [one_mul, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)]
    exact hpow x
  have hτorder : τ ^ (Fintype.card F - 1) = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact hpow_sub (x : F) (Units.ne_zero x)
  have hupper : orderOf τ ∣ Fintype.card F - 1 :=
    orderOf_dvd_of_pow_eq_one hτorder
  have hunitpow : ∀ x : Fˣ, x ^ orderOf τ = 1 := by
    intro x
    have hτval : (τ (x : F)) ^ orderOf τ = 1 := by
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
        congrArg (fun χ : MulChar F A => χ (x : F)) (pow_orderOf_eq_one τ)
    have hinv : ((x : F)⁻¹) ^ orderOf τ = 1 := by
      simpa only [map_pow, hred, map_one] using congrArg f hτval
    have hxpow : (x : F) ^ orderOf τ = 1 := by
      simpa only [inv_pow, inv_inv, inv_one] using congrArg Inv.inv hinv
    exact Units.ext hxpow
  have hlower : Fintype.card F - 1 ∣ orderOf τ :=
    (FiniteField.forall_pow_eq_one_iff F (orderOf τ)).mp hunitpow
  exact Nat.dvd_antisymm hupper hlower

/-- 互补配对的元素形式。 -/
lemma gaussFamily_mul_complement {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hord : orderOf τ = Fintype.card F - 1)
    (a : ℕ) (ha : 0 < a) (ha' : a < Fintype.card F - 1) :
    gaussFamily τ hζ.pow_eq_one a * gaussFamily τ hζ.pow_eq_one (Fintype.card F - 1 - a)
      = (τ ^ a) (-1) * (Fintype.card F : A) := by
  have hτorder : τ ^ (Fintype.card F - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one τ
  have hchar_ne : τ ^ a ≠ 1 := by
    intro hchar
    have hdvd : orderOf τ ∣ a := orderOf_dvd_of_pow_eq_one hchar
    rw [hord] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt ha ha') hdvd
  have hprod : τ ^ a * τ ^ (Fintype.card F - 1 - a) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' ha'.le, hτorder]
  have hinv : τ ^ (Fintype.card F - 1 - a) = (τ ^ a)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  unfold gaussFamily
  rw [hinv]
  exact integralTraceGaussSum_mul_inv (τ ^ a) hchar_ne hζ

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.DigitValuation. -/

section
/-!
Arithmetic prerequisites for the Gauss valuation formula. The valuation hypotheses
were identified by reading xroblot/SKW, `SKW/Stickelberger/valGauss.lean`, revision
4db8676808a63d892a8f36ead11308ca8dd58520. The proofs here were independently written:
the exact-value step uses digit complementation. No SKW module is imported.
-/

namespace Catalan.Stickelberger

/-- The digit sum obeys Euclidean division even at zero. -/
lemma digitSum_div (b n : ℕ) (hb : 1 < b) :
    (b.digits n).sum = n % b + (b.digits (n / b)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_eq_cons_digits_div hb hn, List.sum_cons]

/-- Complementing a number in an `f`-digit block complements every digit. -/
lemma digitSum_complement (b f n : ℕ) (hb : 1 < b) (hn : n < b ^ f) :
    (b.digits n).sum + (b.digits (b ^ f - 1 - n)).sum = f * (b - 1) := by
  induction f generalizing n with
  | zero =>
      have : n = 0 := by simpa using hn
      simp [this]
  | succ f ih =>
      have hb0 : 0 < b := by omega
      have hpow : 0 < b ^ f := Nat.pow_pos hb0
      have hr : n % b < b := Nat.mod_lt n hb0
      have hq : n / b < b ^ f := by
        apply (Nat.div_lt_iff_lt_mul hb0).mpr
        simpa [Nat.pow_succ] using hn
      have hdecomp := Nat.mod_add_div n b
      have hc : b ^ (f + 1) - 1 - n =
          (b - 1 - n % b) + b * (b ^ f - 1 - n / b) := by
        rw [Nat.pow_succ]
        have hq' : n / b ≤ b ^ f - 1 := by omega
        have hr' : n % b ≤ b - 1 := by omega
        have hA := Nat.sub_add_cancel hq'
        have hB := Nat.sub_add_cancel hr'
        have hC := Nat.sub_add_cancel (show 1 ≤ b ^ f by omega)
        have hD := Nat.sub_add_cancel (show 1 ≤ b by omega)
        have hE := Nat.sub_add_cancel (show 1 ≤ b ^ f * b by nlinarith)
        have hF := Nat.sub_add_cancel (show n ≤ b ^ f * b - 1 by
          rw [Nat.pow_succ] at hn
          omega)
        nlinarith
      have hsmall : b - 1 - n % b < b := by omega
      rw [digitSum_div b n hb, digitSum_div b (b ^ (f + 1) - 1 - n) hb, hc]
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall,
        Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hsmall, zero_add]
      have hi := ih (n / b) hq
      rw [Nat.succ_mul]
      omega

/-- Frobenius invariance and subadditivity bound a normalized valuation by digit sum. -/
lemma valuation_le_digitSum (v : ℕ → ℕ) (b : ℕ)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a) (n : ℕ) :
    v n ≤ (b.digits n).sum := by
  have hlinear : ∀ a, v a ≤ a := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
        have := hadd a 1
        omega
  have hlist : ∀ ds : List ℕ, v (Nat.ofDigits b ds) ≤ ds.sum := by
    intro ds
    induction ds with
    | nil => simpa using hzero.le
    | cons d ds ih =>
        rw [Nat.ofDigits_cons, List.sum_cons]
        exact (hadd _ _).trans (Nat.add_le_add (hlinear d) (by simpa [hfrob] using ih))
  simpa only [Nat.ofDigits_digits] using hlist (b.digits n)

/-- The arithmetic part of Stickelberger's valuation argument.
The four valuation identities are explicit inputs; this does not construct a Gauss sum. -/
lemma valuation_eq_digitSum (v : ℕ → ℕ) (b f : ℕ) (hb : 1 < b)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a)
    (hpair : ∀ a, 0 < a → a < b ^ f - 1 →
      v a + v (b ^ f - 1 - a) = f * (b - 1))
    (n : ℕ) (hn : n < b ^ f - 1) :
    v n = (b.digits n).sum := by
  by_cases hn0 : n = 0
  · simp [hn0, hzero]
  · have h1 := valuation_le_digitSum v b hzero hone hadd hfrob n
    have h2 := valuation_le_digitSum v b hzero hone hadd hfrob (b ^ f - 1 - n)
    have h3 := digitSum_complement b f n hb (by omega)
    have h4 := hpair n (by omega) hn
    omega

/-- Extended-natural valuations have the same digit bound, which also proves finiteness. -/
lemma enatValuation_le_digitSum (v : ℕ → ℕ∞) (b : ℕ)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a) (n : ℕ) :
    v n ≤ ((b.digits n).sum : ℕ) := by
  have hlinear : ∀ a, v a ≤ (a : ℕ∞) := by
    intro a
    induction a with
    | zero => simpa using hzero.le
    | succ a ih =>
        exact (hadd a 1).trans (by simpa using add_le_add ih hone)
  have hlist : ∀ ds : List ℕ, v (Nat.ofDigits b ds) ≤ (ds.sum : ℕ∞) := by
    intro ds
    induction ds with
    | nil => simpa using hzero.le
    | cons d ds ih =>
        rw [Nat.ofDigits_cons, List.sum_cons, Nat.cast_add]
        exact (hadd _ _).trans (add_le_add (hlinear d) (by simpa [hfrob] using ih))
  simpa only [Nat.ofDigits_digits] using hlist (b.digits n)

/-- An `emultiplicity`-compatible version of the arithmetic valuation criterion. -/
lemma enatValuation_eq_digitSum (v : ℕ → ℕ∞) (b f : ℕ) (hb : 1 < b)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a)
    (hpair : ∀ a, 0 < a → a < b ^ f - 1 →
      v a + v (b ^ f - 1 - a) = (f * (b - 1) : ℕ))
    (n : ℕ) (hn : n < b ^ f - 1) :
    v n = ((b.digits n).sum : ℕ) := by
  have hfinite : ∀ a, v a ≠ ⊤ := fun a ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (enatValuation_le_digitSum v b hzero hone hadd hfrob a)
  have hz : (v 0).toNat = 0 := by simp [hzero]
  have ho : (v 1).toNat ≤ 1 := ENat.toNat_le_of_le_natCast (by simpa using hone)
  have ha : ∀ a c, (v (a + c)).toNat ≤ (v a).toNat + (v c).toNat := by
    intro a c
    have h := ENat.toNat_le_toNat (hadd a c) (by simp [hfinite a, hfinite c])
    simpa only [ENat.toNat_add (hfinite a) (hfinite c)] using h
  have hf : ∀ a, (v (b * a)).toNat = (v a).toNat := fun a ↦ congrArg ENat.toNat (hfrob a)
  have hp : ∀ a, 0 < a → a < b ^ f - 1 →
      (v a).toNat + (v (b ^ f - 1 - a)).toNat = f * (b - 1) := by
    intro a ha hlt
    have h := congrArg ENat.toNat (hpair a ha hlt)
    simpa only [ENat.toNat_add (hfinite a) (hfinite _), ENat.toNat_natCast] using h
  have he := valuation_eq_digitSum (fun a ↦ (v a).toNat) b f hb hz ho ha hf hp n hn
  calc
    v n = ((v n).toNat : ℕ∞) := (ENat.natCast_toNat (hfinite n)).symm
    _ = ((b.digits n).sum : ℕ) := congrArg (fun a : ℕ ↦ (a : ℕ∞)) he

end Catalan.Stickelberger
end

/- Adapted from Catalan.Stickelberger.WittTower. -/

section
/-
Witt vector tower over a finite residue field.

Deliverable for the Catalan / Mihăilescu formalization: a concrete henselian
local ring with prescribed finite residue field, namely the ring of Witt
vectors `WittVector ell F`.

Self-contained: imports only Mathlib.
-/

noncomputable section

namespace Catalan.Stickelberger

open WittVector

/-! ### Instances available for `WittVector ell F` with `F` finite of characteristic `ell`

`F` finite + reduced gives `PerfectRing F ell`
(`PerfectRing.ofFiniteOfIsReduced`), which unlocks both
`WittVector.isDiscreteValuationRing` and `WittVector.isAdicCompleteIdealSpanP`.
-/

section

variable (ell : ℕ) [hp : Fact ell.Prime]
variable (F : Type*) [Field F] [Fintype F] [CharP F ell]

/-- The maximal ideal of `WittVector ell F` is the kernel of the constant-coefficient map,
i.e. the ideal generated by `ell`. -/
lemma wittVector_span_eq_maximalIdeal :
    Ideal.span {(ell : WittVector ell F)} = IsLocalRing.maximalIdeal (WittVector ell F) := by
  rw [← WittVector.ker_constantCoeff]
  exact IsLocalRing.ker_eq_maximalIdeal
    (WittVector.constantCoeff : WittVector ell F →+* F) (WittVector.constantCoeff_surjective ell)

end

/-- The Witt vector ring over a finite field is a henselian local ring. -/
lemma wittVector_henselianLocalRing (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    HenselianLocalRing (WittVector ell F) := by
  have hmax := wittVector_span_eq_maximalIdeal ell F
  refine { __ := (inferInstance : IsLocalRing (WittVector ell F)), is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  obtain ⟨a, ha₁, ha₂⟩ :=
    HenselianRing.is_henselian (I := Ideal.span {(ell : WittVector ell F)}) f hf a₀
      (by rw [hmax]; exact h₁) (h₂.map _)
  exact ⟨a, ha₁, by rwa [← hmax]⟩

/-- It is also a Dedekind domain, through the discrete valuation ring instance. -/
lemma wittVector_isDedekindDomain (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    IsDedekindDomain (WittVector ell F) :=
  inferInstance

/-- The residue map is a surjective ring homomorphism with kernel the maximal ideal. -/
lemma wittVector_residue_hom (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    ∃ π : WittVector ell F →+* F, Function.Surjective π ∧
      ∀ a : WittVector ell F, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal (WittVector ell F) := by
  refine ⟨WittVector.constantCoeff, WittVector.constantCoeff_surjective ell, fun a => ?_⟩
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, wittVector_span_eq_maximalIdeal ell F]

/-- The residue map of `wittVector_residue_hom` is the 0th ghost component. -/
lemma wittVector_constantCoeff_eq_ghostComponent_zero (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] (a : WittVector ell F) :
    (WittVector.constantCoeff a : F) = WittVector.ghostComponent 0 a := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_zero]

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Tower. -/

section
/-! # Lifting roots of unity by Hensel's lemma

The Teichmüller family of `Catalan/Stickelberger/Teichmuller.lean` needs a
primitive `(#F - 1)`-th root of unity in the coefficient ring `A`, together with
the fact that it stays primitive after reduction.  Both are produced here for any
henselian local ring with finite residue field, which avoids computing residue
degrees in a cyclotomic tower.
-/


noncomputable section
namespace Catalan.Stickelberger

open Polynomial

/-- A generator of the unit group of a finite field is a primitive
`(#F - 1)`-th root of unity. -/
lemma exists_isPrimitiveRoot_card_sub_one (F : Type*) [Field F] [Fintype F] :
    ∃ g : F, IsPrimitiveRoot g (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : orderOf g = Fintype.card F - 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using hg
  refine ⟨(g : F), ?_, ?_⟩
  · have h1 : g ^ (Fintype.card F - 1) = 1 := by rw [← hg']; exact pow_orderOf_eq_one g
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
  · intro l hl
    rw [← hg']
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hl

/-- **Hensel lifting of the full group of roots of unity.**  In a henselian local
ring whose residue field is finite, a generator of the residue unit group lifts to
a primitive `(#F - 1)`-th root of unity.  This supplies both primitive-root
premises of the Teichmüller family. -/
lemma exists_primitiveRoot_of_henselian
    {A : Type*} [CommRing A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) :
    ∃ μ : A, IsPrimitiveRoot μ (Fintype.card F - 1) ∧
      IsPrimitiveRoot (π μ) (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := exists_isPrimitiveRoot_card_sub_one F
  obtain ⟨a₀, ha₀⟩ := hπ g
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : Fintype.card F - 1 ≠ 0 := by omega
  -- the residue of the derivative is `-1` times a unit, hence nonzero
  have hgne : g ≠ 0 := hg.ne_zero hn
  have hcast : ((Fintype.card F - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub hcard.le, Nat.cast_one, Nat.cast_card_eq_zero, zero_sub]
  set n := Fintype.card F - 1 with hndef
  set f : A[X] := X ^ n - 1 with hfdef
  have hmonic : f.Monic := by
    have : f = X ^ n - C (1 : A) := by rw [hfdef, map_one]
    rw [this]; exact monic_X_pow_sub_C 1 hn
  have heval : f.eval a₀ ∈ IsLocalRing.maximalIdeal A := by
    apply (hker _).mp
    rw [hfdef]
    simp only [eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, ha₀]
    rw [hg.pow_eq_one, sub_self]
  have hderiv : f.derivative.eval a₀ = (n : A) * a₀ ^ (n - 1) := by
    rw [hfdef]
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X]
  have hunit : IsUnit (f.derivative.eval a₀) := by
    rw [hderiv, ← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 := (hker _).mpr hmem
    rw [map_mul, map_pow, ha₀, map_natCast, hndef, hcast] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact one_ne_zero (neg_eq_zero.mp h)
    · exact hgne (pow_eq_zero_iff'.mp h).1
  obtain ⟨μ, hroot, hclose⟩ := HenselianLocalRing.is_henselian f hmonic a₀ heval hunit
  have hμpow : μ ^ n = 1 := by
    have := hroot
    rw [IsRoot, hfdef] at this
    simp only [eval_sub, eval_pow, eval_X, eval_one] at this
    exact sub_eq_zero.mp this
  have hπμ : π μ = g := by
    have h0 := (hker _).mpr hclose
    rw [map_sub, ha₀, sub_eq_zero] at h0
    exact h0
  refine ⟨μ, ⟨hμpow, ?_⟩, ?_⟩
  · intro l hl
    apply hg.dvd_of_pow_eq_one
    rw [← hπμ, ← map_pow, hl, map_one]
  · rw [hπμ]; exact hg

/-- **Gauss-sum valuation theorem.** For a henselian local Dedekind domain with finite
residue field, the base Gauss sum of the inverse Teichmüller character has ideal
valuation one.  Compared with `exists_invTeichmuller_gaussFamily_emultiplicity_one`
the two primitive-root premises are gone: only the ramification data of the tower
(`CharP (A ⧸ I ^ 2) ell`, `ζ - 1 ∈ I`, `ζ - 1 ∉ I ^ 2`) and `2 < #F` remain. -/
lemma exists_gaussFamily_emultiplicity_one_of_henselian
    {ell : ℕ} [Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CharP (A ⧸ (IsLocalRing.maximalIdeal A) ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F)
    {ζ : A} (hζ : ζ ^ ell = 1)
    (hmem : ζ - 1 ∈ IsLocalRing.maximalIdeal A)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨μ, hμ, hfμ⟩ := exists_primitiveRoot_of_henselian π hπ hker
  exact exists_invTeichmuller_gaussFamily_emultiplicity_one
    (IsLocalRing.maximalIdeal A) π hπ hker hF hμ hfμ hζ hmem hnot

/-- In a domain, a primitive `ell`-th root of unity with `ζ - 1 ∈ I` forces
`ell ∈ I ^ 2` as soon as `2 < ell`.  This is the cyclotomic ramification identity
`ell = unit * (ζ - 1) ^ (ell - 1)` in the divisibility form Mathlib supplies. -/
lemma natCast_mem_sq_of_primitiveRoot {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) {ell : ℕ} (hell : 2 < ell) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hmem : ζ - 1 ∈ I) : (ell : A) ∈ I ^ 2 := by
  obtain ⟨z, -, hz⟩ := hζ.self_sub_one_pow_dvd_order hell
  rw [hz]
  exact Ideal.mul_mem_left _ z (Ideal.pow_mem_pow hmem 2)

/-- **Reduced form.** The equal-characteristic premise on `A ⧸ I ^ 2` is
gone: for an odd residue characteristic it follows from the uniformizer condition.
What remains are exactly the uniformizer facts `ζ - 1 ∈ I`, `ζ - 1 ∉ I ^ 2` for a
primitive `ell`-th root of unity, plus `2 < #F`. -/
lemma exists_gaussFamily_emultiplicity_one_of_primitiveRoot
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hmem : ζ - 1 ∈ IsLocalRing.maximalIdeal A)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 := by
  have hItop : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hsqtop : (IsLocalRing.maximalIdeal A) ^ 2 ≠ ⊤ := fun h =>
    hItop (top_le_iff.mp (h.ge.trans (Ideal.pow_le_self two_ne_zero)))
  have : CharP (A ⧸ (IsLocalRing.maximalIdeal A) ^ 2) ell :=
    charP_quotient_pow_of_mem _ ell hp.out 2 hsqtop
      (natCast_mem_sq_of_primitiveRoot _ hell hζ hmem)
  exact exists_gaussFamily_emultiplicity_one_of_henselian π hπ hker hF hζ.pow_eq_one hmem hnot

/-- The uniformizer membership `ζ - 1 ∈ I` is automatic: in residue characteristic
`ell` the only `ell`-th root of unity is `1`. -/
lemma sub_one_mem_of_pow_eq_one
    {A : Type*} [CommRing A] (I : Ideal A)
    {F : Type*} [Field F] {ell : ℕ} [Fact ell.Prime] [CharP F ell]
    (π : A →+* F) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    {ζ : A} (hζ : ζ ^ ell = 1) : ζ - 1 ∈ I := by
  apply (hker _).mp
  rw [map_sub, map_one]
  have h : (π ζ - 1) ^ ell = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, hζ, map_one, sub_self]
  exact pow_eq_zero_iff (Fact.out : ell.Prime).ne_zero |>.mp h

/-- **Uniformizer form.** Only one ramification input remains: the primitive
`ell`-th root of unity must not be congruent to `1` modulo `I ^ 2`, i.e. `ζ - 1`
is an actual uniformizer.  Everything else is either general structure of a
henselian local Dedekind domain or arithmetic of the residue field. -/
lemma exists_gaussFamily_emultiplicity_one_of_uniformizer
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 :=
  exists_gaussFamily_emultiplicity_one_of_primitiveRoot π hπ hker hF hell hζ
    (sub_one_mem_of_pow_eq_one _ π hker hζ.pow_eq_one) hnot


/-! ### A concrete instance: Witt vectors over the residue field

`WittVector ell F` is a henselian local Dedekind domain with residue field `F`
(`Catalan/Stickelberger/WittTower.lean`), so the Hensel lift above applies to it
verbatim.  This exhibits the full group of `(#F - 1)`-th roots of unity in an
actual ring, with no cyclotomic residue-degree computation.

It does **not** carry the Gauss sum: the maximal ideal of `WittVector ell F` is
generated by `ell`, so `ell ∉ I ^ 2` and there is no primitive `ell`-th root of
unity in it.  The ramified extension adjoining `ζ_ell` is still required, and is
the remaining input for the cyclotomic valuation argument.
-/

namespace Witt

open WittVector

/-- The full group of `(#F - 1)`-th roots of unity lives in `WittVector ell F`,
and reduces isomorphically onto the residue unit group. -/
lemma exists_primitiveRoot_wittVector (ell : ℕ) [Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    ∃ μ : WittVector ell F, IsPrimitiveRoot μ (Fintype.card F - 1) ∧
      IsPrimitiveRoot (WittVector.constantCoeff μ) (Fintype.card F - 1) := by
  have := wittVector_henselianLocalRing ell F
  have hpi : Function.Surjective (WittVector.constantCoeff : WittVector ell F →+* F) :=
    WittVector.constantCoeff_surjective ell
  have hker : ∀ a : WittVector ell F,
      WittVector.constantCoeff a = 0 ↔ a ∈ IsLocalRing.maximalIdeal (WittVector ell F) := by
    intro a
    rw [← RingHom.mem_ker, WittVector.ker_constantCoeff,
      wittVector_span_eq_maximalIdeal ell F]
  exact exists_primitiveRoot_of_henselian _ hpi hker

end Witt

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Uniformizer. -/

section
/-
Uniformizer input for the Stickelberger step of the Catalan formalization.

Goal: in the cyclotomic field `K = ℚ(ζ_n)` of conductor `n = ell * (ell ^ f - 1)`, for a prime
ideal `P` of `𝓞 K` above `ell`, a primitive `ell`-th root of unity `z` satisfies
`z - 1 ∈ P` and `z - 1 ∉ P ^ 2`, i.e. `z - 1` is a uniformizer at `P`.

Proof outline:
* `IsCyclotomicExtension.Rat.ramificationIdx_eq` with `k = 0`, `m = ell ^ f - 1` gives
  `ramificationIdx P ℤ = ell - 1`;
* `IsDedekindDomain.ramificationIdx_eq_multiplicity` turns this into
  `multiplicity P (span {(ell : 𝓞 K)}) = ell - 1`;
* `IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime` gives
  `Associated ((z - 1) ^ (ell - 1)) (ell : 𝓞 K)`.
Membership then follows from primality of `P`, and non-membership in `P ^ 2` from
`ell ≤ 2 * (ell - 1)` together with the multiplicity computation.
-/


namespace Catalan.Stickelberger

open Ideal NumberField

/-- If `ell` is prime with `2 < ell`, `0 < f` and `m = ell ^ f - 1`, then `ell ∤ m`. -/
lemma not_dvd_of_eq_pow_sub_one {ell f m : ℕ} (hell : 2 < ell) (hf : 0 < f)
    (hm : m = ell ^ f - 1) : ¬ ell ∣ m := by
  intro h
  have hpow : 1 ≤ ell ^ f := Nat.one_le_pow _ _ (by omega)
  have hdvd : ell ∣ ell ^ f := dvd_pow_self ell (by omega)
  have h1 : ell ∣ ell ^ f - (ell ^ f - 1) := Nat.dvd_sub hdvd (hm ▸ h)
  rw [show ell ^ f - (ell ^ f - 1) = 1 by omega] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

section Main

variable (ell : ℕ) [Fact ell.Prime] (K : Type*) [Field K] [NumberField K]

/-- The image in `𝓞 K` of the ideal of `ℤ` generated by `ell`. -/
lemma map_span_intCast_eq :
    (span {(ell : ℤ)}).map (algebraMap ℤ (𝓞 K)) = span {(ell : 𝓞 K)} := by
  rw [Ideal.map_span]
  simp

lemma span_natCast_ne_bot : (span {(ell : 𝓞 K)}) ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  simpa using (Fact.out : Nat.Prime ell).ne_zero

variable (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(ell : ℤ)})]

lemma natCast_mem_of_liesOver : (ell : 𝓞 K) ∈ P := by
  have h := P.over_def (span {(ell : ℤ)})
  have h2 : (ell : ℤ) ∈ Ideal.under ℤ P := by
    rw [← h]; exact Ideal.mem_span_singleton_self _
  simpa using h2

lemma span_natCast_le_of_liesOver : (span {(ell : 𝓞 K)}) ≤ P := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact natCast_mem_of_liesOver ell K P

/-- `P` occurs with finite multiplicity in `span {(ell : 𝓞 K)}`. -/
lemma finiteMultiplicity_span_natCast :
    FiniteMultiplicity P (span {(ell : 𝓞 K)}) := by
  classical
  have hPbot : P ≠ ⊥ :=
    ne_bot_of_le_ne_bot (span_natCast_ne_bot ell K) (span_natCast_le_of_liesOver ell K P)
  exact finiteMultiplicity_of_emultiplicity_eq_natCast
    (UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hPbot inferInstance).irreducible
      (span_natCast_ne_bot ell K))

end Main

/-- `ell` 在 `P` 处的重数恰为 `ell - 1`（即 `P` 在 `ell` 上方的分歧指数）。

这个重数公式用于互补配对和理想分解。 -/
lemma multiplicity_span_natCast_eq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    multiplicity P (Ideal.span {(ell : 𝓞 K)}) = ell - 1 := by
  have hmdvd : ¬ ell ∣ m := not_dvd_of_eq_pow_sub_one hell hf hm
  have hram : P.ramificationIdx ℤ = ell - 1 := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (p := ell) (k := 0) (m := m) n K P
      (by rw [hn, pow_one]) hmdvd
    simpa using h
  rw [← map_span_intCast_eq ell K,
    ← IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(ell : ℤ)}) P
      (by rw [map_span_intCast_eq]; exact span_natCast_ne_bot ell K), hram]

/-- 上一条的 `emultiplicity` 版本。 -/
lemma emultiplicity_span_natCast_eq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    emultiplicity P (Ideal.span {(ell : 𝓞 K)}) = ((ell - 1 : ℕ) : ℕ∞) := by
  rw [(finiteMultiplicity_span_natCast ell K P).emultiplicity_eq_multiplicity,
    multiplicity_span_natCast_eq ell f m n K P hell hf hm hn]

/-- `z - 1` is a uniformizer at any prime `P` of `𝓞 K` above `ell`, where `K` is the cyclotomic
field of conductor `n = ell * (ell ^ f - 1)` and `z` is a primitive `ell`-th root of unity. -/
lemma zeta_sub_one_mem_not_mem_sq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m)
    {z : K} (hz : IsPrimitiveRoot z ell) :
    hz.toInteger - 1 ∈ P ∧ hz.toInteger - 1 ∉ P ^ 2 := by
  -- `multiplicity P (ell) = ell - 1`，分歧指数已提成独立定理
  have hmul : multiplicity P (Ideal.span {(ell : 𝓞 K)}) = ell - 1 :=
    multiplicity_span_natCast_eq ell f m n K P hell hf hm hn
  have hfin : FiniteMultiplicity P (Ideal.span {(ell : 𝓞 K)}) :=
    finiteMultiplicity_span_natCast ell K P
  have hellP : (ell : 𝓞 K) ∈ P := natCast_mem_of_liesOver ell K P
  -- `(z - 1) ^ (ell - 1)` is associated to `ell`
  have hassoc : Associated ((hz.toInteger - 1) ^ (ell - 1)) (ell : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime ell hz
  refine ⟨?_, ?_⟩
  · -- `(z - 1) ^ (ell - 1) ∈ P`, hence `z - 1 ∈ P` since `P` is prime
    have hpow : (hz.toInteger - 1) ^ (ell - 1) ∈ P := by
      obtain ⟨c, hc⟩ := hassoc.symm.dvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ hellP
    exact (‹P.IsPrime›).mem_of_pow_mem _ hpow
  · intro hmem
    -- if `z - 1 ∈ P ^ 2` then `ell ∈ P ^ (2 * (ell - 1)) ≤ P ^ ell`, contradicting
    -- `multiplicity P (ell) = ell - 1 < ell`
    have h1 : (hz.toInteger - 1) ^ (ell - 1) ∈ P ^ (2 * (ell - 1)) := by
      rw [pow_mul]
      exact Ideal.pow_mem_pow hmem _
    have h2 : (ell : 𝓞 K) ∈ P ^ (2 * (ell - 1)) := by
      obtain ⟨c, hc⟩ := hassoc.dvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ h1
    have h3 : (ell : 𝓞 K) ∈ P ^ ell :=
      Ideal.pow_le_pow_right (by omega) h2
    have h4 : P ^ ell ∣ Ideal.span {(ell : 𝓞 K)} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact h3
    exact (hfin.multiplicity_lt_iff_not_dvd.mp (by omega)) h4

end Catalan.Stickelberger
end

/- Adapted from Catalan.Stickelberger.LocalArith. -/

section
namespace Catalan.Stickelberger

/-- The order of `ell` in `ZMod (ell ^ f - 1)` is exactly `f`. -/
lemma orderOf_natCast_pow_sub_one (ell f : ℕ) (hell : 1 < ell) (hf : 0 < f) :
    orderOf ((ell : ZMod (ell ^ f - 1))) = f := by
  let m := ell ^ f - 1
  have hpow : ((ell : ZMod m) ^ f) = 1 := by
    calc
      ((ell : ZMod m) ^ f) = ((ell ^ f : ℕ) : ZMod m) := by
        rw [Nat.cast_pow]
      _ = (((ell ^ f - 1) + 1 : ℕ) : ZMod m) := by
        congr 1
        exact (Nat.sub_add_cancel (Nat.one_le_pow f ell (Nat.zero_lt_of_lt hell))).symm
      _ = 1 := by
        rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [show ell ^ f - 1 = m from rfl]
  refine (orderOf_eq_iff hf).2 ⟨hpow, ?_⟩
  intro j hj hjpos
  by_cases hfone : f = 1
  · omega
  have hf2 : 2 ≤ f := by omega
  have hpredpos : 0 < f - 1 := by omega
  have hAgt : 1 < ell ^ (f - 1) := Nat.one_lt_pow (by omega) hell
  have hAlt : ell ^ (f - 1) + 1 < ell ^ f := by
    calc
      ell ^ (f - 1) + 1 < ell ^ (f - 1) + ell ^ (f - 1) := by omega
      _ = ell ^ (f - 1) * 2 := by rw [Nat.mul_two]
      _ ≤ ell ^ (f - 1) * ell := by
        exact Nat.mul_le_mul_left _ (by omega)
      _ = ell ^ f := by
        rw [← Nat.pow_succ]
        congr 1
        omega
  have hjpred : j ≤ f - 1 := Nat.le_pred_of_lt hj
  have hAjle : ell ^ j ≤ ell ^ (f - 1) :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hell) hjpred
  have hAjlt : ell ^ j + 1 < ell ^ f :=
    (Nat.add_le_add_right hAjle 1).trans_lt hAlt
  have hjlt : ell ^ j < m := by
    dsimp [m]
    exact Nat.lt_sub_iff_add_lt.mpr hAjlt
  have hmgt : 1 < m := by
    dsimp [m]
    apply Nat.lt_sub_iff_add_lt.mpr
    have : 2 < ell ^ f := by omega
    omega
  have : Fact (1 < m) := ⟨hmgt⟩
  intro hpowj
  have hpowj' : ((ell ^ j : ℕ) : ZMod m) = 1 := by
    simpa only [Nat.cast_pow] using hpowj
  have hval := congrArg ZMod.val hpowj'
  rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_one] at hval
  exact (Nat.ne_of_gt (Nat.one_lt_pow (Nat.ne_of_gt hjpos) hell)) hval

/-- For the cyclotomic field of conductor `ell * (ell ^ f - 1)`, the residue field at a
prime above `ell` has exactly `ell ^ f` elements. -/
lemma card_residue_of_cyclotomic (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    Nat.card (NumberField.RingOfIntegers K ⧸ P) = ell ^ f := by
  have hdivpow : ell ∣ ell ^ f := by
    exact dvd_pow_self ell (Nat.ne_of_gt hf)
  have hnotdvd : ¬ ell ∣ m := by
    intro h
    rw [hm] at h
    have hone : ell ∣ 1 := by
      have hpowpos : 0 < ell ^ f := Nat.pow_pos (by omega)
      have hsub : ell ^ f - (ell ^ f - 1) = 1 := by omega
      simpa [hsub] using (Nat.dvd_sub hdivpow h)
    have : ell = 1 := Nat.dvd_one.mp hone
    omega
  have hn' : n = ell ^ (0 + 1) * m := by
    simpa [pow_one] using hn
  have hin : P.inertiaDeg ℤ = orderOf ((ell : ZMod m)) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq n (m := m) (p := ell) (k := 0) K P hn' hnotdvd
  have hnorm : ell ^ P.inertiaDeg ℤ = Ideal.absNorm P :=
    Ideal.pow_inertiaDeg ell P
  have habs : ell ^ f = Ideal.absNorm P := by
    have horder : orderOf ((ell : ZMod m)) = f := by
      rw [hm]
      exact orderOf_natCast_pow_sub_one ell f (by omega) hf
    rw [hin] at hnorm
    rw [horder] at hnorm
    exact hnorm
  have hcard : Ideal.absNorm P = Nat.card (NumberField.RingOfIntegers K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact hcard.symm.trans habs.symm

end Catalan.Stickelberger
end

/- Adapted from Catalan.Stickelberger.Local. -/

section
/-! # Gauss valuations for arbitrary ideals in Dedekind domains

`Catalan/Stickelberger/Tower.lean` states the Gauss valuation theorem for a
henselian local ring, because there the primitive `(#F - 1)`-th root of unity is
produced by Hensel's lemma.  The cyclotomic instantiation does not go that way:
in `𝓞 K` for `K` of conductor `ell * (ell ^ f - 1)` the root of unity is already
present, and `𝓞 K` is a Dedekind domain but not local.

So this file restates the theorem for an arbitrary ideal `I` of a Dedekind
domain, with the root of unity supplied as data.  The premise reductions of
`Tower.lean` (`ell ∈ I ^ 2` and `ζ - 1 ∈ I` from the root-of-unity condition) are
reused verbatim; they never used locality.
-/


noncomputable section
namespace Catalan.Stickelberger

/-- **General-ideal form of the Gauss valuation theorem.** `I` is an arbitrary proper
ideal of a Dedekind domain and the primitive `(#F - 1)`-th root of unity is data.
Only `ζ - 1 ∉ I ^ 2` remains as a ramification input. -/
lemma exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] (I : Ideal A) (hItop : I ≠ ⊤)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {μ : A} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (π μ) (Fintype.card F - 1))
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell) (hnot : ζ - 1 ∉ I ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 := by
  have hmem : ζ - 1 ∈ I := sub_one_mem_of_pow_eq_one I π hker hζ.pow_eq_one
  have hsqtop : I ^ 2 ≠ ⊤ := fun h =>
    hItop (top_le_iff.mp (h.ge.trans (Ideal.pow_le_self two_ne_zero)))
  have : CharP (A ⧸ I ^ 2) ell :=
    charP_quotient_pow_of_mem I ell hp.out 2 hsqtop
      (natCast_mem_sq_of_primitiveRoot I hell hζ hmem)
  exact exists_invTeichmuller_gaussFamily_emultiplicity_one I π hπ hker hF hμ hfμ
    hζ.pow_eq_one hmem hnot

/-! ### Cyclotomic field of conductor `ell * (ell ^ f - 1)`

Every input of `exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal` is now
produced from the cyclotomic field itself, with no localization and no Hensel
lift: the residue cardinality comes from the inertia degree, and both roots of
unity are powers of the canonical root of conductor `n`.

The conclusion is stated as the list of inputs rather than as the Gauss valuation
itself, because `Ideal.Quotient.field` and `ZMod.algebra` are not global
instances in Mathlib (it uses `attribute [local instance]` for the former), so a
statement mentioning `MulChar (𝓞 K ⧸ P) (𝓞 K)` would need instance arguments.
A caller introduces those three instances with `letI` and composes in three lines.
-/

open NumberField in
/-- The cyclotomic field supplies every input of the Gauss valuation theorem. -/
lemma cyclotomic_route_inputs
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    Nat.card (𝓞 K ⧸ P) = ell ^ f ∧ (ell : 𝓞 K) ∈ P ∧ ¬ ell ∣ m ∧
      ∃ μ ζ : 𝓞 K, IsPrimitiveRoot μ m ∧ IsPrimitiveRoot ζ ell ∧
        ζ - 1 ∈ P ∧ ζ - 1 ∉ P ^ 2 := by
  have h3 : 3 ≤ ell ^ f := le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell)
  have hm0 : 0 < m := by rw [hm]; omega
  have hn0 : 0 < n := by rw [hn]; positivity
  have : NeZero n := ⟨hn0.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero ell := ⟨hp.out.ne_zero⟩
  -- the two roots of unity are powers of the canonical root of conductor `n`
  have hζn := IsCyclotomicExtension.zeta_spec n ℚ K
  have hμ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta n ℚ K) ^ ell) m := hζn.pow hn0 hn
  have hζ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta n ℚ K) ^ m) ell :=
    hζn.pow hn0 (by rw [hn]; ring)
  obtain ⟨huni, hnot⟩ := zeta_sub_one_mem_not_mem_sq ell f m n K P hell hf hm hn hζ
  exact ⟨card_residue_of_cyclotomic ell f m n K P hell hf hm hn,
    natCast_mem_of_liesOver ell K P, not_dvd_of_eq_pow_sub_one hell hf hm,
    hμ.toInteger, hζ.toInteger, hμ.toInteger_isPrimitiveRoot,
    hζ.toInteger_isPrimitiveRoot, huni, hnot⟩

section Compose
open NumberField
noncomputable local instance {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I
noncomputable local instance {F : Type*} [Finite F] : Fintype F := Fintype.ofFinite F

/-- The base Gauss sum has ideal valuation one at an actual
prime ideal of an actual cyclotomic field.  Every hypothesis is either a property
of the conductor (`n = ell * (ell ^ f - 1)`, `2 < ell`, `0 < f`) or the standard
data of the prime.  The `Algebra (ZMod ell) (𝓞 K ⧸ P)` instance is the canonical
one from `ZMod.algebra`; it appears because `gaussFamily` mentions it.

No ramification input remains: `ζ - 1 ∉ P ^ 2` is proved from the cyclotomic
ramification index, and the primitive `(#F - 1)`-th root of unity comes from the
conductor rather than from a Hensel lift. -/
lemma exists_cyclotomic_gaussFamily_emultiplicity_one
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [Algebra (ZMod ell) (𝓞 K ⧸ P)]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    ∃ (ζ : 𝓞 K) (hζ : ζ ^ ell = 1) (τ : MulChar (𝓞 K ⧸ P) (𝓞 K)),
      (∀ x : 𝓞 K ⧸ P, Ideal.Quotient.mk P (τ x) = x⁻¹) ∧
      emultiplicity P (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨hcard, hmemP, hdvd, μ, ζ, hμ, hζ, huni, hnot⟩ :=
    cyclotomic_route_inputs ell f m n K P hell hf hm hn
  have : CharP (𝓞 K ⧸ P) ell :=
    charP_quotient_of_mem P ell hp.out (Ideal.IsPrime.ne_top inferInstance) hmemP
  have hcard' : Fintype.card (𝓞 K ⧸ P) = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hsub : Fintype.card (𝓞 K ⧸ P) - 1 = m := by rw [hcard', hm]
  have hF : 2 < Fintype.card (𝓞 K ⧸ P) := by
    rw [hcard']
    exact lt_of_lt_of_le (by omega) (le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell))
  have hker : ∀ a : 𝓞 K, Ideal.Quotient.mk P a = 0 ↔ a ∈ P := fun a =>
    Ideal.Quotient.eq_zero_iff_mem
  have hfμ : IsPrimitiveRoot (Ideal.Quotient.mk P μ) m := by
    have : NeZero m := ⟨by rw [hm]; have := Nat.le_self_pow hf.ne' ell; omega⟩
    exact isPrimitiveRoot_quotient_of_not_dvd P m ell hp.out hmemP hdvd hμ
  obtain ⟨τ, -, hred, -, hval⟩ :=
    exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal P
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective hker hF hell (hsub ▸ hμ) (hsub ▸ hfμ) hζ hnot
  exact ⟨ζ, hζ.pow_eq_one, τ, hred, hval⟩

end Compose

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Values. -/

section
/-! # The Gauss-family ideal valuation is the base-`ell` digit sum -/


noncomputable section
namespace Catalan.Stickelberger

open Ideal

/-- The ideal valuation of the Gauss family at `I` is the base-`ell`
digit sum of the index. -/
lemma gaussFamily_emultiplicity_eq_digitSum
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A]
    (I : Ideal A) (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (d : ℕ) (hcard : Fintype.card F = ell ^ d) (hell : 2 < ell)
    (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, π (τ x) = x⁻¹)
    (hone : emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1)
    (hram : emultiplicity I (Ideal.span {(ell : A)}) = ((ell - 1 : ℕ) : ℕ∞))
    (a : ℕ) (ha : a < ell ^ d - 1) :
    emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one a})
      = ((ell.digits a).sum : ℕ∞) := by
  classical
  have hIprime : Prime I := Ideal.prime_of_isPrime hI0 hI
  have hsplit : ∀ x y : A, emultiplicity I (Ideal.span {x * y})
      = emultiplicity I (Ideal.span {x}) + emultiplicity I (Ideal.span {y}) := by
    intro x y
    rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hIprime]
  have hunit : ∀ x : A, IsUnit x → emultiplicity I (Ideal.span {x}) = 0 := by
    intro x hx
    rw [Ideal.span_singleton_eq_top.mpr hx]
    simpa using emultiplicity_of_one_right hIprime.not_isUnit
  have hdegen : ∀ k : ℕ, τ ^ k = 1 → gaussFamily τ hζ.pow_eq_one k = -1 := by
    intro k hk
    rw [gaussFamily, hk]
    exact integralTraceGaussSum_one hζ
  have hzero : emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 0}) = 0 := by
    rw [gaussFamily_zero τ hζ]
    exact hunit _ isUnit_one.neg
  have hadd : ∀ b c : ℕ,
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)})
        ≤ emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one b})
          + emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one c}) := by
    intro b c
    by_cases hbc : τ ^ (b + c) = 1
    · rw [hdegen _ hbc, hunit _ isUnit_one.neg]
      exact zero_le
    · have hidvd : (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)} : Ideal A) ∣
          Ideal.span {gaussFamily τ hζ.pow_eq_one b * gaussFamily τ hζ.pow_eq_one c} := by
        rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr (gaussFamily_dvd_mul τ hζ.pow_eq_one b c hbc)
      calc emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)})
          ≤ emultiplicity I
              (Ideal.span {gaussFamily τ hζ.pow_eq_one b * gaussFamily τ hζ.pow_eq_one c}) :=
            emultiplicity_le_emultiplicity_of_dvd_right hidvd
        _ = _ := hsplit _ _
  have hfrob : ∀ k : ℕ,
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (ell * k)})
        = emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k}) := by
    intro k
    rw [gaussFamily_natCast_mul τ hζ.pow_eq_one k]
  have hord : orderOf τ = Fintype.card F - 1 :=
    orderOf_eq_card_sub_one_of_inv_reduction π τ hpow hred
  have hpair : ∀ k : ℕ, 0 < k → k < ell ^ d - 1 →
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k})
        + emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (ell ^ d - 1 - k)})
        = ((d * (ell - 1) : ℕ) : ℕ∞) := by
    intro k hk0 hkd
    have hk' : k < Fintype.card F - 1 := by rw [hcard]; exact hkd
    have hsub : Fintype.card F - 1 - k = ell ^ d - 1 - k := by rw [hcard]
    have hprod := gaussFamily_mul_complement τ hζ hord k hk0 hk'
    rw [hsub] at hprod
    have hunitval : IsUnit ((τ ^ k) (-1) : A) := by
      refine isUnit_iff_exists_inv.mpr ⟨(τ ^ k) (-1), ?_⟩
      rw [← map_mul]
      simp
    have hcardpow : ((Fintype.card F : ℕ) : A) = (ell : A) ^ d := by
      rw [hcard, Nat.cast_pow]
    rw [← hsplit, hprod, hsplit, hunit _ hunitval, zero_add, hcardpow,
      ← Ideal.span_singleton_pow, emultiplicity_pow hIprime, hram, Nat.cast_mul]
  exact enatValuation_eq_digitSum
    (fun k => emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k})) ell d
    (by omega) hzero (le_of_eq hone) hadd hfrob hpair a ha


section Compose
open NumberField
noncomputable local instance {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I
noncomputable local instance {F : Type*} [Finite F] : Fintype F := Fintype.ofFinite F

/-- At an actual prime `P` of the cyclotomic field of conductor
`n = ell * (ell ^ f - 1)`, the ideal valuation of the Gauss family is the
base-`ell` digit sum of the index, for every index below
`ell ^ f - 1`.

This strengthens `exists_cyclotomic_gaussFamily_emultiplicity_one` from the single
index `1` to the whole family.  No hypothesis is added. -/
lemma exists_cyclotomic_gaussFamily_emultiplicity_eq_digitSum
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [Algebra (ZMod ell) (𝓞 K ⧸ P)]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    ∃ (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ ell) (τ : MulChar (𝓞 K ⧸ P) (𝓞 K)),
      (∀ x : 𝓞 K ⧸ P, Ideal.Quotient.mk P (τ x) = x⁻¹) ∧
      ∀ a : ℕ, a < ell ^ f - 1 →
        emultiplicity P (Ideal.span {gaussFamily τ hζ.pow_eq_one a})
          = ((ell.digits a).sum : ℕ∞) := by
  obtain ⟨hcard, hmemP, hdvd, μ, ζ, hμ, hζ, huni, hnot⟩ :=
    cyclotomic_route_inputs ell f m n K P hell hf hm hn
  have : CharP (𝓞 K ⧸ P) ell :=
    charP_quotient_of_mem P ell hp.out (Ideal.IsPrime.ne_top inferInstance) hmemP
  have hcard' : Fintype.card (𝓞 K ⧸ P) = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hsub : Fintype.card (𝓞 K ⧸ P) - 1 = m := by rw [hcard', hm]
  have hF : 2 < Fintype.card (𝓞 K ⧸ P) := by
    rw [hcard']
    exact lt_of_lt_of_le (by omega) (le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell))
  have hker : ∀ a : 𝓞 K, Ideal.Quotient.mk P a = 0 ↔ a ∈ P := fun a =>
    Ideal.Quotient.eq_zero_iff_mem
  have hfμ : IsPrimitiveRoot (Ideal.Quotient.mk P μ) m := by
    have : NeZero m := ⟨by rw [hm]; have := Nat.le_self_pow hf.ne' ell; omega⟩
    exact isPrimitiveRoot_quotient_of_not_dvd P m ell hp.out hmemP hdvd hμ
  obtain ⟨τ, hpow, hred, -, hval⟩ :=
    exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal P
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective hker hF hell (hsub ▸ hμ) (hsub ▸ hfμ) hζ hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h] at hmemP
    have : (ell : 𝓞 K) = 0 := (Ideal.mem_bot).mp hmemP
    have hz : ((ell : ℕ) : 𝓞 K) = ((0 : ℕ) : 𝓞 K) := by simpa using this
    exact hp.out.ne_zero (Nat.cast_injective hz)
  have hram : emultiplicity P (Ideal.span {(ell : 𝓞 K)}) = ((ell - 1 : ℕ) : ℕ∞) :=
    emultiplicity_span_natCast_eq ell f m n K P hell hf hm hn
  refine ⟨ζ, hζ, τ, hred, fun a ha => ?_⟩
  exact gaussFamily_emultiplicity_eq_digitSum P inferInstance hP0
    (Ideal.Quotient.mk P) f hcard' hell τ hζ hpow hred hval hram a ha

end Compose

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Factor. -/

section
/-!
# Ideal identities from prime-by-prime multiplicities

The Stickelberger step needs `J ^ (pθ) = (Γ)`.  This file supplies the *descent
apparatus*: the general Dedekind-domain facts that turn a statement about
`emultiplicity` at each prime into an identity of ideals, and then into an
identity of fractional-ideal units of the shape `ipow`/`principalIdeal` used by
`theta_principal_of_gauss_quotient`.

Nothing here computes a Gauss-sum valuation; that input stays explicit.
-/

noncomputable section

namespace Catalan.Stickelberger

open Ideal

/-- 在 Dedekind 整环里，两个非零理想在每个非零素理想处重数相同就相等。 -/
lemma ideal_eq_of_emultiplicity_eq {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I J : Ideal A} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ → emultiplicity P I = emultiplicity P J) :
    I = J := by
  have key : ∀ Q : Ideal A, Prime Q → emultiplicity Q I = emultiplicity Q J := fun Q hQ =>
    h Q (Ideal.isPrime_of_prime hQ) hQ.ne_zero
  have h1 : I ∣ J := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hI).mpr
    fun Q hQ => le_of_eq (key Q hQ)
  have h2 : J ∣ I := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hJ).mpr
    fun Q hQ => le_of_eq (key Q hQ).symm
  exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)

/-- 若 `Γ` 乘上某个元素等于单位乘 `ell ^ f`，则不在 `ell` 上方的素理想不整除 `(Γ)`。 -/
lemma emultiplicity_span_eq_zero_of_notMem
    {A : Type*} [CommRing A] [IsDomain A] {Γ Γ' u : A} {ell f : ℕ}
    (hu : IsUnit u) (hprod : Γ * Γ' = u * (ell : A) ^ f)
    (P : Ideal A) (hP : P.IsPrime) (hell : (ell : A) ∉ P) :
    emultiplicity P (Ideal.span {Γ}) = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hmem : Γ ∈ P := by
    obtain ⟨X, hX⟩ := hdvd
    have hle : Ideal.span {Γ} ≤ P := by
      rw [hX]; exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self Γ)
  have hprodmem : u * (ell : A) ^ f ∈ P := hprod ▸ Ideal.mul_mem_right _ _ hmem
  have hupow : (ell : A) ^ f ∈ P := by
    obtain ⟨v, hv⟩ := hu
    have : (v⁻¹ : Aˣ) * (u * (ell : A) ^ f) ∈ P := Ideal.mul_mem_left _ _ hprodmem
    rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at this
  exact hell (hP.mem_of_pow_mem f hupow)


/-- 素理想幂之有限积在给定素理想处的重数。 -/
lemma emultiplicity_prod_pow {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota -> Ideal A) (e : iota -> Nat)
    (P : Ideal A) (hP : Prime P) :
    emultiplicity P (∏ i ∈ s, Q i ^ e i)
      = ∑ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using emultiplicity_of_one_right hP.not_isUnit
  | cons a s ha ih =>
      rw [Finset.prod_cons, emultiplicity_mul hP, emultiplicity_pow hP,
        Finset.sum_cons, ih]

/-- 不同的非零素理想互不整除，故重数为零。 -/
lemma emultiplicity_eq_zero_of_ne {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hne : P ≠ Q) : emultiplicity P Q = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  exact hne (((hQ.isMaximal hQ0).eq_of_le hP.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm)

/-- **从逐素理想重数恢复理想分解。**  `Q` 在 `s` 上取值为互不相同的非零素理想，
`(Γ)` 在 `Q i` 处的重数是 `e i`、在其它素理想处为零，则 `(Γ) = ∏ Q i ^ e i`。

该引理将证明理想等式的目标化约为逐素理想的重数计算。 -/
lemma span_eq_prod_pow_of_emultiplicity {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota -> Ideal A) (e : iota -> Nat)
    {Γ : A} (hΓ : Γ ≠ 0)
    (hQ : ∀ i ∈ s, (Q i).IsPrime) (hQ0 : ∀ i ∈ s, Q i ≠ ⊥)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, Q i = Q j -> i = j)
    (hat : ∀ i ∈ s, emultiplicity (Q i) (Ideal.span {Γ}) = (e i : ℕ∞))
    (hout : ∀ P : Ideal A, P.IsPrime -> P ≠ ⊥ -> (∀ i ∈ s, P ≠ Q i) ->
      emultiplicity P (Ideal.span {Γ}) = 0) :
    Ideal.span {Γ} = ∏ i ∈ s, Q i ^ e i := by
  classical
  have hspan : (Ideal.span {Γ} : Ideal A) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hΓ
  have hprod0 : (∏ i ∈ s, Q i ^ e i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
    simpa only [Ideal.zero_eq_bot] using hQ0 i hi
  refine ideal_eq_of_emultiplicity_eq hspan hprod0 fun P hP hP0 => ?_
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [emultiplicity_prod_pow s Q e P hPprime]
  by_cases hmem : ∃ j ∈ s, P = Q j
  · obtain ⟨j, hj, hPj⟩ := hmem
    have hterm : ∀ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i)
        = if i = j then (e j : ℕ∞) else 0 := by
      intro i hi
      by_cases hij : i = j
      · have hQij : Q i = P := by rw [hij, hPj]
        have h1 : emultiplicity P (Q i) = 1 := by
          rw [hQij]
          simpa using emultiplicity_pow_self_of_prime hPprime 1
        rw [h1, mul_one, if_pos hij, hij]
      · have hne : P ≠ Q i := fun h => hij (hinj i hi j hj (h.symm.trans hPj))
        rw [emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) hne, mul_zero,
          if_neg hij]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' s j (fun _ => (e j : ℕ∞)), if_pos hj, hPj]
    exact hat j hj
  · have hout' : ∀ i ∈ s, P ≠ Q i := fun i hi h => hmem ⟨i, hi, h⟩
    have hzero : ∀ i ∈ s, (e i : ℕ∞) * emultiplicity P (Q i) = 0 := fun i hi => by
      rw [emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) (hout' i hi), mul_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    exact hout P hP hP0 hout'


open scoped Classical in
/-- **由逐素理想重数恢复理想分解（纤维和形式）。**  这是
`span_eq_prod_pow_of_emultiplicity` 去掉单射假设后的版本：`Q` 在 `s` 上**允许重复**，
每个素理想处的指数是落在它上面的那一纤维的 `e` 之和。

去掉单射是必要的，不是方便：在 `ℚ(ζ_p)` 里共轭 `σ_a⁻¹ 𝔮` 只有当 `𝔮` 的分解群平凡
（即 `ell` 在 `ℚ(ζ_p)` 中完全分裂）才两两不同，一般情形它们按分解群的轨道重复。 -/
lemma span_eq_prod_pow_of_emultiplicity_fiber {A : Type*} [CommRing A] [IsDedekindDomain A]
    {iota : Type*} (s : Finset iota) (Q : iota → Ideal A) (e : iota → ℕ)
    {Γ : A} (hΓ : Γ ≠ 0)
    (hQ : ∀ i ∈ s, (Q i).IsPrime) (hQ0 : ∀ i ∈ s, Q i ≠ ⊥)
    (hall : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ →
      emultiplicity P (Ideal.span {Γ})
        = ∑ i ∈ s.filter (fun i => Q i = P), (e i : ℕ∞)) :
    Ideal.span {Γ} = ∏ i ∈ s, Q i ^ e i := by
  have hspan : (Ideal.span {Γ} : Ideal A) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hΓ
  have hprod0 : (∏ i ∈ s, Q i ^ e i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
    simpa only [Ideal.zero_eq_bot] using hQ0 i hi
  refine ideal_eq_of_emultiplicity_eq hspan hprod0 fun P hP hP0 => ?_
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [emultiplicity_prod_pow s Q e P hPprime, hall P hP hP0, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i hi => ?_).symm
  by_cases h : Q i = P
  · have h1 : emultiplicity P (Q i) = 1 := by
      rw [h]
      simpa using emultiplicity_pow_self_of_prime hPprime 1
    rw [if_pos h, h1, mul_one]
  · rw [if_neg h,
      emultiplicity_eq_zero_of_ne hP (hQ i hi) (hQ0 i hi) (Ne.symm h), mul_zero]

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.GaloisCover. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

/-- Galois 传递性：数域 `K/ℚ` Galois 时，`ell` 上方的两个极大理想必是 Galois 共轭。 -/
lemma exists_integerAut_map_eq_of_natCast_mem
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (ell : ℕ) (hell : ell.Prime)
    (P Q : Ideal (𝓞 K)) [P.IsMaximal] [Q.IsMaximal]
    (hP : (ell : 𝓞 K) ∈ P) (hQ : (ell : 𝓞 K) ∈ Q) :
    ∃ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P = Q := by
  have : Fact (Nat.Prime ell) := ⟨hell⟩
  let p : Ideal ℤ := Ideal.span {(ell : ℤ)}
  have hpmax : p.IsMaximal := by
    exact Int.ideal_span_isMaximal_of_prime ell
  have hPprime : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
  have hQprime : Q.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : Q.IsMaximal)
  have : P.IsPrime := hPprime
  have : Q.IsPrime := hQprime
  have hp_le_P : p ≤ Ideal.under ℤ P := by
    rw [Ideal.span_le]
    intro x hx
    have hx' : x = (ell : ℤ) := by simpa only [Set.mem_singleton_iff] using hx
    subst x
    rw [Ideal.under_def]
    change algebraMap ℤ (𝓞 K) (ell : ℤ) ∈ P
    simpa only [map_natCast] using hP
  have hp_le_Q : p ≤ Ideal.under ℤ Q := by
    rw [Ideal.span_le]
    intro x hx
    have hx' : x = (ell : ℤ) := by simpa only [Set.mem_singleton_iff] using hx
    subst x
    rw [Ideal.under_def]
    change algebraMap ℤ (𝓞 K) (ell : ℤ) ∈ Q
    simpa only [map_natCast] using hQ
  have hPunder_prime : (Ideal.under ℤ P).IsPrime := hPprime.under ℤ P
  have hQunder_prime : (Ideal.under ℤ Q).IsPrime := hQprime.under ℤ Q
  have hp_eq_P : p = Ideal.under ℤ P := hpmax.eq_of_le hPunder_prime.ne_top hp_le_P
  have hp_eq_Q : p = Ideal.under ℤ Q := hpmax.eq_of_le hQunder_prime.ne_top hp_le_Q
  have : P.LiesOver p := (Ideal.liesOver_iff P p).2 hp_eq_P
  have : Q.LiesOver p := (Ideal.liesOver_iff Q p).2 hp_eq_Q
  obtain ⟨τ, hτ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup p P Q (G := K ≃ₐ[ℚ] K)
  refine ⟨τ, ?_⟩
  rw [← Catalan.ideal_pointwise_smul_eq_map K τ P]
  exact hτ

/-- 若 `γ` 乘上某元素等于单位乘 `ell ^ k`，且某极大理想 `Q` 不是 `P` 的任何 Galois 共轭，
则 `Q` 处的重数为零。 -/
lemma emultiplicity_eq_zero_of_not_conj
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (ell k : ℕ) (hell : ell.Prime)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (ell : 𝓞 K) ∈ P)
    {γ γ' u : 𝓞 K} (hu : IsUnit u) (hprod : γ * γ' = u * (ell : 𝓞 K) ^ k)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    (hne : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P ≠ Q) :
    emultiplicity Q (Ideal.span {γ}) = 0 := by
  have hQprime : Q.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : Q.IsMaximal)
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hγQ : γ ∈ Q := by
    obtain ⟨X, hX⟩ := hdvd
    have hle : Ideal.span {γ} ≤ Q := by
      rw [hX]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self γ)
  have hprodmem : u * (ell : 𝓞 K) ^ k ∈ Q :=
    hprod ▸ Ideal.mul_mem_right _ _ hγQ
  have hupow : (ell : 𝓞 K) ^ k ∈ Q := by
    obtain ⟨v, hv⟩ := hu
    have hmem : (v⁻¹ : (𝓞 K)ˣ) * (u * (ell : 𝓞 K) ^ k) ∈ Q :=
      Ideal.mul_mem_left _ _ hprodmem
    rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at hmem
  have hellQ : (ell : 𝓞 K) ∈ Q := hQprime.mem_of_pow_mem k hupow
  obtain ⟨τ, hτ⟩ :=
    exists_integerAut_map_eq_of_natCast_mem K ell hell P Q hP hellQ
  exact hne τ hτ

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Hout. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem exists_descended_gaussSum_mul_eq
    (p ell f : ℕ) [NeZero p] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) (hχ : χ ≠ 1)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell)
    (hcard : Fintype.card F = ell ^ f)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p) :
    ∃ γ' : 𝓞 K, γ * γ' = (ell : 𝓞 K) ^ (f * p) := by
  have hχinvp : ∀ x : F, x ≠ 0 → ((χ⁻¹) x) ^ p = 1 := by
    intro x hx
    rw [MulChar.inv_apply']
    exact hχp x⁻¹ (inv_ne_zero hx)
  have hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simpa using (MulChar.map_zero χ).symm⟩
    · exact exists_ringOfIntegers_of_pow_eq_one p K L hζK (χ x) (hχp x hx)
  have hχinvK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = (χ⁻¹) x := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simpa using (MulChar.map_zero (χ⁻¹)).symm⟩
    · exact exists_ringOfIntegers_of_pow_eq_one p K L hζK ((χ⁻¹) x) (hχinvp x hx)
  obtain ⟨γ', hγ'⟩ :=
    exists_ringOfIntegers_gaussSum_pow p ell K L (χ⁻¹) hζ
      (Fact.out : ell.Prime).one_lt hχinvp hχinvK
  have hminus : (χ (-1 : F)) ^ p = 1 := hχp (-1) (by simp)
  refine ⟨γ', ?_⟩
  apply (RingOfIntegers.algebraMap.injective K L)
  simpa only [map_mul, hγ, hγ', map_pow, map_natCast] using
    (integralTraceGaussSum_pow_mul_inv_pow (A := 𝓞 L) χ hχ hζ p f hcard hminus)

 theorem descended_gaussSum_emultiplicity_eq_zero_of_not_conj
    (p ell f : ℕ) [NeZero p] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L] [IsGalois ℚ K]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) (hχ : χ ≠ 1)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell)
    (hcard : Fintype.card F = ell ^ f)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (ell : 𝓞 K) ∈ P)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    (hne : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P ≠ Q) :
    emultiplicity Q (Ideal.span {γ}) = 0 := by
  obtain ⟨γ', hprod⟩ :=
    exists_descended_gaussSum_mul_eq p ell f K L hζK χ hχ hζ hcard hχp γ hγ
  exact emultiplicity_eq_zero_of_not_conj K ell (f * p) (Fact.out : ell.Prime)
    P hP (γ := γ) (γ' := γ') (u := 1) isUnit_one (by simpa using hprod) Q hne

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.FactorDescent. -/

section
/-! # Descent from prime-by-prime valuations to `J ^ (pθ) = (Γ)` -/


noncomputable section
namespace Catalan

open NumberField Catalan.Stickelberger

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- The conjugate `σ_a⁻¹ P` of an integral ideal, as an integral ideal. -/
def conjIdeal (P : Ideal (𝓞 K)) (a : (ZMod p)ˣ) : Ideal (𝓞 K) :=
  Ideal.map (integerAut K (σ p K a)⁻¹).toRingHom P

/-- Stated as a theorem rather than an instance: the head symbol would be
`Ideal.map`, so a global instance here would fire on unrelated primality goals. -/
lemma conjIdeal_isPrime (P : Ideal (𝓞 K)) [P.IsPrime] (a : (ZMod p)ˣ) :
    (conjIdeal p K P a).IsPrime :=
  Ideal.map_isPrime_of_equiv (integerAut K (σ p K a)⁻¹)

lemma conjIdeal_ne_bot (P : Ideal (𝓞 K)) (hP0 : P ≠ ⊥) (a : (ZMod p)ˣ) :
    conjIdeal p K P a ≠ ⊥ := by
  intro h
  refine hP0 (le_bot_iff.mp fun x hx => ?_)
  have hmem : (integerAut K (σ p K a)⁻¹) x ∈ conjIdeal p K P a :=
    Ideal.mem_map_of_mem _ hx
  rw [h, Ideal.mem_bot] at hmem
  have := (integerAut K (σ p K a)⁻¹).injective (by simpa using hmem)
  simpa using this

open scoped Classical in
/-- **Descent step (general form).**  If `Γ`'s multiplicity at every prime is
the sum of `a` over the fiber `{a | σ_a⁻¹ P = Q}`, then `P ^ (pθ) = (Γ)` in the group of
fractional-ideal units — which is exactly the hypothesis `hΓ` of
`theta_principal_of_gauss_quotient`.

The single hypothesis `hall` replaces the earlier three (`hinj`, `hat`, `hout`).  That matters
mathematically, not just cosmetically: `hinj` said the conjugates `σ_a⁻¹ P` are pairwise
distinct, which holds **only** when the decomposition group of `P` is trivial, i.e. when `ell`
splits completely in `ℚ(ζ_p)`.  In general the conjugates repeat along the decomposition group,
and the exponent at each prime is the orbit sum that `hall` records.

`hall` is an input, not a theorem: it is what the Gauss-sum valuation has to supply, after the
valuation is transported from the conductor-`ell*(ell^f-1)` tower back to `ℚ(ζ_p)`.  That
transport is not done. -/
lemma ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP0 : P ≠ ⊥)
    (γ : 𝓞 K) (hγ : γ ≠ 0) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hall : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      emultiplicity Q (Ideal.span {γ})
        = ∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q),
            (((a : ZMod p).val : ℕ) : ℕ∞)) :
    ipow p K (idealUnit K P hP0) (pθ p K) = principalIdeal K u := by
  have hspan : (Ideal.span {γ} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hγ
  have hfac : Ideal.span {γ}
      = ∏ a : (ZMod p)ˣ, conjIdeal p K P a ^ ((a : ZMod p).val : ℕ) :=
    span_eq_prod_pow_of_emultiplicity_fiber Finset.univ (conjIdeal p K P)
      (fun a => ((a : ZMod p).val : ℕ)) hγ
      (fun a _ => conjIdeal_isPrime p K P a) (fun a _ => conjIdeal_ne_bot p K P hP0 a)
      (fun Q hQ hQ0 => hall Q hQ hQ0)
  have hJ : ∀ a : (ZMod p)ˣ, a ∈ (Finset.univ : Finset (ZMod p)ˣ) →
      ((idealAct K (σ p K a)⁻¹ (idealUnit K P hP0) : FracIdeal K))
        = ((conjIdeal p K P a : Ideal (𝓞 K)) : FracIdeal K) :=
    fun a _ => idealAct_idealUnit K (σ p K a)⁻¹ P hP0
  have hunits : idealUnit K (Ideal.span {γ}) hspan
      = ∏ a : (ZMod p)ˣ, (idealAct K (σ p K a)⁻¹ (idealUnit K P hP0))
          ^ ((a : ZMod p).val : ℕ) :=
    idealUnit_eq_prod_pow Finset.univ (conjIdeal p K P)
      (fun a => ((a : ZMod p).val : ℕ)) (Ideal.span {γ}) hspan hfac
      (fun a => idealAct K (σ p K a)⁻¹ (idealUnit K P hP0)) hJ
  rw [ipow_pθ_eq_prod p K (idealUnit K P hP0)]
  simp only [zpow_natCast]
  rw [← hunits, idealUnit_span_eq_principalIdeal γ u hu hspan]

/-- The totally-split special case. It is *derived* from the fiber form rather than proved
separately, so there is a single proof. `hinj` is false in general — prefer
`ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber`. -/
lemma ipow_pθ_eq_principalIdeal_of_emultiplicity
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP0 : P ≠ ⊥)
    (γ : 𝓞 K) (hγ : γ ≠ 0) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hinj : ∀ a b : (ZMod p)ˣ, conjIdeal p K P a = conjIdeal p K P b → a = b)
    (hat : ∀ a : (ZMod p)ˣ, emultiplicity (conjIdeal p K P a) (Ideal.span {γ})
      = (((a : ZMod p).val : ℕ) : ℕ∞))
    (hout : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      (∀ a : (ZMod p)ˣ, Q ≠ conjIdeal p K P a) →
      emultiplicity Q (Ideal.span {γ}) = 0) :
    ipow p K (idealUnit K P hP0) (pθ p K) = principalIdeal K u := by
  classical
  refine ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber p K P hP0 γ hγ u hu
    fun Q hQ hQ0 => ?_
  by_cases hmem : ∃ b : (ZMod p)ˣ, conjIdeal p K P b = Q
  · obtain ⟨b, hb⟩ := hmem
    have hfilter :
        (Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q)) = {b} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj a b (h.trans hb.symm), fun h => h ▸ hb⟩
    rw [hfilter, Finset.sum_singleton, ← hb]
    exact hat b
  · have hne : ∀ a : (ZMod p)ˣ, Q ≠ conjIdeal p K P a :=
      fun a h => hmem ⟨a, h.symm⟩
    have hfilter :
        (Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q)) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hne a h.symm
    rw [hfilter, Finset.sum_empty]
    exact hout Q hQ hQ0 hne

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.Fiber. -/

section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators Pointwise

open scoped Classical in
lemma conjIdeal_fiber_sum_eq_orbit_sum
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (hcop : ell.Coprime p) (b : (ZMod p)ˣ) :
    (∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ =>
      conjIdeal p K P a = conjIdeal p K P b), (a : ZMod p).val) =
      ∑ i ∈ Finset.range (orderOf (ell : ZMod p)),
        ((b : ZMod p).val * ell ^ i) % p := by
  classical
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime ell hcop
  have hu : orderOf u = orderOf (ell : ZMod p) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  have hfiber (a : (ZMod p)ˣ) :
      conjIdeal p K P a = conjIdeal p K P b ↔ a * b⁻¹ ∈ Subgroup.zpowers u := by
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K ell P hcop]
    rw [MulEquiv.mapSubgroup_apply]
    change _ ↔ a * b⁻¹ ∈ (MulAction.stabilizer (K ≃ₐ[ℚ] K) P).map
      (IsCyclotomicExtension.Rat.galEquivZMod p K).toMonoidHom
    rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff]
    change conjIdeal p K P a = conjIdeal p K P b ↔ σ p K (a * b⁻¹) • P = P
    rw [conjIdeal, conjIdeal, ← ideal_pointwise_smul_eq_map,
      ← ideal_pointwise_smul_eq_map, inv_smul_eq_iff, ← mul_smul]
    change P = (σ p K a * (σ p K b)⁻¹) • P ↔ σ p K (a * b⁻¹) • P = P
    have hinv : σ p K (b⁻¹) = (σ p K b)⁻¹ := by
      exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_inv b
    rw [σ_mul, hinv]
    exact eq_comm
  symm
  refine Finset.sum_bij (fun i _ => b * u ^ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfiber]
    simp [mul_comm, mul_left_comm]
  · intro i hi j hj hij
    apply pow_injOn_Iio_orderOf (x := u)
    · simpa only [Set.mem_Iio, hu] using Finset.mem_range.mp hi
    · simpa only [Set.mem_Iio, hu] using Finset.mem_range.mp hj
    · exact mul_left_cancel hij
  · intro a ha
    have ha' := (hfiber a).mp (Finset.mem_filter.mp ha).2
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at ha'
    obtain ⟨i, hi, hai⟩ := ha'
    refine ⟨i, ?_, ?_⟩
    · simpa only [hu] using hi
    · rw [hai]
      simp
  · intro i hi
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, u]

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.CyclotomicLift. -/

section
noncomputable section
namespace Catalan

/-- Coprime cyclotomic layers combine into the product conductor over the rationals. -/
lemma cyclotomic_tower_mul (p ell : ℕ) [NeZero p] [NeZero ell]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcop : p.Coprime ell) :
    IsCyclotomicExtension {p * ell} ℚ (CyclotomicField ell K) := by
  let E := CyclotomicField ell K
  let : IsCyclotomicExtension ({p} ∪ {ell}) ℚ E :=
    IsCyclotomicExtension.trans {p} {ell} ℚ K E (algebraMap K E).injective
  apply (IsCyclotomicExtension.iff_singleton (p * ell) ℚ E).mpr
  constructor
  · have hp := (IsCyclotomicExtension.zeta_spec p ℚ K).map_of_injective
      (algebraMap K E).injective
    have he := IsCyclotomicExtension.zeta_spec ell K E
    exact ⟨_, by simpa only [hcop.lcm_eq_mul] using
      hp.pow_mul_pow_lcm he (NeZero.ne _) (NeZero.ne _)⟩
  · intro x
    have hx := IsCyclotomicExtension.adjoin_roots (S := ({p} ∪ {ell})) (A := ℚ) x
    apply Algebra.adjoin_mono _ hx
    intro z hz
    rcases hz with ⟨n, hn, hn0, hz⟩
    simp only [Set.mem_union, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · simp only [Set.mem_ofPred_eq, pow_mul, hz, one_pow]
    · change z ^ (_ * _) = 1
      rw [mul_comm, pow_mul, hz, one_pow]


/-- A base cyclotomic automorphism extends while fixing the canonical additive root.
The extension is constructed by the Chinese remainder theorem. -/
lemma exists_cyclotomic_lift (p ell : ℕ) [hp : Fact p.Prime] [NeZero ell]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcop : p.Coprime ell) (a : (ZMod p)ˣ) :
    ∃ s : CyclotomicField ell K ≃+* CyclotomicField ell K,
      s (IsCyclotomicExtension.zeta ell K (CyclotomicField ell K)) =
        IsCyclotomicExtension.zeta ell K (CyclotomicField ell K) ∧
      ∀ x : K, s (algebraMap K (CyclotomicField ell K) x) =
        algebraMap K (CyclotomicField ell K) (σ p K a x) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let E := CyclotomicField ell K
  let : NumberField E := IsCyclotomicExtension.numberField {ell} K E
  let : IsCyclotomicExtension {p * ell} ℚ E := cyclotomic_tower_mul p ell K hcop
  let b := Nat.chineseRemainder hcop (a : ZMod p).val 1
  have hbp : b.val.Coprime p := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1,
      ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime a
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2,
      ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left ell
  let u : (ZMod (p * ell))ˣ := ZMod.unitOfCoprime b.val (hbp.mul_right hbe)
  let s := (IsCyclotomicExtension.Rat.galEquivZMod (p * ell) E).symm u
  have hs (x : E) (hx : x ^ (p * ell) = 1) : s x = x ^ b.val := by
    have hs := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      (p * ell) E s hx
    simp only [s, MulEquiv.apply_symm_apply, u, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at hs
    exact hs.trans (pow_eq_pow_mod b.val hx).symm
  have hroot := IsCyclotomicExtension.zeta_spec ell K E
  refine ⟨s.toRingEquiv, ?_, ?_⟩
  · change s _ = _
    rw [hs _ (by rw [mul_comm, pow_mul, hroot.pow_eq_one, one_pow]),
      pow_eq_pow_mod b.val hroot.pow_eq_one, b.prop.2,
      ← pow_eq_pow_mod 1 hroot.pow_eq_one, pow_one]
  · have heq : s.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K E) =
        (IsScalarTower.toAlgHom ℚ K E).comp (σ p K a).toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, IsScalarTower.toAlgHom_apply, σ_apply_ζ, map_pow]
      have hm : (algebraMap K E (ζ p K)) ^ p = 1 := by
        rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
      rw [hs _ (by rw [pow_mul, hm, one_pow]),
        pow_eq_pow_mod b.val hm, b.prop.1, ← pow_eq_pow_mod _ hm]
    intro x
    exact DFunLike.congr_fun heq x


/-- The distinct-prime specialization of the CRT lift. -/
lemma exists_cyclotomic_lift_of_ne (p ell : ℕ) [hp : Fact p.Prime]
    [he : Fact ell.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hne : p ≠ ell) (a : (ZMod p)ˣ) :
    ∃ s : CyclotomicField ell K ≃+* CyclotomicField ell K,
      s (IsCyclotomicExtension.zeta ell K (CyclotomicField ell K)) =
        IsCyclotomicExtension.zeta ell K (CyclotomicField ell K) ∧
      ∀ x : K, s (algebraMap K (CyclotomicField ell K) x) =
        algebraMap K (CyclotomicField ell K) (σ p K a x) := by
  let : NeZero ell := ⟨he.out.ne_zero⟩
  exact exists_cyclotomic_lift p ell K ((Nat.coprime_primes hp.out he.out).mpr hne) a

/-- The quotient of Gauss sums satisfies the cyclotomic automorphism identity
without a supplied extension automorphism. -/
lemma exists_cyclotomicTraceGaussSum_quotient_power
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F]
    (hne : p ≠ ringChar F) (χ : MulChar F K) (hχ : χ ^ p = 1)
    (a : (ZMod p)ˣ) (Γ : K)
    (hΓ : cyclotomicTraceGaussSum χ ^ p =
      algebraMap K (CyclotomicField (ringChar F) K) Γ) :
    ∃ δ : Kˣ, (δ : K) ^ p = Γ ^ (a : ZMod p).val / σ p K a Γ := by
  let E := CyclotomicField (ringChar F) K
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let : IsGalois K E := IsCyclotomicExtension.isGalois {ringChar F} K E
  let : FiniteDimensional K E := IsCyclotomicExtension.finite_of_singleton (ringChar F) K E
  obtain ⟨s, hsζ, hslift⟩ := exists_cyclotomic_lift_of_ne p (ringChar F) K hne a
  obtain ⟨δ, _, hδ⟩ := exists_traceGaussSum_quotient_power χ hχ (ζ_spec p K)
    (IsCyclotomicExtension.zeta_spec (ringChar F) K E) (σ p K a).toRingEquiv s
    (a : ZMod p).val (σ_apply_ζ p K a) hsζ hslift Γ hΓ
  exact ⟨δ, hδ⟩


end Catalan
end
end

/- Adapted from Catalan.Stickelberger.TowerLift. -/

section
noncomputable section
namespace Catalan

 theorem exists_cyclotomic_tower_lift
    (p ell m N : ℕ) [Fact p.Prime] [NeZero ell] [NeZero m]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (hN : N = ell * m) (hcop : ell.Coprime m) (hpm : p ∣ m)
    {z : L} (hz : IsPrimitiveRoot z ell) (a : (ZMod p)ˣ) :
    ∃ s : L ≃+* L, s z = z ∧
      ∀ x : K, s (algebraMap K L x) = algebraMap K L (σ p K a x) := by
  subst N
  have instLocal1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨c, hc⟩ := ZMod.unitsMap_surjective hpm a
  have hcp : (c : ZMod m).val % p = (a : ZMod p).val := by
    have hc' := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hc
    rw [ZMod.unitsMap_val] at hc'
    simpa only [ZMod.cast_eq_val, ZMod.val_natCast] using congrArg ZMod.val hc'
  let b := Nat.chineseRemainder hcop 1 (c : ZMod m).val
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1,
      ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left ell
  have hbm : b.val.Coprime m := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2,
      ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime c
  have hbp : b.val % p = (a : ZMod p).val := by
    calc
      b.val % p = (b.val % m) % p := (Nat.mod_mod_of_dvd b.val hpm).symm
      _ = ((c : ZMod m).val % m) % p := congrArg (· % p) b.prop.2
      _ = (c : ZMod m).val % p := Nat.mod_mod_of_dvd _ hpm
      _ = (a : ZMod p).val := hcp
  let u : (ZMod (ell * m))ˣ := ZMod.unitOfCoprime b.val (hbe.mul_right hbm)
  let s := (IsCyclotomicExtension.Rat.galEquivZMod (ell * m) L).symm u
  have hs (x : L) (hx : x ^ (ell * m) = 1) : s x = x ^ b.val := by
    have hs := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      (ell * m) L s hx
    simp only [s, MulEquiv.apply_symm_apply, u, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at hs
    exact hs.trans (pow_eq_pow_mod b.val hx).symm
  refine ⟨s.toRingEquiv, ?_, ?_⟩
  · change s z = z
    rw [hs _ (by rw [pow_mul, hz.pow_eq_one, one_pow]),
      pow_eq_pow_mod b.val hz.pow_eq_one, b.prop.1,
      ← pow_eq_pow_mod 1 hz.pow_eq_one, pow_one]
  · have heq : s.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K L) =
        (IsScalarTower.toAlgHom ℚ K L).comp (σ p K a).toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, IsScalarTower.toAlgHom_apply, σ_apply_ζ, map_pow]
      have hm : (algebraMap K L (ζ p K)) ^ p = 1 := by
        rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
      have hroot : (algebraMap K L (ζ p K)) ^ (ell * m) = 1 := by
        obtain ⟨k, hk⟩ := hpm
        rw [hk, ← mul_assoc, mul_comm ell p, mul_assoc, pow_mul, hm, one_pow]
      rw [hs _ hroot, pow_eq_pow_mod b.val hm, hbp]
    intro x
    exact DFunLike.congr_fun heq x

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.Equivariance. -/

section
/-! # Galois and multiplicity equivariance

* Gauss sums are natural in the coefficient ring when the root of unity is fixed:
  `σ (g χ) = g (χ ∘ σ)`.  This is the Galois action that turns `χ` into `χ ^ b`.
* Multiplicity is invariant under a multiplicative equivalence, hence under transporting both
  the prime and the ideal along a ring automorphism.  This is what relates the multiplicity at a
  conjugate prime `σ_b⁻¹ P` to the multiplicity at `P` of the conjugated element.
-/


noncomputable section
namespace Catalan.Stickelberger

/-- 固定 `ζ` 的环同态把 Gauss 和送到「特征复合 `σ`」的 Gauss 和。 -/
lemma integralTraceGaussSum_ringHom_of_fixed_root
    {ell : ℕ} [Fact ell.Prime] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (σ : A →+* A) (hσζ : σ ζ = ζ) :
    σ (integralTraceGaussSum χ hζ) = integralTraceGaussSum (χ.ringHomComp σ) hζ := by
  simp only [integralTraceGaussSum, gaussSum, map_sum, map_mul, map_pow,
    AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply, MulChar.ringHomComp_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [hσζ]

/-- 重数在乘法同构下不变。 -/
lemma emultiplicity_mulEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (a b : M) :
    emultiplicity (e a) (e b) = emultiplicity a b := by
  refine ENat.eq_of_forall_natCast_le_iff fun k => ?_
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity, ← map_pow]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨e.symm c, by simpa using congrArg e.symm hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨e c, by rw [← map_mul, ← hc]⟩

/-- 环自同构在理想上诱导的乘法同构。 -/
def idealMapMulEquiv {A : Type*} [CommRing A] (e : A ≃+* A) : Ideal A ≃* Ideal A where
  toFun I := Ideal.map (e : A →+* A) I
  invFun I := Ideal.map (e.symm : A →+* A) I
  left_inv I := by
    show Ideal.map (e.symm : A →+* A) (Ideal.map (e : A →+* A) I) = I
    rw [Ideal.map_map]
    simp
  right_inv I := by
    show Ideal.map (e : A →+* A) (Ideal.map (e.symm : A →+* A) I) = I
    rw [Ideal.map_map]
    simp
  map_mul' I J := Ideal.map_mul _ _ _

@[simp] lemma idealMapMulEquiv_apply {A : Type*} [CommRing A] (e : A ≃+* A) (I : Ideal A) :
    idealMapMulEquiv e I = Ideal.map (e : A →+* A) I := rfl

/-- **重数的 Galois 等变性。**  把素理想与理想同时沿环自同构搬运，重数不变。 -/
lemma emultiplicity_ideal_map {A : Type*} [CommRing A] (e : A ≃+* A) (Q I : Ideal A) :
    emultiplicity (Ideal.map (e : A →+* A) Q) (Ideal.map (e : A →+* A) I)
      = emultiplicity Q I := by
  simpa only [idealMapMulEquiv_apply] using emultiplicity_mulEquiv (idealMapMulEquiv e) Q I

/-- 主理想版本：搬运素理想等于反向搬运生成元。 -/
lemma emultiplicity_ideal_map_span {A : Type*} [CommRing A] (e : A ≃+* A) (Q : Ideal A) (x : A) :
    emultiplicity (Ideal.map (e : A →+* A) Q) (Ideal.span {e x}) = emultiplicity Q (Ideal.span {x}) := by
  rw [← emultiplicity_ideal_map e Q (Ideal.span {x}), Ideal.map_span]
  congr 2
  simp

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.Transfer. -/

section
/-! # Cyclotomic tower and valuation transfer

Two independent ingredients of the transfer of a Gauss-sum valuation from the big
cyclotomic tower of conductor `ell * (ell ^ f - 1)` down to `ℚ(ζ_p)`:

* `isCyclotomicExtension_tower`: the intermediate field `ℚ(ζ_p)` really sits inside the
  big cyclotomic field whenever `p ∣ N`, with the cyclotomic structure on both steps;
* `emultiplicity_map_eq_ramificationIdx_mul`: multiplicities upstairs are multiplicities
  downstairs scaled by the ramification index.

Neither computes a Gauss-sum valuation; the transfer itself is not assembled here.
-/


noncomputable section
namespace Catalan.Stickelberger

open Ideal UniqueFactorizationMonoid IsCyclotomicExtension

/-- 记号：`L` 中由 `p` 次单位根生成的子代数，即 `ℚ(ζ_p)` 在 `L` 里的实现。 -/
abbrev cycloSub (p : ℕ) (L : Type*) [Field L] [Algebra ℚ L] :=
  Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}

/-- **圆分赋值转移所需的圆分塔存在。** 若 `p ∣ N` 且 `L` 是导子 `N` 的圆分域，
则 `L` 内部就有一个中间域 `ℚ(ζ_p)`：它对 `ℚ` 是导子 `p` 的圆分扩张，而 `L` 对它是导子 `N` 的圆分扩张。

这正是把赋值从大塔搬回 `ℚ(ζ_p)` 所需的塔结构。注意 `p ∣ ell^f − 1 ∣ N`（`N = ell·(ell^f−1)`），
所以这个可除性条件在 Stickelberger 的设定下自动成立。 -/
lemma isCyclotomicExtension_tower (N p : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {N} ℚ L] :
    IsCyclotomicExtension {p} ℚ (cycloSub p L) ∧
      IsCyclotomicExtension {N} (cycloSub p L) L := by
  have hbig : IsCyclotomicExtension ({N} ∪ {p}) ℚ L :=
    of_union_of_dvd (n := p) ℚ L ⟨N, rfl, hN, hdvd⟩
  have hbig' : IsCyclotomicExtension (({p} : Set ℕ) ∪ {N}) ℚ L := by
    rwa [Set.union_comm]
  refine ⟨union_left ({p} : Set ℕ) (({p} : Set ℕ) ∪ {N}) ℚ L Set.subset_union_left, ?_⟩
  exact union_right ({p} : Set ℕ) ({N} : Set ℕ) ℚ L


/-- `P` 位于 `q` 上方时，`q` 推到 `B` 后落在 `P` 之内。 -/
lemma ramTransfer_map_le {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (q : Ideal A) (P : Ideal B) [P.LiesOver q] :
    Ideal.map (algebraMap A B) q ≤ P :=
  Ideal.map_le_of_le_comap (P.over_def q).le

/-- **分歧指数就是 `q` 推上去之后在 `P` 处的重数**（`emultiplicity` 版本）。 -/
lemma ramTransfer_emultiplicity_map_self {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] (q : Ideal A) (P : Ideal B)
    [P.IsPrime] [P.LiesOver q] (hmap : Ideal.map (algebraMap A B) q ≠ ⊥) :
    emultiplicity P (Ideal.map (algebraMap A B) q) = (P.ramificationIdx A : ℕ∞) := by
  have hP0 : P ≠ ⊥ := fun h => hmap (le_bot_iff.mp (h ▸ ramTransfer_map_le q P))
  have hmap0 : Ideal.map (algebraMap A B) q ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hmap
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count q P hmap,
    emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hmap0, normalize_eq]

/-- 不位于 `P` 下方的素理想推上去之后不被 `P` 整除。 -/
lemma ramTransfer_emultiplicity_map_eq_zero {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] (q : Ideal A) (P : Ideal B)
    [hq : q.IsMaximal] [P.IsPrime] [P.LiesOver q] {q' : Ideal A} (hq' : q'.IsPrime)
    (hq'0 : q' ≠ ⊥) (hne : q' ≠ q) :
    emultiplicity P (Ideal.map (algebraMap A B) q') = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hle : Ideal.map (algebraMap A B) q' ≤ P := Ideal.dvd_iff_le.mp hdvd
  have hsub : q' ≤ q := by
    rw [P.over_def q]
    intro x hx
    rw [Ideal.mem_under]
    exact hle (Ideal.mem_map_of_mem _ hx)
  exact hne ((hq'.isMaximal hq'0).eq_of_le hq.ne_top hsub)

/-- 赋值随分歧指数放大：`A ⊆ B` 都是 Dedekind 整环，`P` 是 `B` 的极大理想、位于 `A` 的极大理想 `q`
上方，则 `A` 的任意非零理想 `I` 推到 `B` 后在 `P` 处的重数，等于它在 `q` 处的重数乘 `e(P/q)`。 -/
lemma emultiplicity_map_eq_ramificationIdx_mul
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (q : Ideal A) (P : Ideal B) [q.IsMaximal] [P.IsMaximal] [P.LiesOver q]
    (hmap : Ideal.map (algebraMap A B) q ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    emultiplicity P (Ideal.map (algebraMap A B) I)
      = (P.ramificationIdx A : ℕ∞) * emultiplicity q I := by
  classical
  have hq0 : q ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hmap
    exact hmap rfl
  have hP0 : P ≠ ⊥ := fun h => hmap (le_bot_iff.mp (h ▸ ramTransfer_map_le q P))
  have hqprime : Prime q := Ideal.prime_of_isPrime hq0 inferInstance
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 inferInstance
  have hram : emultiplicity P (Ideal.map (algebraMap A B) q) = (P.ramificationIdx A : ℕ∞) :=
    ramTransfer_emultiplicity_map_self q P hmap
  -- 素理想情形
  have hprime_case : ∀ p : Ideal A, Prime p →
      emultiplicity P (Ideal.map (algebraMap A B) p)
        = (P.ramificationIdx A : ℕ∞) * emultiplicity q p := by
    intro p hp
    by_cases hpq : p = q
    · subst hpq
      have h1 : emultiplicity p p = 1 := by
        simpa using emultiplicity_pow_self_of_prime hp 1
      rw [hram, h1, mul_one]
    · have hp0 : p ≠ ⊥ := by simpa only [Ideal.zero_eq_bot] using hp.ne_zero
      rw [ramTransfer_emultiplicity_map_eq_zero q P (Ideal.isPrime_of_prime hp) hp0 hpq,
        emultiplicity_eq_zero_of_ne inferInstance (Ideal.isPrime_of_prime hp) hp0
          (Ne.symm hpq), mul_zero]
  -- 对 `I` 的素分解归纳
  have key : ∀ J : Ideal A, J ≠ 0 →
      emultiplicity P (Ideal.map (algebraMap A B) J)
        = (P.ramificationIdx A : ℕ∞) * emultiplicity q J := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => absurd rfl h
    | h₂ x hx =>
        intro _
        rw [Ideal.isUnit_iff] at hx
        subst hx
        rw [Ideal.map_top]
        simp only [← Ideal.one_eq_top, emultiplicity_of_one_right hPprime.not_isUnit,
          emultiplicity_of_one_right hqprime.not_isUnit, mul_zero]
    | h₃ a p ha hp ih =>
        intro _
        rw [Ideal.map_mul, emultiplicity_mul hPprime, emultiplicity_mul hqprime, mul_add,
          ih ha, hprime_case p hp]
  exact key I (by simpa only [Ideal.zero_eq_bot] using hI)

/-! ### 塔中的分歧指数

⚠ 下面这条把三个塔实例（`Algebra (𝓞 K) (𝓞 L)`、`IsScalarTower`、`Module.Flat`）当作**假设**；
此处没有为实际的 `ℚ(ζ_p) ⊆ ℚ(ζ_N)` 构造这些实例。 -/

open NumberField in
/-- 塔中分歧指数的商：`ell` 在大圆分域 `L`（导子 `N = ell·(ell^f−1)`）中全分歧、指数 `ell−1`，
在 `K = ℚ(ζ_p)` 中不分歧、指数 `1`，故 `P` 对 `𝓞 K` 的分歧指数是 `ell−1`。 -/
lemma ramificationIdx_tower_eq (ell p f m N : ℕ) [Fact ell.Prime] [Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower ℤ (𝓞 K) (𝓞 L)] [Module.Flat (𝓞 K) (𝓞 L)]
    (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(ell : ℤ)})] [P.LiesOver q]
    (hell : 2 < ell) (hne : ell ≠ p) (hf : 0 < f)
    (hm : m = ell ^ f - 1) (hN : N = ell * m) :
    P.ramificationIdx (𝓞 K) = ell - 1 := by
  have hEllNotDvdP : ¬ell ∣ p := by
    intro hdiv
    apply hne
    exact (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime ell)
      (Fact.out : Nat.Prime p)).mp hdiv
  have hmNotDvd : ¬ell ∣ m := not_dvd_of_eq_pow_sub_one hell hf hm
  have hPZ : P.ramificationIdx ℤ = ell - 1 := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (p := ell) (k := 0) (m := m)
      N L P (by rw [hN, pow_one]) hmNotDvd
    simpa using h
  have hqZ : q.ramificationIdx ℤ = 1 := by
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ell K q hEllNotDvdP
  have htower : P.ramificationIdx ℤ =
      q.ramificationIdx ℤ * P.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower q P
  rw [hPZ, hqZ] at htower
  simpa using htower.symm

/-- 中间域形式的圆分塔：`p ∣ N` 时，`ℚ(ζ_N)` 内由 `p` 次单位根生成的**中间域**
对 `ℚ` 是导子 `p` 的圆分扩张。子代数形式合不出 `Field` 实例，中间域形式可以。 -/
lemma isCyclotomicExtension_intermediateField (N p : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] :
    IsCyclotomicExtension {p} ℚ
      (IntermediateField.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}) := by
  have hcyclo :
      IsCyclotomicExtension {p} ℚ
        (Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}) :=
    (isCyclotomicExtension_tower N p hN hdvd L).1
  have hadjoin :
      (IntermediateField.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}).toSubalgebra =
        Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1} :=
    IntermediateField.adjoin_toSubalgebra _
  exact IsCyclotomicExtension.equiv ({p} : Set ℕ) ℚ _ (h := hcyclo)
    (Subalgebra.equivOfEq _ _ hadjoin.symm)

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.DigitResidue. -/

section
/-! Conversion of a base-b digit sum into a cyclic sum of residues. -/

open scoped BigOperators

namespace Catalan.Stickelberger

private lemma digitResidue_unroll (b m : ℕ) (r t : ℕ → ℕ)
    (hrec : ∀ i, b * r i = m * t i + r (i + 1)) (f : ℕ) :
    b ^ f * r 0 = m * (∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i)) + r f := by
  induction f with
  | zero => simp
  | succ f ih =>
      rw [Nat.pow_succ', mul_assoc, ih]
      rw [Nat.mul_add, hrec f]
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
      have hsum :
          (∑ i ∈ Finset.range f, t i * b ^ (f - i)) =
            ∑ i ∈ Finset.range f, (t i * b ^ (f - 1 - i)) * b := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < f := Finset.mem_range.mp hi
        have hsub : f - i = (f - 1 - i) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        ring
      rw [hsum]
      rw [← Finset.sum_mul]
      simp only [Nat.sub_self, pow_zero, one_mul]
      ring

private lemma digitResidue_sum_rev (f : ℕ) (g : Fin f → ℕ) :
    (List.ofFn (fun i : Fin f ↦ g (Fin.rev i))).sum = ∑ i : Fin f, g i := by
  rw [List.sum_ofFn]
  exact Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma digitResidue_ofDigits_ofFn (b f : ℕ) (g : Fin f → ℕ) :
    Nat.ofDigits b (List.ofFn g) = ∑ i : Fin f, g i * b ^ i.val := by
  induction f with
  | zero => simp
  | succ f ih =>
      rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
      rw [ih]
      simp only [Fin.val_zero, pow_zero, mul_one]
      have htail :
          (∑ i : Fin f, g i.succ * b ^ i.succ.val) =
            b * ∑ i : Fin f, g i.succ * b ^ i.val := by
        rw [Finset.mul_sum Finset.univ (fun i : Fin f ↦ g i.succ * b ^ i.val) b]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Fin.val_succ, Nat.pow_succ]
        ring
      rw [htail]

private lemma digitResidue_weight (b f : ℕ) (t : ℕ → ℕ) :
    (∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i)) =
      ∑ i : Fin f, t (Fin.rev i) * b ^ i.val := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ t i * b ^ (f - 1 - i)) f]
  exact Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
    (fun _ ↦ by simp) (fun i _ ↦ by
      simp only [Fin.rev_rev]
      congr 2
      dsimp [Fin.rev]
      omega)

private lemma digitResidue_sum_shift (f : ℕ) (r : ℕ → ℕ) (hcycle : r f = r 0) :
    (∑ i ∈ Finset.range f, r (i + 1)) = ∑ i ∈ Finset.range f, r i := by
  rw [Finset.sum_range, Finset.sum_range]
  have hs := Fin.sum_univ_succ (fun j : Fin (f + 1) ↦ r j.val)
  have hc := Fin.sum_univ_castSucc (fun j : Fin (f + 1) ↦ r j.val)
  have heq :
      r 0 + (∑ i : Fin f, r i.succ.val) =
        (∑ i : Fin f, r i.castSucc.val) + r f := by
    calc
      r 0 + (∑ i : Fin f, r i.succ.val) = ∑ j : Fin (f + 1), r j.val := by
        simpa only [Fin.val_zero, Fin.val_succ] using hs.symm
      _ = (∑ i : Fin f, r i.castSucc.val) + r f := by
        simpa only [Fin.val_castSucc, Fin.val_last] using hc
  simp only [Fin.val_castSucc, Fin.val_succ] at heq
  omega

private lemma digitResidue_sumrec (b m f : ℕ) (r t : ℕ → ℕ)
    (hrec : ∀ i, b * r i = m * t i + r (i + 1)) :
    b * (∑ i ∈ Finset.range f, r i) =
      m * (∑ i ∈ Finset.range f, t i) + ∑ i ∈ Finset.range f, r (i + 1) := by
  rw [Finset.mul_sum (Finset.range f) (fun i ↦ r i) b]
  rw [Finset.mul_sum (Finset.range f) (fun i ↦ t i) m]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl]
  intro i hi
  exact hrec i

private lemma digitResidue_hmod (b m a i : ℕ) :
    (a * b ^ (i + 1)) % m = (b * ((a * b ^ i) % m)) % m := by
  calc
    (a * b ^ (i + 1)) % m = (a * b ^ i * b) % m := by
      rw [pow_succ']
      congr 1
      ring
    _ = ((a * b ^ i) % m * (b % m)) % m := by
      rw [Nat.mul_mod]
    _ = ((b % m) * ((a * b ^ i) % m)) % m := by
      congr 1
      ring
    _ = (b * ((a * b ^ i) % m)) % m := by
      symm
      simpa only [Nat.mod_mod] using Nat.mul_mod b ((a * b ^ i) % m) m

lemma mul_digitSum_eq_mul_sum_mod (b f m d a : ℕ)
    (hb : 1 < b) (hf : 0 < f) (hm : 1 < m)
    (hdm : d * m = b ^ f - 1) (ha : a < m) :
    m * (b.digits (d * a)).sum =
      (b - 1) * ∑ i ∈ Finset.range f, (a * b ^ i) % m := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < m := by omega
  let r : ℕ → ℕ := fun i ↦ (a * b ^ i) % m
  let t : ℕ → ℕ := fun i ↦ b * r i / m
  have hr_lt : ∀ i, r i < m := by
    intro i
    exact Nat.mod_lt _ hm0
  have hrec : ∀ i, b * r i = m * t i + r (i + 1) := by
    intro i
    dsimp [r, t]
    rw [digitResidue_hmod]
    have h := Nat.div_add_mod' (b * ((a * b ^ i) % m)) m
    nlinarith
  have hrf : r f = a := by
    dsimp [r]
    have hpow0 : 0 < b ^ f := Nat.pow_pos hb0
    have hpow : b ^ f = 1 + (b ^ f - 1) := by omega
    have hmul : a * b ^ f = a + m * (d * a) := by
      rw [hpow, Nat.mul_add, ← hdm]
      ring
    rw [hmul]
    have hcomm : m * (d * a) = (d * a) * m := by ring
    rw [hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hunroll := digitResidue_unroll b m r t hrec f
  have hpow_d : b ^ f = 1 + d * m := by
    have hpow0 : 0 < b ^ f := Nat.pow_pos hb0
    have hpow : b ^ f = 1 + (b ^ f - 1) := by omega
    rw [hpow, ← hdm]
  have hexpand : d * a = ∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i) := by
    dsimp [r] at hunroll hrf
    rw [hrf] at hunroll
    rw [hpow_d] at hunroll
    simp [Nat.mod_eq_of_lt ha] at hunroll
    nlinarith [hunroll]
  have ht_lt : ∀ i, t i < b := by
    intro i
    apply (Nat.div_lt_iff_lt_mul hm0).2
    exact Nat.mul_lt_mul_of_pos_left (hr_lt i) (by omega)
  let L : List ℕ := List.ofFn (fun i : Fin f ↦ t (Fin.rev i))
  have hLlen : L.length = f := by
    simp [L]
  have hLmem : ∀ x ∈ L, x < b := by
    intro x hx
    change x ∈ List.ofFn (fun i : Fin f ↦ t (Fin.rev i)) at hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ht_lt (Fin.rev i)
  have hLnum : Nat.ofDigits b L = d * a := by
    have hnum := digitResidue_ofDigits_ofFn b f (fun i : Fin f ↦ t (Fin.rev i))
    dsimp [L]
    calc
      Nat.ofDigits b (List.ofFn (fun i : Fin f ↦ t (Fin.rev i))) =
          ∑ i : Fin f, t (Fin.rev i) * b ^ i.val := hnum
      _ = ∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i) :=
        (digitResidue_weight b f t).symm
      _ = d * a := hexpand.symm
  have hLdigits : (b.digits (Nat.ofDigits b L)).sum = L.sum := by
    apply Nat.sum_digits_ofDigits_eq_sum hb
    exact ⟨hLlen, hLmem⟩
  have hdsum : (b.digits (d * a)).sum = ∑ i : Fin f, t i := by
    rw [← hLnum, hLdigits]
    simpa [L] using digitResidue_sum_rev f (fun i : Fin f ↦ t i)
  have hr0 : r 0 = a := by
    dsimp [r]
    simp [Nat.mod_eq_of_lt ha]
  have hshift :
      (∑ i ∈ Finset.range f, r (i + 1)) = ∑ i ∈ Finset.range f, r i := by
    apply digitResidue_sum_shift f r
    exact hrf.trans hr0.symm
  have hsumrec := digitResidue_sumrec b m f r t hrec
  have hsumrec' :
      b * (∑ i ∈ Finset.range f, r i) =
        m * (∑ i ∈ Finset.range f, t i) + ∑ i ∈ Finset.range f, r i := by
    rw [hshift] at hsumrec
    exact hsumrec
  have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hdsum_range :
      (b.digits (d * a)).sum = ∑ i ∈ Finset.range f, t i := by
    rw [hdsum, Fin.sum_univ_eq_sum_range]
  have hfinal :
      m * (∑ i ∈ Finset.range f, t i) =
        (b - 1) * (∑ i ∈ Finset.range f, r i) := by
    have hmul := congrArg (fun x ↦ x * (∑ i ∈ Finset.range f, r i)) hbsub
    have heq := hmul.trans hsumrec'
    nlinarith [heq]
  calc
    m * (b.digits (d * a)).sum = m * (∑ i ∈ Finset.range f, t i) := by rw [hdsum_range]
    _ = (b - 1) * (∑ i ∈ Finset.range f, r i) := hfinal
    _ = (b - 1) * ∑ i ∈ Finset.range f, (a * b ^ i) % m := by rfl

end Catalan.Stickelberger
end

/- Adapted from Catalan.Stickelberger.Identify. -/

section
/-! # Galois action on an order-dividing-`p` character

The final step in the valuation argument. A ring endomorphism that raises one
primitive `p`-th root of unity to the `b`-th power does the same to every `p`-th root of unity,
hence acts on a character whose values are `p`-th roots of unity by `χ ↦ χ ^ b`.

Also: the ℕ∞ cancellation that turns the ramification-scaled valuation equation into the value
of the multiplicity downstairs.
-/


noncomputable section
namespace Catalan.Stickelberger

/-- 在一个 `p` 次本原单位根上是 `b` 次幂的环同态，在所有 `p` 次单位根上都是 `b` 次幂。 -/
lemma ringHom_apply_eq_pow_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [NeZero p] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    (σ : A →+* A) {b : ℕ} (hσζ : σ ζ = ζ ^ b)
    {x : A} (hx : x ^ p = 1) : σ x = x ^ b := by
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [← hi, map_pow, hσζ, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- **辨识。**  值为 `p` 次单位根的特征，在这样的环同态下正好被抬成 `b` 次幂。
这一步把特征 `χ` 换成 `χ ^ b`。 -/
lemma ringHomComp_eq_pow_of_pow_eq_one
    {F A : Type*} [Field F] [Fintype F] [CommRing A] [IsDomain A]
    {p : ℕ} [NeZero p] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    (χ : MulChar F A) (hχp : ∀ u : Fˣ, (χ (u : F)) ^ p = 1)
    (σ : A →+* A) {b : ℕ} (hσζ : σ ζ = ζ ^ b) :
    χ.ringHomComp σ = χ ^ b := by
  ext u
  rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe]
  exact ringHom_apply_eq_pow_of_pow_eq_one hζ σ hσζ (hχp u)

/-- ℕ∞ 中消去一个非零自然数因子：这把「分歧指数放大后的赋值方程」解成下层的重数。 -/
lemma enat_eq_natCast_of_natCast_mul_eq {e k : ℕ} (he : e ≠ 0) {x : ℕ∞}
    (h : (e : ℕ∞) * x = ((e * k : ℕ) : ℕ∞)) : x = (k : ℕ∞) := by
  induction x using ENat.recTopCoe with
  | top =>
      rw [ENat.mul_top (by exact_mod_cast he)] at h
      exact absurd h.symm (ENat.natCast_ne_top (e * k))
  | coe n =>
      rw [← Nat.cast_mul] at h
      have hnat : e * n = e * k := by exact_mod_cast h
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) hnat]


/-- **赋值公式的算术核心。** 上层的重数是 `p · s_ell(d·b)`（数字和恒等式取 `p` 次幂后的形状），
分歧指数是 `ell − 1`，则下层的重数恰是分解群轨道和 `∑_{i<f} (b·ell^i mod p)`。

指数恒等式由引理 `mul_digitSum_eq_mul_sum_mod`
取 `m := p`，再配 `emultiplicity_map_eq_ramificationIdx_mul` 与 ℕ∞ 的消去。 -/
lemma emultiplicity_eq_orbit_sum
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (q : Ideal A) (P : Ideal B) [q.IsMaximal] [P.IsMaximal] [P.LiesOver q]
    (hmap : Ideal.map (algebraMap A B) q ≠ ⊥)
    (ell p f d b : ℕ) (hell : 1 < ell) (hp : 1 < p) (hf : 0 < f)
    (hdm : d * p = ell ^ f - 1) (hb : b < p)
    (hram : P.ramificationIdx A = ell - 1)
    (γ : A) (hγ : Ideal.span {γ} ≠ ⊥)
    (hup : emultiplicity P (Ideal.map (algebraMap A B) (Ideal.span {γ}))
        = ((p * (ell.digits (d * b)).sum : ℕ) : ℕ∞)) :
    emultiplicity q (Ideal.span {γ})
      = ((∑ i ∈ Finset.range f, (b * ell ^ i) % p : ℕ) : ℕ∞) := by
  -- the ramification scaling
  have hscale := emultiplicity_map_eq_ramificationIdx_mul q P hmap (Ideal.span {γ}) hγ
  rw [hup, hram] at hscale
  -- the digit identity, already proved in the main library
  have hdigit := mul_digitSum_eq_mul_sum_mod ell f p d b hell hf hp hdm hb
  rw [hdigit] at hscale
  -- cancel the ramification index
  exact enat_eq_natCast_of_natCast_mul_eq (by omega) hscale.symm

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.ConjugateValuation. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem emultiplicity_conjIdeal_eq_orbit_sum_of_gaussFamily
    (p ell f m N : ℕ) [Fact p.Prime] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})] [P.LiesOver q]
    (hell : 2 < ell) (hne : ell ≠ p) (hf : 0 < f)
    (hm : m = ell ^ f - 1) (hN : N = ell * m) (hpm : p ∣ m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 K)) (hχp : χ ^ p = 1)
    (τ : MulChar F (𝓞 L))
    (hχτ : χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ (m / p))
    {z : 𝓞 L} (hz : IsPrimitiveRoot z ell)
    (hval : ∀ a : ℕ, a < ell ^ f - 1 →
      emultiplicity P (Ideal.span {gaussFamily τ hz.pow_eq_one a}) = ((ell.digits a).sum : ℕ∞))
    (γ : 𝓞 K) (hγ0 : γ ≠ 0)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ =
      (integralTraceGaussSum (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one) ^ p)
    (b : (ZMod p)ˣ) :
    emultiplicity (Catalan.conjIdeal p K q b) (Ideal.span {γ}) =
      ((∑ i ∈ Finset.range f, ((b : ZMod p).val * ell ^ i) % p : ℕ) : ℕ∞) := by
  classical
  have hmpos : 0 < m := by
    have := Nat.le_self_pow hf.ne' ell
    omega
  have instLocal1 : NeZero m := ⟨hmpos.ne'⟩
  have hcop : ell.Coprime m :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : ell.Prime)).mpr
      (not_dvd_of_eq_pow_sub_one hell hf hm)
  have hzL : IsPrimitiveRoot (z : L) ell :=
    hz.map_of_injective (RingOfIntegers.coe_injective)
  obtain ⟨s, hsz, hs⟩ :=
    Catalan.exists_cyclotomic_tower_lift p ell m N K L hN hcop hpm hzL b
  let e := Catalan.integerAut K (Catalan.σ p K b)
  let sO := RingOfIntegers.mapRingEquiv s
  have hsOz : sO z = z := by
    apply RingOfIntegers.ext
    exact hsz
  have hsO (x : 𝓞 K) :
      sO (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 L) (e x) := by
    apply RingOfIntegers.ext
    exact hs (x : K)
  have hχs : (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))).ringHomComp sO.toRingHom =
      (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) ^ (b : ZMod p).val := by
    ext1 u
    simp only [MulChar.ringHomComp_apply, MulChar.pow_apply_coe]
    change sO (algebraMap (𝓞 K) (𝓞 L) (χ (u : F))) =
      (algebraMap (𝓞 K) (𝓞 L) (χ (u : F))) ^ (b : ZMod p).val
    rw [hsO, ← map_pow]
    congr 1
    apply RingOfIntegers.ext
    have hxu : (χ (u : F)) ^ p = 1 := by
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
        congrArg (fun ψ : MulChar F (𝓞 K) => ψ (u : F)) hχp
    have hxK : (χ (u : F) : K) ^ p = 1 := by
      exact_mod_cast hxu
    change Catalan.σ p K b (χ (u : F) : K) = (χ (u : F) : K) ^ (b : ZMod p).val
    simpa only [Catalan.σ, MulEquiv.apply_symm_apply] using
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K
        (Catalan.σ p K b) hxK
  have hγimage : algebraMap (𝓞 K) (𝓞 L) (e γ) =
      gaussFamily τ hz.pow_eq_one (m / p * (b : ZMod p).val) ^ p := by
    have hn := integralTraceGaussSum_ringHom_of_fixed_root
      (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one sO.toRingHom hsOz
    change sO (integralTraceGaussSum _ hz.pow_eq_one) = _ at hn
    rw [← hsO, hγ, map_pow, hn, hχs, hχτ, ← pow_mul]
    rfl
  have hq0 : q ≠ ⊥ := by
    intro hq
    have hmemb := natCast_mem_of_liesOver ell K q
    rw [hq, Ideal.mem_bot] at hmemb
    exact (Fact.out : ell.Prime).ne_zero (by exact_mod_cast hmemb)
  have hP0 : P ≠ ⊥ := by
    intro hP
    have hmemb := natCast_mem_of_liesOver ell L P
    rw [hP, Ideal.mem_bot] at hmemb
    exact (Fact.out : ell.Prime).ne_zero (by exact_mod_cast hmemb)
  have hdm : m / p * p = ell ^ f - 1 := (Nat.div_mul_cancel hpm).trans hm
  have hdpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hmpos hpm)
    (Fact.out : p.Prime).pos
  have hb : (b : ZMod p).val < p := ZMod.val_lt _
  have hindex : m / p * (b : ZMod p).val < ell ^ f - 1 := by
    rw [← hdm]
    exact Nat.mul_lt_mul_of_pos_left hb hdpos
  have hspan : (Ideal.span {e γ} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hγ0 (e.injective (h.trans (map_zero e).symm))
  have hup : emultiplicity P
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (Ideal.span {e γ})) =
      ((p * (ell.digits (m / p * (b : ZMod p).val)).sum : ℕ) : ℕ∞) := by
    rw [Ideal.map_span, Set.image_singleton, hγimage, ← Ideal.span_singleton_pow,
      emultiplicity_pow (Ideal.prime_of_isPrime hP0 inferInstance), hval _ hindex,
      Nat.cast_mul]
  have hdown := emultiplicity_eq_orbit_sum q P (Ideal.map_ne_bot_of_ne_bot hq0)
    ell p f (m / p) (b : ZMod p).val (by omega) (Fact.out : p.Prime).one_lt hf
    hdm hb (ramificationIdx_tower_eq ell p f m N K L q P hell hne hf hm hN)
    (e γ) hspan hup
  have hinv : (Catalan.integerAut K (Catalan.σ p K b)⁻¹) (e γ) = γ := by
    apply RingOfIntegers.ext
    exact (Catalan.σ p K b).symm_apply_apply (γ : K)
  have htransport := emultiplicity_ideal_map_span
    (Catalan.integerAut K (Catalan.σ p K b)⁻¹) q (e γ)
  rw [hinv] at htransport
  exact htransport.trans hdown

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.IntegralQuotient. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem exists_integralGaussSum_quotient_power
    (p ell m N : ℕ) [Fact p.Prime] [Fact ell.Prime] [NeZero m]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (hN : N = ell * m) (hcop : ell.Coprime m) (hpm : p ∣ m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 K)) (hχp : χ ^ p = 1)
    {z : 𝓞 L} (hz : IsPrimitiveRoot z ell)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ =
      (integralTraceGaussSum (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one) ^ p)
    (a : (ZMod p)ˣ) :
    ∃ δ : Kˣ, (δ : K) ^ p = (γ : K) ^ (a : ZMod p).val / Catalan.σ p K a (γ : K)
 := by
  have hell : ringChar F = ell := ringChar.eq F ell
  subst ell
  have instLocal1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have instLocal2 : NeZero (ringChar F) := ⟨(Fact.out : (ringChar F).Prime).ne_zero⟩
  let χK : MulChar F K := χ.ringHomComp (algebraMap (𝓞 K) K)
  have hχK : χK ^ p = 1 := by
    simp only [χK, MulChar.ringHomComp_pow, hχp, MulChar.ringHomComp_one]
  have hzL : IsPrimitiveRoot (z : L) (ringChar F) :=
    hz.map_of_injective RingOfIntegers.coe_injective
  obtain ⟨s, hsz, hslift⟩ := Catalan.exists_cyclotomic_tower_lift
    p (ringChar F) m N K L hN hcop hpm hzL a
  have hsum : Catalan.traceGaussSum χK hzL.pow_eq_one =
      ((integralTraceGaussSum
        (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one : 𝓞 L) : L) := by
    simp [Catalan.traceGaussSum, integralTraceGaussSum, gaussSum,
      Catalan.traceAddChar, χK, AddChar.zmodChar_apply, ← IsScalarTower.algebraMap_apply]
  have hγL : Catalan.traceGaussSum χK hzL.pow_eq_one ^ p =
      algebraMap K L (γ : K) := by
    rw [hsum]
    have h := congrArg (algebraMap (𝓞 L) L) hγ
    simpa only [map_pow, ← IsScalarTower.algebraMap_apply] using h.symm
  obtain ⟨δ, _, hδ⟩ := Catalan.exists_traceGaussSum_quotient_power χK hχK
    (Catalan.ζ_spec p K) hzL (Catalan.σ p K a).toRingEquiv s
    (a : ZMod p).val (Catalan.σ_apply_ζ p K a) hsz hslift (γ : K) hγL
  exact ⟨δ, hδ⟩

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.Stickelberger.PrimeGauss. -/

section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

/-- Adjoining roots of an order divisible by the base conductor gives that conductor over Q. -/
lemma isCyclotomicExtension_base_tower_of_dvd
    (p N : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N K) := by
  let L := CyclotomicField N K
  have h := IsCyclotomicExtension.trans {p} {N} ℚ K L (algebraMap K L).injective
  have hu : IsCyclotomicExtension (({N} : Set ℕ) ∪ {p}) ℚ L := by
    rwa [Set.union_comm]
  exact (IsCyclotomicExtension.iff_union_of_dvd (S := ({N} : Set ℕ)) (n := p) ℚ L ⟨N, rfl, hN, hdvd⟩).mpr hu

lemma exists_prime_gauss_witnesses (p ell : ℕ) [hp : Fact p.Prime] [hl : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (hell : 2 < ell) (hne : ell ≠ p) (hq0 : q ≠ ⊥) :
    ∃ Γ : Kˣ, ipow p K (idealUnit K q hq0) (pθ p K) = principalIdeal K Γ ∧
      ∀ a : (ZMod p)ˣ, ∃ δ : Kˣ,
        δ ^ p = Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ := by
  classical
  have instLocal1 : NeZero p := ⟨hp.out.ne_zero⟩
  have instLocal2 : NeZero ell := ⟨hl.out.ne_zero⟩
  have hcop : ell.Coprime p := (Nat.coprime_primes hl.out hp.out).mpr hne
  let f := orderOf (ell : ZMod p)
  have hf : 0 < f := by
    have hu : orderOf (ZMod.unitOfCoprime ell hcop) = f := by
      rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    rw [← hu]
    exact orderOf_pos _
  let m := ell ^ f - 1
  let N := ell * m
  have hm0 : m ≠ 0 := by
    have := Nat.one_lt_pow hf.ne' (by omega : 1 < ell)
    dsimp [m]; omega
  have instLocal3 : NeZero m := ⟨hm0⟩
  have hpm : p ∣ m := by
    have he : (ell : ZMod p) ^ f = 1 := pow_orderOf_eq_one _
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at he
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hl.out.pos)).mp he.symm
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hl.out.ne_zero hm0
  let L := CyclotomicField N K
  have instLocal4 : IsCyclotomicExtension {N} ℚ L :=
    isCyclotomicExtension_base_tower_of_dvd p N hN0 (dvd_mul_of_dvd_right hpm ell) K
  have instLocal5 : IsGalois K L := IsCyclotomicExtension.isGalois {N} K L
  obtain ⟨P, hPmax, hPq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
  have instLocal6 : P.IsMaximal := hPmax
  have instLocal7 : P.LiesOver q := hPq
  have instLocal8 : P.LiesOver (Ideal.span {(ell : ℤ)}) := Ideal.LiesOver.trans P q _
  have hmem := natCast_mem_of_liesOver ell L P
  let F := 𝓞 L ⧸ P
  let instLocal9 : Field F := Ideal.Quotient.field P
  let instLocal10 : Fintype F := Fintype.ofFinite F
  have instLocal11 : CharP F ell := charP_quotient_of_mem P ell hl.out (Ideal.IsMaximal.ne_top hPmax) hmem
  let instLocal12 : Algebra (ZMod ell) F := ZMod.algebra _ _
  have hcard : Fintype.card F = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]
    exact card_residue_of_cyclotomic ell f m N L P hell hf rfl rfl
  obtain ⟨z, hz, τ, hred, hval⟩ :=
    exists_cyclotomic_gaussFamily_emultiplicity_eq_digitSum ell f m N L P hell hf rfl rfl
  have hdiv : p ∣ Fintype.card F - 1 := by rw [hcard]; exact hpm
  have hμ : IsPrimitiveRoot
      (Ideal.Quotient.mk P (algebraMap (𝓞 K) (𝓞 L) (Catalan.ζ_spec p K).toInteger)) p := by
    apply isPrimitiveRoot_quotient_of_not_dvd P p ell hl.out hmem
    · exact (Nat.Prime.coprime_iff_not_dvd hl.out).mp hcop
    · exact (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot.map_of_injective
        (RingOfIntegers.algebraMap.injective K L)
  obtain ⟨χ, hχord, hχτ⟩ := exists_baseChar_eq_invTeichmuller_pow p K L
    (Ideal.Quotient.mk P) hdiv hμ τ hred
  have hχp : χ ^ p = 1 := hχord ▸ pow_orderOf_eq_one χ
  let χL := χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))
  have hχLp : ∀ x : F, x ≠ 0 → (χL x) ^ p = 1 := by
    intro x hx
    have hu := DFunLike.congr_fun hχp x
    rw [χ.pow_apply' hp.out.ne_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at hu
    change (algebraMap (𝓞 K) (𝓞 L) (χ x)) ^ p = 1
    rw [← map_pow, hu, map_one]
  obtain ⟨γ, hγ⟩ := exists_ringOfIntegers_gaussSum_pow p ell K L χL hz hl.out.one_lt hχLp
    (fun x => ⟨χ x, rfl⟩)
  have hχLne : χL ≠ 1 := by
    intro he
    have hc : χ = 1 := MulChar.injective_ringHomComp
      (RingOfIntegers.algebraMap.injective K L) (by simpa [χL] using he)
    rw [hc, orderOf_one] at hχord
    exact hp.out.ne_one hχord.symm
  obtain ⟨γ', hprod⟩ := exists_descended_gaussSum_mul_eq p ell f K L
    (Catalan.ζ_spec p K) χL hχLne hz hcard hχLp γ hγ
  have hγ0 : γ ≠ 0 := by
    intro h
    have he := hprod
    rw [h, zero_mul] at he
    exact pow_ne_zero (f * p) (Nat.cast_ne_zero.mpr hl.out.ne_zero) he.symm
  have hχτ' : χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ (m / p) := by
    have hc : Fintype.card (𝓞 L ⧸ P) = ell ^ f := hcard
    simpa only [hc] using hχτ
  have hat (b : (ZMod p)ˣ) :
      emultiplicity (conjIdeal p K q b) (Ideal.span {γ}) =
        ((∑ i ∈ Finset.range f, ((b : ZMod p).val * ell ^ i) % p : ℕ) : ℕ∞) :=
    emultiplicity_conjIdeal_eq_orbit_sum_of_gaussFamily p ell f m N K L q P
      hell hne hf rfl rfl hpm χ hχp τ hχτ' hz hval γ hγ0 hγ b
  have instLocal13 : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hall : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      emultiplicity Q (Ideal.span {γ}) =
        ∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K q a = Q),
          (((a : ZMod p).val : ℕ) : ℕ∞) := by
    intro Q hQ hQ0
    have : Q.IsMaximal := hQ.isMaximal hQ0
    by_cases hc : ∃ b : (ZMod p)ˣ, conjIdeal p K q b = Q
    · obtain ⟨b, rfl⟩ := hc
      rw [hat b, ← Nat.cast_sum]
      exact congrArg (fun n : ℕ => (n : ℕ∞))
        (conjIdeal_fiber_sum_eq_orbit_sum p ell K q hcop b).symm
    · have hneconj : ∀ t : K ≃ₐ[ℚ] K, Ideal.map (integerAut K t).toRingHom q ≠ Q := by
        intro t ht
        obtain ⟨a, ha⟩ := (σ_bijective p K).surjective t⁻¹
        apply hc
        refine ⟨a, ?_⟩
        simp only [conjIdeal, ha, inv_inv]
        exact ht
      have hzQ := emultiplicity_eq_zero_of_not_conj K ell (f * p) hl.out q
        (natCast_mem_of_liesOver ell K q) (u := 1) isUnit_one
        (by simpa only [one_mul] using hprod) Q hneconj
      rw [hzQ]
      have hempty : Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K q a = Q) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro a _ ha
        exact hc ⟨a, ha⟩
      rw [hempty, Finset.sum_empty]
  let Γ : Kˣ := Units.mk0 (γ : K) (by exact_mod_cast hγ0)
  refine ⟨Γ, ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber p K q hq0 γ hγ0 Γ rfl hall, ?_⟩
  intro a
  have hcopm : ell.Coprime m := (Nat.Prime.coprime_iff_not_dvd hl.out).mpr
    (not_dvd_of_eq_pow_sub_one hell hf rfl)
  obtain ⟨δ, hδ⟩ := exists_integralGaussSum_quotient_power p ell m N K L
    rfl hcopm hpm χ hχp hz γ hγ a
  refine ⟨δ, ?_⟩
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  change (δ : K) ^ p = (γ : K) ^ (a : ZMod p).val / σ p K a (γ : K)
  exact hδ

end Catalan.Stickelberger
end
end

/- Adapted from Catalan.IdealHelpers. -/

section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

section
variable (K : Type*) [Field K] [NumberField K]

lemma fractionalIdeal_prime_induction
    (P : FracIdealUnit K → Prop)
    (h_one : P 1)
    (h_mul : ∀ I J, P I → P J → P (I * J))
    (h_inv : ∀ I, P I → P I⁻¹)
    (h_prime : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      P (idealUnit K I hI0)) :
    ∀ J : FracIdealUnit K, P J := by
  have h_integral : ∀ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥), P (idealUnit K I hI) := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact (h rfl).elim
    | h₂ I hI =>
      intro hI0
      have hI1 : I = 1 := isUnit_iff_eq_one.mp hI
      subst I
      convert h_one using 1
      apply Units.ext
      simp [coe_idealUnit]
    | h₃ I Q hI hQ ih =>
      intro hIQ
      have hQ0 : Q ≠ ⊥ := hQ.ne_zero
      have hI0 : I ≠ ⊥ := hI
      have heq : idealUnit K (Q * I) hIQ = idealUnit K Q hQ0 * idealUnit K I hI0 := by
        apply Units.ext
        exact map_mul (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) Q I
      rw [heq]
      exact h_mul _ _ (h_prime Q (Ideal.isPrime_of_prime hQ) hQ0) (ih hI0)
  intro J
  obtain ⟨a, B, ha, hB⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (J : FracIdeal K)
  have hB0 : B ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero (Units.ne_zero J) hB
  have ha0 : Ideal.span {a} ≠ (⊥ : Ideal (𝓞 K)) := by
    exact Ideal.span_singleton_eq_bot.not.mpr ha
  have hJa : J = (idealUnit K (Ideal.span {a}) ha0)⁻¹ * idealUnit K B hB0 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_idealUnit, coe_idealUnit,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
    exact hB
  rw [hJa]
  exact h_mul _ _ (h_inv _ (h_integral _ ha0)) (h_integral B hB0)

end

section
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

include hp hcycl in
lemma prime_over_p_principal (I : Ideal (𝓞 K))
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hpI : (p : 𝓞 K) ∈ I) :
    ∃ γ : Kˣ, idealUnit K I hI0 = principalIdeal K γ := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : I.IsPrime := hI
  let : I.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    apply Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
      Ideal.IsPrime.ne_top'
    simpa only [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq,
      map_natCast] using hpI
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have heq : I = Ideal.span {hζ.toInteger - 1} :=
    IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K hζ I
  have hgen : ((hζ.toInteger - 1 : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast hζ.zeta_sub_one_prime'.ne_zero
  refine ⟨Units.mk0 ((hζ.toInteger - 1 : 𝓞 K) : K) hgen, ?_⟩
  apply Units.ext
  rw [coe_idealUnit, heq, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

end
end Catalan
end
end

/- Adapted from Catalan.Stickelberger.ClassReduction. -/

section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

/-- Construction by adjoining one generator modulo the excluded ideal.
The proof follows the standard Dedekind argument also used in
xroblot/SKW, SKW/Prereqs/ClassGroupCoprime.lean, revision
4db8676808a63d892a8f36ead11308ca8dd58520. No SKW dependency is imported. -/
lemma exists_coprime_integralRepresentative
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (C : ClassGroup R) (B : Ideal R) (hB : B ≠ ⊥) :
    ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = C ∧ IsCoprime (I : Ideal R) B := by
  by_cases htop : B = ⊤
  · obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C
    exact ⟨I, hI, by simp [Ideal.isCoprime_iff_sup_eq, htop]⟩
  obtain ⟨A, hA⟩ := ClassGroup.mk0_surjective C⁻¹
  have hA0 : (A : Ideal R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp A.property
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le_left : (A : Ideal R) * B ≤ A) (mul_ne_zero hA0 hB)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr
    (show Ideal.span {a} ≤ (A : Ideal R) from ha ▸ le_sup_right)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero, sup_bot_eq] at ha
    apply htop
    exact mul_left_cancel₀ hA0 (ha.trans (Ideal.mul_top _).symm)
  have hI0 : I ≠ 0 := by
    intro h
    rw [h, mul_zero] at hI
    exact ha0 (Ideal.span_singleton_eq_bot.mp hI)
  let U : (Ideal R)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  let V : (Ideal R)⁰ := ⟨Ideal.span {a},
    mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr ha0)⟩
  have hprod : A * U = V := Subtype.ext hI.symm
  have hclass : ClassGroup.mk0 V = 1 :=
    (ClassGroup.mk0_eq_one_iff V.property).mpr ⟨⟨a, rfl⟩⟩
  refine ⟨U, ?_, ?_⟩
  · have h := congrArg ClassGroup.mk0 hprod
    rw [map_mul, hA, hclass] at h
    exact (inv_mul_eq_one.mp h).symm
  · rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    apply mul_left_cancel₀ hA0
    change (A : Ideal R) * (B ⊔ I) = (A : Ideal R) * ⊤
    rw [Ideal.mul_sup, Ideal.mul_top, ← hI, ha]

lemma principalIdeal_of_class_eq_one
    (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (h : ClassGroup.mk K J = 1) :
    ∃ γ : Kˣ, J = principalIdeal K γ := by
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff (J : FracIdeal K)).mp
    (ClassGroup.mk_eq_one_iff.mp h)
  have hx0 : x ≠ 0 := by
    intro hzero
    apply Units.ne_zero J
    exact hx.trans (by simp [hzero])
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  simpa only [coe_toPrincipalIdeal, Units.val_mk0] using hx

lemma ipow_principal_of_class_eq
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (I J : FracIdealUnit K)
    (hclass : ClassGroup.mk K I = ClassGroup.mk K J)
    (hI : ∃ γ : Kˣ, ipow p K I Θ = principalIdeal K γ) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  have hquot : ClassGroup.mk K (J / I) = 1 := by
    rw [map_div, ← hclass, div_self']
  obtain ⟨δ, hδ⟩ := principalIdeal_of_class_eq_one K (J / I) hquot
  have hJ : J = principalIdeal K δ * I := (div_eq_iff_eq_mul).mp hδ
  obtain ⟨γ, hγ⟩ := hI
  refine ⟨Θ.coeff.prod (fun τ m => (elementAct K τ δ) ^ m) * γ, ?_⟩
  rw [hJ, ipow_mul, ipow_principalIdeal, hγ, map_mul]

lemma fractional_generator_of_coprime_integral
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (B : Ideal (𝓞 K)) (hB : B ≠ ⊥)
    (hgen : ∀ (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥), IsCoprime I B →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  obtain ⟨I, hI, hcop⟩ := exists_coprime_integralRepresentative (ClassGroup.mk K J) B hB
  have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  apply ipow_principal_of_class_eq p K Θ (idealUnit K I hI0) J
  · change ClassGroup.mk K (FractionalIdeal.mk0 K I) = _
    rwa [ClassGroup.mk_mk0]
  · exact hgen I hI0 hcop

lemma fractional_generator_of_coprime_primes
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K) (B : Ideal (𝓞 K)) (hB : B ≠ ⊥)
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      IsCoprime I B →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply fractional_generator_of_coprime_integral p K Θ B hB _ J
  intro I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro hI; exact (hI rfl).elim
  | h₂ I hI =>
    intro hI0 _
    have hI1 : I = 1 := isUnit_iff_eq_one.mp hI
    subst I
    have heq : idealUnit K 1 hI0 = 1 := by
      apply Units.ext
      simp [coe_idealUnit]
    exact ⟨1, by rw [heq, ipow_one, map_one]⟩
  | h₃ I Q hI hQ ih =>
    intro hQI hcop
    have hQ0 : Q ≠ ⊥ := hQ.ne_zero
    have hI0 : I ≠ ⊥ := hI
    have heq : idealUnit K (Q * I) hQI = idealUnit K Q hQ0 * idealUnit K I hI0 := by
      apply Units.ext
      exact map_mul (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) Q I
    obtain ⟨α, hα⟩ := hgen Q (Ideal.isPrime_of_prime hQ) hQ0 hcop.of_mul_left_left
    obtain ⟨β, hβ⟩ := ih hI0 hcop.of_mul_left_right
    exact ⟨α * β, by rw [heq, ipow_mul, hα, hβ, map_mul]⟩

/-- Prime witnesses outside 2p suffice for every fractional ideal, including
    prime ideals above 2 and p. The witnesses are an explicit premise. -/
lemma fractional_generator_of_primes_away_two_mul
    (p : ℕ) (hp : p ≠ 0) (K : Type*) [Field K] [NumberField K]
    (Θ : R p K)
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (2 * p : 𝓞 K) ∉ I →
      ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) Θ = principalIdeal K γ)
    (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  have hB : Ideal.span {(2 * p : 𝓞 K)} ≠ ⊥ := by
    apply Ideal.span_singleton_eq_bot.not.mpr
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp)
  apply fractional_generator_of_coprime_primes p K Θ _ hB _ J
  intro I hI hI0 hcop
  apply hgen I hI hI0
  intro hmem
  have hle : Ideal.span {(2 * p : 𝓞 K)} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  apply hI.ne_top
  calc
    I = I ⊔ Ideal.span {(2 * p : 𝓞 K)} := (sup_eq_left.mpr hle).symm
    _ = ⊤ := hcop.sup_eq

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.Reduction. -/

section
/-! Algebraic reduction of Stickelberger annihilation to generator witnesses.
The required witnesses remain explicit premises; this is not the final theorem. -/
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma ΘS_zero : ΘS p K 0 = 0 := by
  simp only [ΘS, Nat.mul_zero, Nat.zero_div, Nat.cast_zero,
    MonoidAlgebra.single_zero, Finset.sum_const_zero]

lemma ΘS_p : ΘS p K p = pθ p K := by
  simp only [ΘS, pθ, Nat.mul_div_cancel _ hp.out.pos]

lemma ΘS_mod_decomposition (k : ℕ) :
    ΘS p K k = ((k / p : ℕ) : ℤ) • pθ p K + ΘS p K (k % p) := by
  classical
  have hdiv (a : ℕ) : a * k / p = (k / p) * a + a * (k % p) / p := by
    calc
      a * k / p = (a * (k % p) + p * (a * (k / p))) / p := by
        congr 1
        calc
          a * k = a * (k % p + p * (k / p)) :=
            congrArg (fun t : ℕ => a * t) (Nat.mod_add_div k p).symm
          _ = a * (k % p) + p * (a * (k / p)) := by ring
      _ = a * (k % p) / p + a * (k / p) :=
        Nat.add_mul_div_left _ _ hp.out.pos
      _ = (k / p) * a + a * (k % p) / p := by ac_rfl
  unfold ΘS pθ
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MonoidAlgebra.smul_single, ← MonoidAlgebra.single_add]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_mul, smul_eq_mul] using
    congrArg (fun n : ℕ => (n : ℤ)) (hdiv (a : ZMod p).val)

lemma stickelberger_from_generators
    (hgen : ∀ (k : ℕ), 0 < k → k ≤ p → ∀ J : FracIdealUnit K,
      ∃ γ : Kˣ, ipow p K J (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  let S : Submodule ℤ (R p K) := principalExponentSubmodule p K J
  have hpθ : pθ p K ∈ S := by
    rw [← ΘS_p p K]
    exact hgen p hp.out.pos le_rfl J
  have hsmall (r : ℕ) (hr : r < p) : ΘS p K r ∈ S := by
    by_cases hr0 : r = 0
    · rw [hr0, ΘS_zero]
      exact S.zero_mem
    · exact hgen r (Nat.pos_of_ne_zero hr0) hr.le J
  have hall (k : ℕ) : ΘS p K k ∈ S := by
    rw [ΘS_mod_decomposition]
    exact S.add_mem (S.smul_mem ((k / p : ℕ) : ℤ) hpθ)
      (hsmall (k % p) (Nat.mod_lt k hp.out.pos))
  have hle : stickSpan p K ≤ S := by
    apply Submodule.span_le.mpr
    intro A hA
    rcases hA with hA | hA
    · obtain ⟨k, rfl⟩ := hA
      exact hall k
    · have hA' : A = pθ p K := Set.mem_singleton_iff.mp hA
      rw [hA']
      exact hpθ
  exact hle hΘ


/-- The remaining away-prime witnesses suffice for every exponent in the span. -/
lemma stickelberger_from_away_generators
    (haway : ∀ (I : Ideal (𝓞 K)) (hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (p : 𝓞 K) ∉ I → ∀ (k : ℕ), 0 < k → k ≤ p →
        ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply stickelberger_from_generators p K ?_ Θ hΘ J
  intro k hk0 hkp J
  refine fractionalIdeal_prime_induction K
    (fun J => ∃ γ : Kˣ, ipow p K J (ΘS p K k) = principalIdeal K γ)
    ?_ ?_ ?_ ?_ J
  · exact ⟨1, by rw [ipow_one, map_one]⟩
  · rintro I J ⟨α, hα⟩ ⟨β, hβ⟩
    exact ⟨α * β, by rw [ipow_mul, hα, hβ, map_mul]⟩
  · rintro I ⟨α, hα⟩
    exact ⟨α⁻¹, by rw [ipow_inv, hα, map_inv]⟩
  · intro I hI hI0
    by_cases hpI : (p : 𝓞 K) ∈ I
    · obtain ⟨δ, hδ⟩ := prime_over_p_principal p K I hI hI0 hpI
      refine ⟨(ΘS p K k).coeff.prod (fun τ n => (elementAct K τ δ) ^ n), ?_⟩
      rw [hδ, ipow_principalIdeal]
    · exact haway I hI hI0 hpI k hk0 hkp

/-- It suffices to construct generator witnesses for primes outside 2p.
The class-representative reduction handles primes above 2 and p. -/
lemma stickelberger_from_primes_away_two_mul
    (hgen : ∀ (I : Ideal (𝓞 K)) (_hI : I.IsPrime) (hI0 : I ≠ ⊥),
      (2 * p : 𝓞 K) ∉ I → ∀ (k : ℕ), 0 < k → k ≤ p →
        ∃ γ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K γ)
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : FracIdealUnit K) :
    ∃ γ : Kˣ, ipow p K J Θ = principalIdeal K γ := by
  apply stickelberger_from_generators p K ?_ Θ hΘ J
  intro k hk0 hkp J
  exact fractional_generator_of_primes_away_two_mul p hp.out.ne_zero K (ΘS p K k)
    (fun I hI hI0 hIaway => hgen I hI hI0 hIaway k hk0 hkp) J

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.ThetaIdentity. -/

section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

local instance instThetaIdentityFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma theta_identity (a : (ZMod p)ˣ) :
    ((a : ZMod p).val : ℤ) • pθ p K -
      MonoidAlgebra.single (σ p K a) 1 * pθ p K =
        (p : ℤ) • ΘS p K ((a : ZMod p).val) := by
  have hmul (b : (ZMod p)ˣ) :
      σ p K a * (σ p K (b * a))⁻¹ = (σ p K b)⁻¹ := by
    rw [σ_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hsum :
      MonoidAlgebra.single (σ p K a) 1 * pθ p K =
        ∑ b : (ZMod p)ˣ,
          MonoidAlgebra.single (σ p K b)⁻¹
            ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) := by
    unfold pθ
    rw [Finset.mul_sum]
    calc
      (∑ b : (ZMod p)ˣ,
          MonoidAlgebra.single (σ p K a) 1 *
            MonoidAlgebra.single (σ p K b)⁻¹
              ((((b : ZMod p).val : ℕ) : ℤ))) =
          ∑ b : (ZMod p)ˣ,
            MonoidAlgebra.single (σ p K a * (σ p K b)⁻¹)
              ((((b : ZMod p).val : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [MonoidAlgebra.single_mul_single]
        simp
      _ = ∑ b : (ZMod p)ˣ,
            MonoidAlgebra.single (σ p K b)⁻¹
              ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) := by
        rw [← Equiv.sum_comp (Equiv.mulRight a)]
        apply Finset.sum_congr rfl
        intro b hb
        change MonoidAlgebra.single (σ p K a * (σ p K (b * a))⁻¹)
            ((((b * a : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) = _
        rw [hmul]
  have hval (b : (ZMod p)ˣ) :
      (((b * a : (ZMod p)ˣ) : ZMod p).val) =
        ((b : ZMod p).val * (a : ZMod p).val) % p := by
    rw [Units.val_mul, ZMod.val_mul]
  have hdiv (b : (ZMod p)ˣ) :
      p * (((b : ZMod p).val * (a : ZMod p).val) / p) +
          (((b * a : (ZMod p)ˣ) : ZMod p).val) =
        (b : ZMod p).val * (a : ZMod p).val := by
    rw [hval]
    exact Nat.div_add_mod _ _
  rw [hsum]
  unfold pθ ΘS
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [MonoidAlgebra.smul_single]
  rw [← MonoidAlgebra.single_sub]
  congr 1
  change (a : ZMod p).val * (b : ZMod p).val -
      (((b * a : (ZMod p)ˣ) : ZMod p).val : ℤ) =
    (p : ℤ) * ((((b : ZMod p).val * (a : ZMod p).val) / p : ℕ) : ℤ)
  have hdivZ :
      (p : ℤ) * ((((b : ZMod p).val * (a : ZMod p).val) / p : ℕ) : ℤ) +
          (((b * a : (ZMod p)ˣ) : ZMod p).val : ℤ) =
        (((b : ZMod p).val * (a : ZMod p).val : ℕ) : ℤ) := by
    exact_mod_cast hdiv b
  norm_num only [Nat.cast_mul] at hdivZ
  nlinarith [hdivZ]


end Catalan
end
end

/- Adapted from Catalan.Stickelberger.Away. -/

section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField
noncomputable section
namespace Catalan

lemma fractionalIdealUnit_pow_injective (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun J : FracIdealUnit K => J ^ n) := by
  intro I J h
  apply Units.ext
  have hc (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      FractionalIdeal.count K v (I : FracIdeal K) =
        FractionalIdeal.count K v (J : FracIdeal K) := by
    have hh := congrArg (fun U : FracIdealUnit K =>
      FractionalIdeal.count K v (U : FracIdeal K)) h
    simp only [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at hh
    exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) hh
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  simp_rw [hc]

lemma principalIdeal_of_pow_eq (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (γ : Kˣ) (n : ℕ) (hn : n ≠ 0)
    (h : J ^ n = principalIdeal K (γ ^ n)) :
    J = principalIdeal K γ := by
  apply fractionalIdealUnit_pow_injective K n hn
  simpa only [map_pow] using h

lemma idealUnit_principal_of_isPrincipalIdealRing (K : Type*) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ γ : Kˣ, idealUnit K I hI = principalIdeal K γ := by
  obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.principal (S := I))
  have hIa : I = Ideal.span {a} := ha
  have ha0 : (a : K) ≠ 0 := by
    have : a ≠ 0 := by
      intro h; apply hI; simp [hIa, h]
    exact_mod_cast this
  refine ⟨Units.mk0 (a : K) ha0, ?_⟩
  apply Units.ext
  rw [coe_idealUnit, hIa, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

lemma isPrincipalIdealRing_cyclotomic_two (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {2} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have hdim : Module.finrank ℚ K = 1 := by
    simpa using IsCyclotomicExtension.Rat.finrank 2 K
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hdim
  let eZ : ℤ ≃+* 𝓞 K := Rat.ringOfIntegersEquiv.symm.trans
    (NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv)
  exact IsPrincipalIdealRing.of_surjective eZ eZ.surjective

lemma prime_generator_away_two (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {2} ℚ K]
    (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥) (k : ℕ) :
    ∃ γ : Kˣ, ipow 2 K (idealUnit K I hI0) (ΘS 2 K k) =
      principalIdeal K γ := by
  let := isPrincipalIdealRing_cyclotomic_two K
  obtain ⟨δ, hδ⟩ := idealUnit_principal_of_isPrincipalIdealRing K I hI0
  refine ⟨(ΘS 2 K k).coeff.prod (fun τ m => (elementAct K τ δ) ^ m), ?_⟩
  rw [hδ, ipow_principalIdeal]

/-- A Gauss eigenvector with p-th-root eigenvalues has its p-th power in
    the base field. This is the fixed-field part of Gauss-power descent. -/
lemma exists_descended_gauss_power
    (K E : Type*) [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [FiniteDimensional K E]
    (g : E) (hg : g ≠ 0) (p : ℕ)
    (c : (E ≃ₐ[K] E) → E)
    (heigen : ∀ τ, τ g = c τ * g) (hc : ∀ τ, c τ ^ p = 1) :
    ∃ Γ : Kˣ, algebraMap K E (Γ : K) = g ^ p := by
  have hfixed (τ : E ≃ₐ[K] E) : τ (g ^ p) = g ^ p := by
    rw [map_pow, heigen τ, mul_pow, hc τ, one_mul]
  obtain ⟨Γ, hΓ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (g ^ p)).mpr hfixed
  have hΓ0 : Γ ≠ 0 := by
    intro h
    have : g ^ p = 0 := by rw [← hΓ, h, map_zero]
    exact (pow_ne_zero p hg) this
  exact ⟨Units.mk0 Γ hΓ0, hΓ⟩

/-- The quotient of two Gauss eigenvectors descends when the lifted cyclotomic
    automorphism raises each eigenvalue to the corresponding power. -/
lemma exists_descended_gauss_quotient
    (K E : Type*) [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [FiniteDimensional K E]
    (g : E) (hg : g ≠ 0) (s : E ≃+* E) (σ : K ≃+* K)
    (k p : ℕ) (Γ : K)
    (hlift : ∀ x : K, s (algebraMap K E x) = algebraMap K E (σ x))
    (hpower : g ^ p = algebraMap K E Γ)
    (c : (E ≃ₐ[K] E) → E)
    (heigen : ∀ τ, τ g = c τ * g)
    (hc : ∀ τ, s (c τ) = c τ ^ k)
    (hcomm : ∀ τ : E ≃ₐ[K] E, Function.Commute τ s) :
    ∃ δ : Kˣ, algebraMap K E (δ : K) = g ^ k / s g ∧
      (δ : K) ^ p = Γ ^ k / σ Γ := by
  have hfixed (τ : E ≃ₐ[K] E) : τ (g ^ k / s g) = g ^ k / s g := by
    have hc0 : c τ ≠ 0 := by
      intro h
      have hzero : τ g = 0 := by rw [heigen τ, h, zero_mul]
      exact hg (τ.injective (hzero.trans τ.map_zero.symm))
    rw [map_div₀, map_pow, hcomm τ g, heigen τ, map_mul, hc τ, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hc0)
  obtain ⟨δ, hδ⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := K) (E := E) (g ^ k / s g)).mpr hfixed
  have hδ0 : δ ≠ 0 := by
    intro h
    have : g ^ k / s g = 0 := by rw [← hδ, h, map_zero]
    exact (div_ne_zero (pow_ne_zero k hg) (by simpa using hg)) this
  refine ⟨Units.mk0 δ hδ0, hδ, ?_⟩
  apply (algebraMap K E).injective
  change algebraMap K E (δ ^ p) = _
  rw [map_pow, hδ, div_pow, ← map_pow, ← pow_mul, Nat.mul_comm k p,
    pow_mul, hpower, hlift, map_div₀, map_pow]

/-- Once a descended element supplies the power identity, cancellation takes
    place in fractional ideals. No torsion claim about ideal classes is needed. -/
lemma ipow_principal_of_descended_power
    (p : ℕ) (K : Type*) [Field K] [NumberField K]
    (J : FracIdealUnit K) (Θ : R p K) (δ : Kˣ) (hp : p ≠ 0)
    (h : ipow p K J ((p : ℤ) • Θ) = principalIdeal K (δ ^ p)) :
    ipow p K J Θ = principalIdeal K δ := by
  apply principalIdeal_of_pow_eq K _ δ p hp
  simpa only [ipow_zsmul, zpow_natCast] using h

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.GammaAssembly. -/

section
/-! From a Gauss-power ideal factorization and a descended quotient to Θ_k principality. -/
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma theta_principal_of_gauss_quotient
    (J : FracIdealUnit K) (a : (ZMod p)ˣ) (Γ δ : Kˣ)
    (hΓ : ipow p K J (pθ p K) = principalIdeal K Γ)
    (hδ : δ ^ p = Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ) :
    ipow p K J (ΘS p K (a : ZMod p).val) = principalIdeal K δ := by
  apply principalIdeal_of_pow_eq K _ δ p hp.out.ne_zero
  have hpower : (ipow p K J (ΘS p K (a : ZMod p).val)) ^ p =
      principalIdeal K (Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ) := by
    rw [← zpow_natCast, ← ipow_zsmul, ← theta_identity, ipow_sub,
      ipow_zsmul, ipow_mul_single, hΓ, idealAct_principalIdeal]
    simp only [zpow_natCast, map_div, map_pow]
  rw [hδ]
  exact hpower

end Catalan
end
end

/- Adapted from Catalan.Stickelberger.Annihilation. -/

section
noncomputable section
namespace Catalan
open NumberField
open scoped nonZeroDivisors

/-- Gauss witnesses make every small Stickelberger generator principal at primes outside 2p. -/
lemma prime_stickelberger_generator
    (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (𝓞 K)) (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (haway : (2 * p : 𝓞 K) ∉ I) (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    ∃ δ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K δ := by
  classical
  have hIprime : I.IsPrime := hI
  have hImax : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨ell, n, hn, hmem, hell, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hellPrime : Fact ell.Prime := ⟨hell⟩
  have hne2 : ell ≠ 2 := by
    intro h
    rw [h, Nat.cast_ofNat] at hmem
    exact haway (I.mul_mem_right (p : 𝓞 K) hmem)
  have hne : ell ≠ p := by
    intro h
    rw [h] at hmem
    exact haway (I.mul_mem_left 2 hmem)
  have hgt : 2 < ell := lt_of_le_of_ne hell.two_le (Ne.symm hne2)
  have hOver : I.LiesOver (Ideal.span {(ell : ℤ)}) := by
    apply (Ideal.liesOver_span_iff hI.ne_top (Nat.prime_iff_prime_int.mp hell)).mpr
    simpa only [map_natCast] using hmem
  obtain ⟨Γ, hΓ, hquot⟩ := Stickelberger.exists_prime_gauss_witnesses p ell K I hgt hne hI0
  by_cases hkeq : k = p
  · exact ⟨Γ, by simpa only [hkeq, ΘS_p] using hΓ⟩
  · have hklt : k < p := lt_of_le_of_ne hkp hkeq
    have hcop : k.Coprime p := (hp.out.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt hk hklt) |>.symm
    let a : (ZMod p)ˣ := ZMod.unitOfCoprime k hcop
    have ha : (a : ZMod p).val = k := by simp [a, ZMod.val_natCast_of_lt hklt]
    obtain ⟨δ, hδ⟩ := hquot a
    exact ⟨δ, by simpa only [ha] using
      theta_principal_of_gauss_quotient p K (idealUnit K I hI0) a Γ δ hΓ hδ⟩

/-- Every element of the integral Stickelberger span annihilates every fractional ideal class. -/
lemma stickelberger_annihilates
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ γ : Kˣ, ipow p K J Θ = toPrincipalIdeal (𝓞 K) K γ := by
  exact stickelberger_from_primes_away_two_mul p K
    (fun I hI hI0 haway k hk hkp => prime_stickelberger_generator p K I hI hI0 haway k hk hkp)
    Θ hΘ J

end Catalan
end
end

/- Adapted from Catalan.Wieferich.IdealGenerator. -/

section
noncomputable section
open NumberField
open scoped nonZeroDivisors
namespace Catalan.A1e

lemma exists_unit_mul_of_principalIdeal_eq
    (K : Type*) [Field K] [NumberField K] (x y : Kˣ)
    (h : principalIdeal K x = principalIdeal K y) :
    ∃ e : (𝓞 K)ˣ, x = Units.map (algebraMap (𝓞 K) K).toMonoidHom e * y := by
  have hf : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
    simpa only [principalIdeal, coe_toPrincipalIdeal] using
      congrArg (fun I : FracIdealUnit K => (I : FracIdeal K)) h.symm
  obtain ⟨e, he⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hf
  refine ⟨e, ?_⟩
  apply Units.ext
  change (x : K) = algebraMap (𝓞 K) K (e : 𝓞 K) * (y : K)
  change (e : 𝓞 K) • (y : K) = (x : K) at he
  rw [Algebra.smul_def] at he
  exact he.symm

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma lambda_stick_generator
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1)
    (T : R p K) (hT : T ∈ stickSpan p K) :
    ∃ (e : (𝓞 K)ˣ) (a : Kˣ),
      upow p K (lambdaUnit p K x hp2) T =
        Units.map (algebraMap (𝓞 K) K).toMonoidHom e * a ^ q := by
  obtain ⟨l, I, hl, hI⟩ := lambda_ideal_pow p q hp.out hq hp2 hq2 x y hx hy h K
  have hlunit : (lambdaUnit p K x hp2 : K) = (l : K) := by
    simpa only [lambdaUnit, Units.val_div_eq_div_val, xmζ, Units.val_mk0] using hl.symm
  have hl0 : l ≠ 0 := by
    intro hzero
    apply (lambdaUnit p K x hp2).ne_zero
    rw [hlunit, hzero]
    rfl
  have hspan0 : (Ideal.span {l} : Ideal (𝓞 K)) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by
    intro hzero
    apply hspan0
    rw [hI, hzero, ← Ideal.zero_eq_bot, zero_pow hq.ne_zero]
  let J := idealUnit K I hI0
  have hLambda : principalIdeal K (lambdaUnit p K x hp2) = J ^ q := by
    rw [← idealUnit_span_eq_principalIdeal l (lambdaUnit p K x hp2) hlunit hspan0]
    apply Units.ext
    simp only [coe_idealUnit, Units.val_pow_eq_pow_val, J]
    rw [hI]
    exact (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K).map_pow I q
  obtain ⟨a, ha⟩ := stickelberger_annihilates p K T hT J
  have heq : principalIdeal K (upow p K (lambdaUnit p K x hp2) T) =
      principalIdeal K (a ^ q) := by
    have hcompat : ipow p K (principalIdeal K (lambdaUnit p K x hp2)) T =
        principalIdeal K (upow p K (lambdaUnit p K x hp2) T) :=
      ipow_principalIdeal p K (lambdaUnit p K x hp2) T
    rw [← hcompat, hLambda, ← zpow_natCast J q, ipow_zpow, ha]
    simp only [zpow_natCast, map_pow]
  obtain ⟨e, he⟩ := exists_unit_mul_of_principalIdeal_eq K _ _ heq
  exact ⟨e, a, he⟩

end Catalan.A1e
end
end

/- Adapted from Catalan.Wieferich.Minus. -/

section
noncomputable section
open scoped ComplexConjugate
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

/-- The needed Kummer quotient assertion for the frozen conjugation. -/
lemma kummer_unit_quotient (hp2 : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ n : ℕ, 0 < n ∧
      ((u : K) / ι p K (u : K)) ^ n = 1 := by
  let f : (𝓞 K) →+* (𝓞 K) :=
    RingOfIntegers.mapRingHom (ι p K).toRingEquiv.toRingHom
  let v : (𝓞 K)ˣ := Units.map f.toMonoidHom u
  have hv : (v : K) = ι p K (u : K) := rfl
  have hc : ∀ φ : K →+* ℂ, φ (v : K) = conj (φ (u : K)) := by
    intro φ
    rw [hv]
    exact iota_on_embeddings p K hp2 φ (u : K)
  simpa only [hv] using kronecker_unit_pair u v hc


lemma minus_stick_qth
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1)
    (T : R p K) (hT : T ∈ stickSpan p K) :
    ∃ b : Kˣ, upow p K (xmζ p K x hp2) (minusPart p K T) = b ^ q := by
  obtain ⟨e, a, hgen⟩ := lambda_stick_generator p K q hq hp2 hq2 x y hx hy h T hT
  let d : Kˣ := Units.mk0 (1 - ζ p K)
    (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.out.one_lt).symm)
  let r₀ : Kˣ := d / actUnit p K (ι p K) d
  have hr₀ : r₀ ^ (2 * p) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    rw [minus_root_quotient p K d rfl]
    rw [(even_two_mul p).neg_pow, mul_comm 2 p, pow_mul, (ζ_spec p K).pow_eq_one, one_pow]
  let eK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom e
  let E : Kˣ := eK / actUnit p K (ι p K) eK
  have hEfin : ∃ n : ℕ, 0 < n ∧ E ^ n = 1 := by
    obtain ⟨n, hn, he⟩ := kummer_unit_quotient p K hp2 e
    refine ⟨n, hn, ?_⟩
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    dsimp only [E]
    rw [Units.val_div_eq_div_val]
    change ((e : K) / ι p K (e : K)) ^ n = 1
    exact he
  have hE : E ^ (2 * p) = 1 := torsion_order_bound p K hp2 E hEfin
  let r : Kˣ := upow p K r₀ T * E
  have hr : r ^ (2 * p) = 1 := by
    dsimp only [r]
    rw [mul_pow, upow_pow_eq_one p K r₀ T (2 * p) hr₀, hE, one_mul]
  have hcop : q.Coprime (2 * p) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      ((Nat.coprime_primes hq hp.out).mpr hpq.symm)
  obtain ⟨c, hc⟩ := qth_root_of_coprime r (2 * p) q hr hcop
  have hxunit : xmζ p K x hp2 = lambdaUnit p K x hp2 * d := by
    change xmζ p K x hp2 = (xmζ p K x hp2 / d) * d
    simp
  have hLambdaMinus : upow p K (lambdaUnit p K x hp2) (minusPart p K T) =
      E * (a / actUnit p K (ι p K) a) ^ q := by
    rw [upow_minusPart_eq, hgen, map_mul, map_pow]
    change (eK * a ^ q) / (actUnit p K (ι p K) eK * (actUnit p K (ι p K) a) ^ q) = _
    rw [mul_div_mul_comm, ← div_pow]
  refine ⟨c * (a / actUnit p K (ι p K) a), ?_⟩
  rw [hxunit, upow_base_mul, hLambdaMinus, upow_minusPart_base, mul_pow, hc]
  change E * (a / actUnit p K (ι p K) a) ^ q * upow p K r₀ T =
    (upow p K r₀ T * E) * (a / actUnit p K (ι p K) a) ^ q
  ac_rfl

end Catalan.A1e
end
end

/- Adapted from Catalan.Stickelberger.MinusMihailescu. -/

section
noncomputable section
open NumberField
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [hq : Fact q.Prime]

omit hq in
lemma q_smul_mem_mihIdeal (x : ℤ) (hp2 : p ≠ 2) (T : R p K) :
    (q : ℤ) • T ∈ mihIdeal p K q x hp2 := by
  refine ⟨upow p K (xmζ p K x hp2) T, ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  exact (upowAddHom p K (xmζ p K x hp2)).map_nsmul q T

lemma θminus_mem_mihIdeal
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (k : ℕ) :
    θminus p K k ∈ mihIdeal p K q x hp2 := by
  have hpq : p ≠ q := by
    intro he
    subst q
    exact cassels_equal_exponents_false p hp.out hp2 x y hx hy h
  have hgen (j : ℕ) : ΘS p K j ∈ stickSpan p K :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  change ∃ b : Kˣ, upow p K (xmζ p K x hp2) (θminus p K k) = b ^ q
  rw [θminus_eq_minusPart]
  exact A1e.minus_stick_qth p K q hq.out hp2 hq2 hpq x y hx hy h _
    ((stickSpan p K).sub_mem (hgen _) (hgen _))

lemma small_minus_mem_mihAug
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1 : R p K) ∈
      mihAug p K q x hp2 := by
  let e : R p K := MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1
  let I := mihIdeal p K q x hp2
  have hθ (k : ℕ) : θminus p K k ∈ I :=
    θminus_mem_mihIdeal p K q hp2 hq2 x y hx hy h k
  have hhalve (h2 : (2 : ℤ) • e ∈ I) : e ∈ I := by
    have hq' : (q : ℤ) • e ∈ I := q_smul_mem_mihIdeal p K q x hp2 e
    obtain ⟨t, ht⟩ := hq.out.odd_of_ne_two hq2
    have hcast : (q : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    have hcoef : ((t : ℤ) + 1) * 2 - (q : ℤ) = 1 := by omega
    have hm := I.sub_mem (I.toAddSubgroup.zsmul_mem h2 ((t : ℤ) + 1)) hq'
    rw [smul_smul, ← sub_smul, hcoef, one_smul] at hm
    exact hm
  have he : e ∈ I := by
    rcases hsmall with hp3 | hp5 | hp7
    · have hm := hθ 1
      rw [θminus_small_three p K hp3] at hm
      simpa only [neg_neg] using I.neg_mem hm
    · have hm := I.add_mem (hθ 1) (hθ 2)
      rw [θminus_small_five p K hp5] at hm
      apply hhalve
      simpa only [neg_smul, neg_neg] using I.neg_mem hm
    · have hm := I.add_mem (hθ 2) (hθ 3)
      rw [θminus_small_seven p K hp7] at hm
      apply hhalve
      simpa only [neg_smul, neg_neg] using I.neg_mem hm
  refine ⟨he, ?_⟩
  simp only [weight_sub, weight_single, sub_self]

lemma small_conductor_aug_witness
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    ∃ T : R p K, T ∈ mihAug p K q x hp2 ∧ T ≠ 0 ∧ size p K T = 2 := by
  exact ⟨_, small_minus_mem_mihAug p K q hp2 hq2 hsmall x y hx hy h,
    minus_element_ne_zero p K hp2, minus_element_size p K hp2⟩

end Catalan
end
end

/- Adapted from Catalan.Classical.SmallConductors. -/

section
noncomputable section
namespace Catalan

lemma small_odd_prime_no_solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p < q)
    (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ p ≠ y ^ q + 1 := by
  intro h
  have instPrimeP : Fact p.Prime := ⟨hp⟩
  have instPrimeQ : Fact q.Prime := ⟨hq⟩
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨T, hT, hTne, hTs⟩ :=
    small_conductor_aug_witness p (CyclotomicField p ℚ) q hp2 hq2 hsmall x y hx hy h
  have hx1 := cassels_x_mod_one p q hp hq hp2 hq2 x y hx hy h
  have hbound : (|x| : ℝ) ≥ 8 * (0.8 * (q : ℝ)) ^ q := by
    simpa only [show (4 / 5 : ℝ) = 0.8 by norm_num] using
      hyyro_implies_h9 p q hp hq hp2 hq2 hpq x y hx hy h
  exact hTne (aug_two_eq_zero p (CyclotomicField p ℚ) q x hp2 hpq hx1 hbound
    T hT.1 hT.2 hTs.le)

lemma nagell_p_three (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 3 ≠ y ^ q + 1 := by
  intro h
  by_cases hq3 : q = 3
  · subst q
    exact cassels_equal_exponents_false 3 Nat.prime_three (by decide) x y hx hy h
  · have h3q : 3 < q := by have := hq.two_le; omega
    exact small_odd_prime_no_solution 3 q Nat.prime_three hq (by decide) hq2 h3q
      (Or.inl rfl) x y hx hy h

end Catalan
end
end

end SmallConductorProof

/-- Every unit-input normalized signature whose smaller nonunit exponent is
3, 5, or 7 is eliminated by the small-conductor theorem. -/
theorem unit_small_odd_exponent {b c j r : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hj : j.Prime) (hr : r.Prime) (hj2 : j ≠ 2) (hr2 : r ≠ 2)
    (hs : min j r = 3 ∨ min j r = 5 ∨ min j r = 7) : 1 + b^j ≠ c^r := by
  intro he
  have hi : (c : ℤ)^r = (b : ℤ)^j + 1 := by exact_mod_cast (by omega : c^r = b^j + 1)
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  rcases lt_trichotomy r j with h | h | h
  · rw [min_eq_right h.le] at hs
    exact SmallConductorProof.Catalan.small_odd_prime_no_solution r j hr hj hr2 hj2 h hs c b hc0 hb0 hi
  · subst r
    exact SmallConductorProof.Catalan.cassels_equal_exponents_false j hj hj2 c b hc0 hb0 hi
  · rw [min_eq_left h.le] at hs
    apply SmallConductorProof.Catalan.small_odd_prime_no_solution j r hj hr hj2 hr2 h hs
      (-(b:ℤ)) (-(c:ℤ)) (neg_ne_zero.mpr hb0) (neg_ne_zero.mpr hc0)
    rw [(hj.odd_of_ne_two hj2).neg_pow, (hr.odd_of_ne_two hr2).neg_pow]
    omega


end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro b c j r hb hc hj hr hj2 hr2 hs
  exact BealLayers.unit_small_odd_exponent hb hc hj hr hj2 hr2 hs
