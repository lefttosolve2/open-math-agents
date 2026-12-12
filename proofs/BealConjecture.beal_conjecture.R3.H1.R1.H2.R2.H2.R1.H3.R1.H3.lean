import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

namespace BealLayers

private theorem odd_chord_growth {x z n : ℕ} (hx : 0 < x) (hz : x < z) (hn : 1 < n) :
    n < ∑ i ∈ Finset.range n, z^i * x^(n-1-i) := by
  have hz0 : 0 < z := by omega
  have h := Finset.sum_lt_sum (s := Finset.range n) (f := fun _ => 1)
    (g := fun i => z^i * x^(n-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz0) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range n, 1 < z^i * x^(n-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hn, ?_⟩
      have hp : 0 < x^(n-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  simpa using h

/-- An odd-power chord of prime-power length has consecutive primitive endpoints. -/
theorem odd_prime_power_chord_consecutive {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : z = x + 1 := by
  let S := ∑ i ∈ Finset.range n, z^i * x^(n-1-i)
  have hS : n < S := odd_chord_growth hx hz hn
  have fac : S * (z-x) = q^k := (geom_sum₂_mul_of_ge hz.le n).trans eqn
  by_contra hgap
  have hdgt : 1 < z-x := by omega
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp
    (show z-x ∣ q^k from fac ▸ dvd_mul_left _ _)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq).mp
    (show S ∣ q^k from fac ▸ dvd_mul_right _ _)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
  have hqd : q ∣ z-x := ha ▸ dvd_pow_self _ ha0
  have hqs : q ∣ S := hb ▸ dvd_pow_self _ hb0
  have hqz : ¬q ∣ z := by
    intro hd
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((Nat.dvd_sub_iff_right hz.le hd).mp hqd) hd) cop
  have hqx : ¬q ∣ x := by
    intro hd
    exact hqz ((Nat.dvd_sub_iff_left hz.le hd).mp hqd)
  have hzint : (q:ℤ) ∣ (z:ℤ) - x := by
    rw [← Int.natCast_sub hz.le]
    exact_mod_cast hqd
  have hsint : (q:ℤ) ∣ ∑ i ∈ Finset.range n, (z:ℤ)^i * (x:ℤ)^(n-1-i) := by
    dsimp [S] at hqs
    exact_mod_cast hqs
  have hdint := (dvd_geom_sum₂_iff_of_dvd_sub hzint).mp hsint
  have hqn : q ∣ n := by
    have hprod : q ∣ n * x^(n-1) := by exact_mod_cast hdint
    exact (hq.dvd_mul.mp hprod).resolve_right (fun h => hqx (hq.dvd_of_dvd_pow h))
  have hqo : Odd q := hq.odd_of_ne_two (by rintro rfl; exact ho.not_two_dvd_nat hqn)
  let : Fact q.Prime := ⟨hq⟩
  have val := padicValNat.pow_sub_pow hqo hz hqd hqz (by omega : n ≠ 0)
  rw [eqn, ha, padicValNat.prime_pow, padicValNat.prime_pow] at val
  have hbound : q^k ≤ (z-x)*n := by
    rw [val, pow_add, ← ha]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  rw [← fac, Nat.mul_comm (z-x), Nat.mul_le_mul_right_iff (by omega : 0 < z-x)] at hbound
  omega

private theorem wide_power_chord {x z n : ℕ} (hx : 0 < x) (hz : x < z) (hn : 1 < n) :
    1 < z^n - x^n := by
  have h := odd_chord_growth hx hz hn
  have hf := geom_sum₂_mul_of_ge hz.le n
  have hd : 0 < z - x := by omega
  nlinarith

/-- Composite odd exponents introduce an intermediate chord wider than one. -/
theorem prime_exponent_of_odd_prime_power_chord {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : n.Prime := by
  by_contra hnp
  obtain ⟨m, ⟨d, hd⟩, hm, hmn⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hnp
  have hd2 : 1 < d := by
    by_contra! he
    interval_cases d <;> simp_all
  have hmo : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact ho.not_two_dvd_nat ((even_iff_two_dvd.mp he).trans ⟨d, hd⟩)
  have he : (z^d)^m - (x^d)^m = q^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm d m, ← hd]
    exact eqn
  have hc := odd_prime_power_chord_consecutive (Nat.pow_pos hx)
    (Nat.pow_lt_pow_left hz (by omega : d ≠ 0)) ((cop.pow_left d).pow_right d) hm hmo hq he
  have hg := wide_power_chord hx hz hd2
  omega

/-- The endpoint quotient on a surviving odd chord has order exactly n modulo q. -/
theorem order_dvd_prime_power_chord {x z n q k : ℕ}
    (hx : 0 < x) (hz : x < z) (cop : x.Coprime z) (hn : 1 < n)
    (ho : Odd n) (hq : q.Prime) (eqn : z^n - x^n = q^k) : n ∣ q-1 := by
  have hp := prime_exponent_of_odd_prime_power_chord hx hz cop hn ho hq eqn
  have hc := odd_prime_power_chord_consecutive hx hz cop hn ho hq eqn
  have hk : k ≠ 0 := by
    rintro rfl
    have := wide_power_chord hx hz hn
    simp at eqn
    omega
  let : Fact n.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let u := (z : ZMod q) / x
  have he : x^n + q^k = z^n := by
    have hle := Nat.pow_le_pow_left hz.le n
    omega
  have he' := congrArg (fun t : ℕ => (t : ZMod q)) he
  push_cast at he'
  have same : (x : ZMod q)^n = (z : ZMod q)^n := by simpa [hk] using he'
  have hdiff : (z : ZMod q) = x + 1 := by rw [hc, Nat.cast_add, Nat.cast_one]
  have hunit (v w : ZMod q) (hs : v^n = w^n) (hv : v = 0) : w = 0 := by
    rw [hv, zero_pow hp.ne_zero] at hs
    by_contra h
    exact pow_ne_zero n h hs.symm
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro h
    have h' := hunit _ _ same h
    simp [h,h'] at hdiff
  have hz0 : (z : ZMod q) ≠ 0 := by
    intro h
    exact hx0 (hunit _ _ same.symm h)
  have hpow : u ^ n = 1 := by
    dsimp [u]
    rw [div_pow, ← same, div_self (pow_ne_zero n hx0)]
  have hne : u ≠ 1 := by
    intro h
    have heq := (div_eq_one_iff_eq hx0).mp h
    rw [heq] at hdiff
    simp at hdiff
  have hord := orderOf_eq_prime hpow hne
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero hz0 hx0)

private theorem mersenne_not_proper_power {a n k : ℕ} (ha : 1 < a) (hn : 1 < n)
    (hk : 1 < k) : a^k + 1 ≠ 2^n := by
  intro he
  have hfour : 4 ∣ a^k+1 := by rw [he]; exact pow_dvd_pow 2 hn
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hea
    have h2 := (even_iff_two_dvd.mp hea).trans (dvd_pow_self a (by omega : k ≠ 0))
    have had : 2 ∣ a^k + 1 := (by decide : 2 ∣ 4).trans hfour
    exact (by decide : ¬ (2 ∣ 1)) ((Nat.dvd_add_right h2).mp had)
  have hkodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨m,hm⟩
    have heq : a^k = (a^m)^2 := by rw [hm, pow_add, pow_two]
    rw [heq, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod (a^m)] at hfour
    have hh := Nat.mod_lt (a^m) (by decide : 0 < 4)
    interval_cases hu : a^m % 4 <;> norm_num at hfour
  have hdiv : a+1 ∣ 2^n := by
    rw [← he]
    simpa using hkodd.nat_add_dvd_pow_add_pow (x := a) (y := 1)
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have haEven : 2 ∣ a+1 := even_iff_two_dvd.mp (haodd.add_odd odd_one)
  have hsub : (2:ℤ) ∣ (a:ℤ) - (-1:ℤ) := by
    rw [sub_neg_eq_add]
    exact_mod_cast haEven
  have hnot : ¬ (2:ℤ) ∣ (a:ℤ) := by exact_mod_cast haodd.not_two_dvd_nat
  have hK : ¬ (2:ℤ) ∣ (k:ℤ) := by exact_mod_cast hkodd.not_two_dvd_nat
  have hv := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsub hnot hK
  have hi : (a:ℤ)^k - (-1:ℤ)^k = (2:ℤ)^n := by
    rw [hkodd.neg_one_pow, sub_neg_eq_add]
    exact_mod_cast he
  have hd' : (a:ℤ) - (-1:ℤ) = (2:ℤ)^d := by
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  rw [hi, hd', emultiplicity_pow_self_of_prime Int.prime_two,
    emultiplicity_pow_self_of_prime Int.prime_two] at hv
  have hh : n = d := by exact_mod_cast hv
  have hbad : a^k = a := by rw [hh, ← hd] at he; omega
  have hlt : a^1 < a^k := Nat.pow_lt_pow_right ha hk
  simp [hbad] at hlt

private theorem large_square_gap_not_prime_power {x q k : ℕ} (hx : 3 < x) (hq : q.Prime) :
    x^2 - 1 ≠ q^k := by
  intro he
  have hadd : x - 1 + 1 = x := by omega
  have hfac : (x-1)*(x+1) = q^k := by
    have hle : 1 ≤ x^2 := by nlinarith
    have hx2 := Nat.sub_add_cancel hle
    nlinarith
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow hq).mp
    (show x-1 ∣ q^k from hfac ▸ dvd_mul_right _ _)
  obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow hq).mp
    (show x+1 ∣ q^k from hfac ▸ dvd_mul_left _ _)
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hf' : f ≠ 0 := by rintro rfl; simp at hf; omega
  have qd : q ∣ x-1 := hd ▸ dvd_pow_self _ hd'
  have qf : q ∣ x+1 := hf ▸ dvd_pow_self _ hf'
  have hs : x+1 = x-1+2 := by omega
  have q2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp <| by
    rw [hs] at qf
    exact (Nat.dvd_add_right qd).mp qf
  subst q
  have hd2 : 2 ≤ d := by by_contra! h; interval_cases d <;> norm_num at hd <;> omega
  have hf2 : 2 ≤ f := by by_contra! h; interval_cases f <;> norm_num at hf <;> omega
  have dx : 4 ∣ x-1 := hd ▸ pow_dvd_pow 2 hd2
  have fx : 4 ∣ x+1 := hf ▸ pow_dvd_pow 2 hf2
  rw [hs] at fx
  exact (by decide : ¬ (4 ∣ 2)) ((Nat.dvd_add_right dx).mp fx)

/-- On the unit-input face, a prime-power other base cannot bridge the gap
between 1 and any perfect power with exponent at least three. -/
theorem unit_input_prime_power_exclusion {q k z n : ℕ} (hq : q.Prime)
    (hk : 2 ≤ k) (hn : 3 ≤ n) : 1 + q^k ≠ z^n := by
  intro he
  have hqpos := Nat.pow_pos (n := k) hq.pos
  have hz : 1 < z := by
    by_contra! he'
    interval_cases z <;> simp_all [show n ≠ 0 by omega]
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨m, hm⟩ := hne
    have h2 : 2 ≤ m := by omega
    have hz2 : 3 < z^m := by
      have hi := Nat.pow_le_pow_left (show 2 ≤ z by omega) 2
      have hj := Nat.pow_le_pow_right (by omega : 0 < z) h2
      omega
    apply large_square_gap_not_prime_power (k := k) hz2 hq
    have heq : z^n = (z^m)^2 := by rw [hm, pow_add, pow_two]
    omega
  · have hd : z^n - 1^n = q^k := by simp; omega
    have hz' := odd_prime_power_chord_consecutive (by decide : 0 < 1) hz
      (Nat.coprime_one_left _) (by omega) hno hq hd
    have hz2 : z = 2 := by omega
    exact mersenne_not_proper_power (n := n) hq.one_lt (by omega) hk
      (by simpa [hz2, add_comm] using he)

/-- This version uses the base marks directly, independent of the exponent
signature and of the size of either base. -/
theorem unit_input_prime_power_base {b c j r : ℕ} (hj : 2 ≤ j) (hr : 3 ≤ r)
    (hb : ∃ q d : ℕ, q.Prime ∧ 0 < d ∧ b = q^d) : 1 + b^j ≠ c^r := by
  obtain ⟨q,d,hq,hd,rfl⟩ := hb
  rw [← pow_mul]
  exact unit_input_prime_power_exclusion hq (by nlinarith : 2 ≤ d*j) hr

end BealLayers

namespace BealLayers

/-
The Gaussian-integer proof below adapts seven modules by Yao Xu.
Copyright 2026 Yao Xu, catalan-lean4. Licensed under Apache-2.0.
Source: https://github.com/cadamcat/catalan-lean4/tree/4bf1f742eb341decbdfc59ec56e1616f4d13e33b/Catalan/Classical
The modules have been combined into one file and their namespaces and imports
adjusted for the platform checker. The Beal corollaries following them are additions.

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

/- Adapted source module: Catalan.Classical.Lebesgue.Coordinates. -/

namespace Lebesgue

lemma gaussian_re_dvd_re_pow_odd (z : GaussianInt) (n : ℕ) (hn : Odd n) :
    z.re ∣ (z ^ n).re
 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hrec : (z ^ (2 * (k + 1) + 1)).re =
          (z ^ (2 * k + 1)).re * (z.re ^ 2 - z.im ^ 2) -
            (z ^ (2 * k + 1)).im * (2 * z.re * z.im) := by
        rw [he, pow_add, pow_two]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      obtain ⟨t, ht⟩ := ih
      rw [hrec, ht]
      refine ⟨t * (z.re ^ 2 - z.im ^ 2) - 2 * (z ^ (2 * k + 1)).im * z.im, ?_⟩
      ring

lemma gaussian_re_pow_mod_four_of_even_im
    (z : GaussianInt) (hz : Even z.im) (n : ℕ) :
    (z ^ n).re ≡ z.re ^ n [ZMOD 4]
 := by
  have him (k : ℕ) : Even (z ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Zsqrtd.im_mul]
        exact (hz.mul_left _).add (ih.mul_right _)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (4 : ℤ) ∣ (z ^ n).im * z.im := by
        obtain ⟨r, hr⟩ := (even_iff_two_dvd.mp (him n))
        obtain ⟨s, hs⟩ := (even_iff_two_dvd.mp hz)
        refine ⟨r * s, ?_⟩
        rw [hr, hs]
        ring
      rw [Int.modEq_iff_dvd] at ih ⊢
      simp only [pow_succ, Zsqrtd.re_mul]
      have he : z.re ^ n * z.re -
          ((z ^ n).re * z.re + (-1) * (z ^ n).im * z.im) =
          (z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hcross

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue.Gaussian. -/

namespace Lebesgue

lemma lebesgue_solution_parity
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (h : x ^ p = y ^ 2 + 1) : Even y ∧ Odd x := by
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hy : Even y := by
    by_contra hye
    have hyodd : Odd y := (Int.even_or_odd y).resolve_left hye
    have hy2odd : Odd (y ^ 2) := by simpa only [pow_two] using hyodd.mul hyodd
    have hrhs : Even (y ^ 2 + 1) := hy2odd.add_one
    have hxpow : Even (x ^ p) := by
      rw [h]
      exact hrhs
    have hx_even : Even x := by
      by_contra hxe
      have hxodd : Odd x := (Int.even_or_odd x).resolve_left hxe
      exact odd_not_even (x ^ p) (hxodd.pow) hxpow
    obtain ⟨kx, hkx⟩ := hx_even
    obtain ⟨ky, hky⟩ := hyodd
    have hfour : (4 : ℤ) ∣ x ^ p := by
      refine ⟨x ^ (p - 2) * kx ^ 2, ?_⟩
      calc
        x ^ p = x ^ ((p - 2) + 2) :=
          congrArg (fun r : ℕ => x ^ r) (Nat.sub_add_cancel hpgt.le).symm
        _ = x ^ (p - 2) * x ^ 2 := pow_add x (p - 2) 2
        _ = 4 * (x ^ (p - 2) * kx ^ 2) := by rw [hkx]; ring
    obtain ⟨m, hm⟩ := hfour
    rw [h] at hm
    rw [hky] at hm
    have hmod : 4 * (ky ^ 2 + ky) + 2 = 4 * m := by
      nlinarith [hm]
    omega
  have hxpow : Odd (x ^ p) := by
    have hy2 : Even (y ^ 2) := by
      simpa only [pow_two] using hy.mul_left y
    rw [h]
    exact hy2.add_one
  have hx : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hpone : 1 ≤ p := hp.one_le
    have hxpow_even : Even (x ^ p) := by
      have he := Even.mul_left hxe (x ^ (p - 1))
      simpa only [← pow_succ, Nat.sub_add_cancel hpone] using he
    exact odd_not_even (x ^ p) hxpow hxpow_even
  exact ⟨hy, hx⟩

lemma gaussian_conjugate_coprime_of_even (y : ℤ) (hy : Even y) :
    IsCoprime (⟨1, y⟩ : GaussianInt) (⟨1, -y⟩ : GaussianInt) := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨1, -k⟩, ⟨0, -k⟩, ?_⟩
  subst y
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  all_goals ring

lemma gaussian_unit_pow_four (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hre_bound : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have him_bound : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  all_goals
    try
      rw [Zsqrtd.norm_def, hre, him] at hnorm
      norm_num at hnorm
  all_goals
    change ((⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ : GaussianInt) ^ 4) = 1
    rw [hre, him]
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma gaussian_unit_pow_surjective (n : ℕ) (hn : Odd n)
    (u : GaussianIntˣ) : ∃ v : GaussianIntˣ, v ^ n = u := by
  have horder : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one
    (gaussian_unit_pow_four u)
  have hcop4 : n.Coprime 4 := by
    have hcop4' := Nat.Coprime.pow_right 2 hn.coprime_two_left.symm
    norm_num at hcop4'
    exact hcop4'
  have hcop : n.Coprime (orderOf u) := Nat.Coprime.of_dvd_right horder hcop4
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨u ^ m, ?_⟩
  calc
    (u ^ m) ^ n = u ^ (m * n) := (pow_mul u m n).symm
    _ = u ^ (n * m) := by rw [Nat.mul_comm]
    _ = (u ^ n) ^ m := pow_mul u n m
    _ = u := hm

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue.Binomial. -/

namespace Lebesgue
open scoped BigOperators

private def gaussianRe : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma gaussian_imag_pow_even (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * j) = (((-1 : ℤ) ^ j * v ^ (2 * j) : ℤ) : GaussianInt) := by
  have hsq : (⟨0, v⟩ : GaussianInt) ^ 2 = ((-v ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [pow_mul, hsq, ← Int.cast_pow]
  congr 1
  rw [neg_pow, pow_mul]

lemma gaussian_imag_pow_odd_re (v : ℤ) (j : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, gaussian_imag_pow_even]
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]

lemma gaussian_imag_pow_re (v : ℤ) (k : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ k).re =
      if Even k then (-1 : ℤ) ^ (k / 2) * v ^ k else 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := he
    have hk : k = 2 * j := by omega
    rw [hk, gaussian_imag_pow_even, if_pos (even_two_mul j)]
    have hd : 2 * j / 2 = j := by omega
    simp only [Zsqrtd.re_intCast, hd]
  · obtain ⟨j, hj⟩ := ho
    have hk : k = 2 * j + 1 := by omega
    rw [hk, gaussian_imag_pow_odd_re, if_neg (by
      intro hEven
      obtain ⟨t, ht⟩ := hEven
      omega : ¬Even (2 * j + 1))]

lemma gaussian_re_binomial (v : ℤ) (p : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ j ∈ Finset.range (p / 2 + 1), (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j) := by
  classical
  have hz : (⟨1, v⟩ : GaussianInt) = (⟨0, v⟩ : GaussianInt) + 1 := by ext <;> simp
  have hfull : ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ) := by
    change gaussianRe ((⟨1, v⟩ : GaussianInt) ^ p) = _
    rw [hz, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (((⟨0, v⟩ : GaussianInt) ^ k * (1 : GaussianInt) ^ (p - k) * (p.choose k : GaussianInt))).re = _
    simp
  rw [hfull]
  have hfiltered :
      (∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ)) =
      ∑ k ∈ (Finset.range (p + 1)).filter Even,
        (-1 : ℤ) ^ (k / 2) * v ^ k * (p.choose k : ℤ) := by
    simp only [Finset.sum_filter, gaussian_imag_pow_re, ite_mul, zero_mul]
  rw [hfiltered]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro i hi j hj hij
    omega
  · intro k hk
    obtain ⟨hklt, j, hj⟩ := Finset.mem_filter.mp hk
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_range] at hklt ⊢
      omega
    · omega
  · intro j _
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    ring

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue.Orders. -/

namespace Lebesgue

lemma lebesgue_even_term_order
    (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) (hjp : 2 * j ≤ p)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    emultiplicity (2 : ℤ) ((p.choose 2 : ℤ) * v ^ 2) <
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have hj0 : j ≠ 0 := by omega
  have hjodd0 : 2 * j - 1 ≠ 0 := by omega
  have hchoose0 : p.choose 2 ≠ 0 := Nat.choose_ne_zero (le_trans (by decide : 2 ≤ 3) hp3)
  have hchoosej0 : p.choose (2 * j) ≠ 0 := Nat.choose_ne_zero hjp
  have hchooseTail0 : (p - 2).choose (2 * j - 2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hchoose2 : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * j * (2 * j - 1) / 2 = (j * (2 * j - 1) * 2) / 2 := by congr 1; ring
      _ = j * (2 * j - 1) := Nat.mul_div_cancel _ (by decide)
  have hbin : p.choose (2 * j) * (j * (2 * j - 1)) =
      p.choose 2 * (p - 2).choose (2 * j - 2) := by
    simpa only [hchoose2] using (Nat.choose_mul (n := p) (k := 2 * j) (s := 2) (by omega))
  have hodd : padicValNat 2 (2 * j - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have horder : padicValNat 2 (p.choose (2 * j)) + padicValNat 2 j =
      padicValNat 2 (p.choose 2) + padicValNat 2 ((p - 2).choose (2 * j - 2)) := by
    have hh := congrArg (padicValNat 2) hbin
    rw [padicValNat.mul hchoosej0 (mul_ne_zero hj0 hjodd0),
      padicValNat.mul hj0 hjodd0, hodd, add_zero,
      padicValNat.mul hchoose0 hchooseTail0] at hh
    exact hh
  have hjorder : padicValNat 2 j < 2 * j - 2 :=
    ((padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj0)).trans_le (by omega)
  have hvabs0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hvorder : 1 ≤ padicValNat 2 v.natAbs :=
    one_le_padicValNat_of_dvd hvabs0 (even_iff_two_dvd.mp hv.natAbs)
  have hmain : padicValNat 2 (p.choose 2 * v.natAbs ^ 2) <
      padicValNat 2 (p.choose (2 * j) * v.natAbs ^ (2 * j)) := by
    rw [padicValNat.mul hchoose0 (pow_ne_zero _ hvabs0),
      padicValNat.mul hchoosej0 (pow_ne_zero _ hvabs0),
      padicValNat.pow, padicValNat.pow]
    have hjadd : (2 * j - 2) + 2 = 2 * j := by omega
    have hmul : 2 * j - 2 ≤ (2 * j - 2) * padicValNat 2 v.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * j - 2) hvorder
    have hdist : (2 * j - 2) * padicValNat 2 v.natAbs +
        2 * padicValNat 2 v.natAbs = 2 * j * padicValNat 2 v.natAbs := by
      rw [← Nat.add_mul, hjadd]
    omega
  have hA := Int.emultiplicity_natAbs 2 ((p.choose 2 : ℤ) * v ^ 2)
  have hB := Int.emultiplicity_natAbs 2 ((p.choose (2 * j) : ℤ) * v ^ (2 * j))
  norm_num only [Nat.cast_ofNat] at hA hB
  rw [← hA, ← hB]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [← padicValNat_eq_emultiplicity (mul_ne_zero hchoose0 (pow_ne_zero _ hvabs0)),
    ← padicValNat_eq_emultiplicity (mul_ne_zero hchoosej0 (pow_ne_zero _ hvabs0))]
  exact_mod_cast hmain

lemma int_sum_ne_zero_of_unique_min_order
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ℤ) (hfi : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i →
      emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : emultiplicity (2 : ℤ) (f i) < ⊤ :=
    emultiplicity_lt_top.mpr (padicValRat.finite_int_prime_iff.mpr hfi)
  have hsum : ∀ t : Finset ι,
      (∀ j ∈ t, emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) →
        emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (∑ j ∈ t, f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, emultiplicity_zero] using hfin
    | @insert j t hjt ih =>
      intro ht
      rw [Finset.sum_insert hjt]
      apply lt_of_lt_of_le _ min_le_emultiplicity_add
      apply lt_min
      · exact ht j (Finset.mem_insert_self _ _)
      · exact ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
  have htail := hsum (s.erase i) (fun j hj =>
    hmin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have heq : emultiplicity (2 : ℤ) (∑ j ∈ s, f j) = emultiplicity (2 : ℤ) (f i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    exact emultiplicity_add_of_gt htail
  intro hz
  rw [hz, emultiplicity_zero] at heq
  exact (ne_of_lt hfin) heq.symm

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue.Normalize. -/

namespace Lebesgue

lemma gaussian_root_normalization
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ℤ) (hy : Even y) (hy0 : y ≠ 0)
    (z : GaussianInt) (hz : z ^ p = (⟨1, y⟩ : GaussianInt)) :
    ∃ v : ℤ, Even v ∧ v ≠ 0 ∧ z = (⟨1, v⟩ : GaussianInt)
 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : z.re ∣ (1 : ℤ) := by
    simpa only [hz] using gaussian_re_dvd_re_pow_odd z p hpodd
  have hrepm : z.re = 1 ∨ z.re = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)
  have hre2 : z.re ^ 2 = 1 := by
    rcases hrepm with h | h <;> simp [h]
  have hnormpow : z.norm ^ p = 1 + y ^ 2 := by
    calc
      z.norm ^ p = (z ^ p).norm :=
        (map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) z p).symm
      _ = (⟨1, y⟩ : GaussianInt).norm := congrArg Zsqrtd.norm hz
      _ = 1 + y ^ 2 := by simp [Zsqrtd.norm_def, pow_two]
  have hnormodd : Odd z.norm := by
    apply (Int.odd_pow' hp.ne_zero).mp
    rw [hnormpow]
    exact (hy.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).one_add
  have hnorm : z.norm = 1 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    nlinarith only [hre2]
  have him2 : Even (z.im ^ 2) := by
    rw [hnorm] at hnormodd
    exact (Int.odd_add.mp hnormodd).mp odd_one
  have him : Even z.im := by
    by_contra h
    have ho : Odd z.im := Int.not_even_iff_odd.mp h
    exact (Int.not_even_iff_odd.mpr (ho.pow (n := 2))) him2
  have hre : z.re = 1 := by
    rcases hrepm with h | h
    · exact h
    · have hm := gaussian_re_pow_mod_four_of_even_im z him p
      rw [hz, h, hpodd.neg_one_pow] at hm
      norm_num [Int.ModEq] at hm
  refine ⟨z.im, him, ?_, ?_⟩
  · intro hi0
    have hz1 : z = 1 := by
      apply Zsqrtd.ext
      · exact hre
      · exact hi0
    rw [hz1, one_pow] at hz
    have hy1 := congrArg Zsqrtd.im hz
    exact hy0 (by simpa using hy1.symm)
  · exact Zsqrtd.ext hre rfl

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue.RealPart. -/

namespace Lebesgue
open scoped BigOperators

lemma gaussian_even_imag_real_ne_one
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re ≠ 1 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let f : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j)
  let s := (Finset.range (p / 2 + 1)).erase 0
  have h1s : 1 ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_range]
    omega
  have hf1 : f 1 ≠ 0 := by
    change (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * v ^ (2 * 1) ≠ 0
    norm_num only [pow_one, mul_one, neg_one_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hp.two_le)))
      (pow_ne_zero 2 hv0)
  have h2prime : Prime (2 : ℤ) := by norm_num
  have horder (j : ℕ) : emultiplicity (2 : ℤ) (f j) =
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
    dsimp only [f]
    rw [mul_assoc, emultiplicity_mul h2prime,
      emultiplicity_of_isUnit_right h2prime.not_isUnit (isUnit_one.neg.pow j), zero_add]
  have hmin : ∀ j ∈ s, j ≠ 1 → emultiplicity (2 : ℤ) (f 1) < emultiplicity (2 : ℤ) (f j) := by
    intro j hj hj1
    have hj' := Finset.mem_erase.mp hj
    have hjlt := Finset.mem_range.mp hj'.2
    have hj2 : 2 ≤ j := by omega
    have hjp : 2 * j ≤ p := by omega
    rw [horder 1, horder j]
    simpa only [mul_one] using lebesgue_even_term_order p j hp hp2 hj2 hjp v hv hv0
  have hnonzero := int_sum_ne_zero_of_unique_min_order s 1 h1s f hf1 hmin
  intro heq
  have hsum : (∑ j ∈ Finset.range (p / 2 + 1), f j) = 1 :=
    (gaussian_re_binomial v p).symm.trans heq
  have hsplit := Finset.sum_erase_add (s := Finset.range (p / 2 + 1)) (f := f)
    (show 0 ∈ Finset.range (p / 2 + 1) by simp)
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ j ∈ s, f j) + f 0 = _ at hsplit
  rw [hf0, hsum] at hsplit
  exact hnonzero (by omega)

end Lebesgue

/- Adapted source module: Catalan.Classical.Lebesgue. -/

namespace Lebesgue

lemma exists_gaussian_root_of_solution
    (p : ℕ) (hp : Odd p) (x y : ℤ) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ z : GaussianInt, z ^ p = (⟨1, y⟩ : GaussianInt) := by
  have hprod : (⟨1, y⟩ : GaussianInt) * (⟨1, -y⟩ : GaussianInt) = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (gaussian_conjugate_coprime_of_even y hy) hprod
  obtain ⟨w, hw⟩ := gaussian_unit_pow_surjective p hp u
  refine ⟨z * (w : GaussianInt), ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hw, hu]

end Lebesgue


theorem lebesgue_q_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ 2 + 1 := by
  intro h
  obtain ⟨hyeven, _⟩ := Lebesgue.lebesgue_solution_parity p hp hp2 x y h
  obtain ⟨z, hz⟩ := Lebesgue.exists_gaussian_root_of_solution p (hp.odd_of_ne_two hp2) x y hyeven h
  obtain ⟨v, hv, hv0, hshape⟩ := Lebesgue.gaussian_root_normalization p hp hp2 y hyeven hy z hz
  apply Lebesgue.gaussian_even_imag_real_ne_one p hp hp2 v hv hv0
  have hre := congrArg Zsqrtd.re hz
  simpa only [hshape] using hre

private theorem no_successor_square_nat {x y : ℕ} (hx : 0 < x) : x^2 + 1 ≠ y^2 := by
  intro he
  by_cases h : y ≤ x
  · have hsq := Nat.pow_le_pow_left h 2
    omega
  · have hsq := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2
    nlinarith

/-- Lebesgue's theorem on the square-marked unit face, for every natural
output exponent at least two. -/
theorem unit_square_gap_exclusion {x c r : ℕ} (hx : 0 < x) (hr : 2 ≤ r) :
    x^2 + 1 ≠ c^r := by
  intro he
  obtain ⟨p,hp,⟨k,hk⟩⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have fac : c^r = (c^k)^p := by rw [hk, Nat.mul_comm p k, pow_mul]
  rw [fac] at he
  by_cases heven : p = 2
  · subst p
    exact no_successor_square_nat hx he
  · have hc : 0 < c^k := by
      by_contra! hh
      have hz : c^k = 0 := by omega
      rw [hz, zero_pow hp.ne_zero] at he
      omega
    exact lebesgue_q_two p hp heven (c^k : ℕ) x (by exact_mod_cast hc.ne')
      (by exact_mod_cast hx.ne') (by exact_mod_cast he.symm)

/-- If the nonunit input term is a square, the unit face is empty regardless
of the prime support of either base. -/
theorem unit_input_square_mark {b c j r : ℕ} (hb : 0 < b) (hr : 2 ≤ r)
    (hmark : ∃ x : ℕ, b^j = x^2) : 1 + b^j ≠ c^r := by
  obtain ⟨x,hx⟩ := hmark
  have hx0 : 0 < x := by
    have hg := Nat.pow_pos (n := j) hb
    by_contra! hz
    have : x = 0 := by omega
    simp_all
  rw [hx, add_comm]
  exact unit_square_gap_exclusion hx0 hr


end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.H3 := by
  intro b c j r hb hj hr bad eqn
  rcases bad with primeBase | squareMark | primeOut
  · exact BealLayers.unit_input_prime_power_base (by omega) hr primeBase eqn
  · exact BealLayers.unit_input_square_mark hb (by omega) squareMark eqn
  · rcases Nat.even_or_odd j with ⟨k,hk⟩ | odd
    · apply BealLayers.unit_input_square_mark hb (by omega : 2 ≤ r) _ eqn
      exact ⟨b^k, by rw [hk, pow_add, pow_two]⟩
    · obtain ⟨p,k,hp,hc⟩ := primeOut
      have he : 1^j + b^j = c^r := by simpa using eqn
      obtain ⟨q,hq,hqc,hnew⟩ := OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime
        (by decide : 0 < 1) hb (Nat.coprime_one_left b) odd hj hr he
      have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hc ▸ hqc))
      obtain ⟨s,hs,hsum⟩ := Nat.exists_prime_and_dvd (by omega : 1+b ≠ 1)
      have hsc := hs.dvd_of_dvd_pow (he ▸ hsum.trans (odd.nat_add_dvd_pow_add_pow 1 b) : s ∣ c^r)
      have hsp := (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow (hc ▸ hsc))
      exact hnew (hsp.trans hqp.symm ▸ hsum)
