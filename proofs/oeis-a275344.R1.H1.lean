import OMAReductions.R_oeis_a275344_R1

/-!
# The large-index signed representations for A275344
Credit: @sunidhiashtekar

The Gauss–Legendre formalization below is adapted by combining the source files
of Juan Pablo Traverso Gianini's Apache-2.0 development, revision
783ec66b0db2ff2acf75cc2cd22a9e69737411b5,
https://github.com/jtraverso/three-squares-gauss-legendre .
The original author and copyright notices are retained.
-/

/-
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


namespace SquareLinearFourSquares

def eligibleRoot (n s : ℕ) : Bool :=
  decide (s % 2 = 1) && decide (s % 7 ≠ 0) &&
    ([1, 2, 4, 8, 9, 13, 15, 16] : List ℤ).contains
      ((28 * ((n % 17 : ℕ) : ℤ) - 2 * ((s % 17 : ℕ) : ℤ) ^ 4) % 17)

def rootsAfter (n b : ℕ) : List ℕ :=
  (List.range' 1 34).filter fun i => eligibleRoot n (b + i)

private def twoMatches (p : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | i :: is => if p i then is.any p else twoMatches p is

private theorem twoMatches_sound (p : ℕ → Bool) (xs : List ℕ) :
    twoMatches p xs = true → 2 ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp [twoMatches]
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [twoMatches, hx, if_true, List.filter_cons_of_pos, List.length_cons]
      intro h
      obtain ⟨i, his, hip⟩ := List.any_eq_true.mp h
      have hm : i ∈ xs.filter p := List.mem_filter.mpr ⟨his, hip⟩
      have hn : xs.filter p ≠ [] := fun hz => by simp [hz] at hm
      have hp := List.length_pos_iff.mpr hn
      omega
    · simpa [twoMatches, hx] using ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem root_gap_check_row (n : ℕ) (hn : n < 17) : (List.range 238).all (fun b =>
    twoMatches (fun i => eligibleRoot n (b + i)) (List.range' 1 34)) = true := by
  interval_cases n <;> decide +kernel

theorem eligible_roots_in_next_window (n b : ℕ) :
    ∃ i j : ℕ, i ∈ List.range' 1 34 ∧ j ∈ List.range' 1 34 ∧ i ≠ j ∧
      eligibleRoot n (b + i) = true ∧ eligibleRoot n (b + j) = true := by
  have hperiodic (i : ℕ) : eligibleRoot n (b + i) = eligibleRoot (n % 17) (b % 238 + i) := by
    have h2 : (b + i) % 2 = (b % 238 + i) % 2 := by omega
    have h7 : (b + i) % 7 = (b % 238 + i) % 7 := by omega
    have h17 : (b + i) % 17 = (b % 238 + i) % 17 := by omega
    simp only [eligibleRoot, h2, h7, h17, Nat.mod_mod]
  have hm := root_gap_check_row (n % 17) (Nat.mod_lt _ (by decide))
  have h : 2 ≤ (rootsAfter (n % 17) (b % 238)).length :=
    twoMatches_sound _ _ (List.all_eq_true.mp hm (b % 238)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have hnodup : (rootsAfter (n % 17) (b % 238)).Nodup :=
    (List.nodup_range' 1 (by decide)).filter _
  generalize hroots : rootsAfter (n % 17) (b % 238) = rs at h hnodup
  cases rs with
  | nil => simp at h
  | cons i rs =>
    cases rs with
    | nil => simp at h
    | cons j rs =>
      have hi : i ∈ rootsAfter (n % 17) (b % 238) := by simp [hroots]
      have hj : j ∈ rootsAfter (n % 17) (b % 238) := by simp [hroots]
      obtain ⟨hir, hie⟩ := List.mem_filter.mp hi
      obtain ⟨hjr, hje⟩ := List.mem_filter.mp hj
      have hij : i ≠ j := fun heq => (List.nodup_cons.mp hnodup).1 (by simp [heq])
      exact ⟨i, j, hir, hjr, hij, hperiodic i ▸ hie, hperiodic j ▸ hje⟩

private theorem fourth_ge_self (v : ℕ) : v ≤ v ^ 4 := by
  cases v with
  | zero => simp
  | succ v =>
    have hm : (v + 1) * 1 ^ 3 ≤ (v + 1) * (v + 1) ^ 3 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    simpa [pow_succ, mul_comm (v + 1)] using hm

theorem two_eligible_roots_above_cutoff {n : ℕ} (hn : 841000000000 ≤ n) :
    ∃ s t : ℕ, s ≠ t ∧ eligibleRoot n s = true ∧ eligibleRoot n t = true ∧
      13 * n < s ^ 4 ∧ s ^ 4 ≤ 14 * n ∧ 13 * n < t ^ 4 ∧ t ^ 4 ≤ 14 * n := by
  have exists_large : ∃ s : ℕ, 13 * n < s ^ 4 :=
    ⟨13 * n + 1, lt_of_lt_of_le (by omega) (fourth_ge_self _)⟩
  let k := Nat.find exists_large - 1
  have hfind := Nat.find_spec exists_large
  have hfind_pos : 0 < Nat.find exists_large := by
    by_contra! h
    have hz : Nat.find exists_large = 0 := by omega
    rw [hz] at hfind
    simp at hfind
  have hsucc : k + 1 = Nat.find exists_large := by dsimp [k]; omega
  have hlow : k ^ 4 ≤ 13 * n := Nat.le_of_not_gt
    (Nat.find_min exists_large (show k < Nat.find exists_large by omega))
  have hk : 1818 ≤ k := by
    by_contra! h
    have hbound := Nat.pow_le_pow_left (show k + 1 ≤ 1818 by omega) 4
    rw [hsucc] at hbound
    norm_num at hbound
    omega
  have hupp : (k + 34) ^ 4 ≤ 14 * n := by
    by_cases heq : k = 1818
    · rw [heq]
      norm_num
      omega
    · have hbound := Nat.pow_le_pow_left
        (show 1819 * (k + 34) ≤ 1853 * k by omega) 4
      simp only [mul_pow] at hbound
      norm_num at hbound
      omega
  obtain ⟨i, j, hi, hj, hne, he1, he2⟩ := eligible_roots_in_next_window n k
  rw [List.mem_range'] at hi hj
  refine ⟨k + i, k + j, by omega, he1, he2, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hfind (Nat.pow_le_pow_left (by omega) _)
  · exact le_trans (Nat.pow_le_pow_left (by omega) _) hupp
  · exact lt_of_lt_of_le hfind (Nat.pow_le_pow_left (by omega) _)
  · exact le_trans (Nat.pow_le_pow_left (by omega) _) hupp


end SquareLinearFourSquares


namespace SquareLinearFourSquares

/-- Invert the ternary sum-of-squares identity on its integral affine coset. -/
theorem decode_ternary {n r A B C : ℤ}
    (hnorm : A ^ 2 + B ^ 2 + C ^ 2 = 28 * n - 2 * r ^ 2)
    (hy : (14 : ℤ) ∣ 2 * r + 2 * A - B)
    (hz : (28 : ℤ) ∣ 6 * r + C - 3 * A)
    (hw : (28 : ℤ) ∣ A + 2 * B + 3 * C) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  obtain ⟨w, hw⟩ := hw
  have hA : A = 2 * w + r - 6 * z + 2 * y := by linarith
  have hB : B = 4 * w + 4 * r - 12 * z - 10 * y := by linarith
  have hC : C = 6 * w - 3 * r + 10 * z + 6 * y := by linarith
  refine ⟨r - 2 * y - 3 * z, y, z, w, by ring, ?_⟩
  rw [hA, hB, hC] at hnorm
  nlinarith only [hnorm]

/-- Check the inverse coset using residues modulo 4 and 7. -/
theorem decode_ternary_of_residues {n r A B C : ℤ}
    (hnorm : A ^ 2 + B ^ 2 + C ^ 2 = 28 * n - 2 * r ^ 2)
    (hA2 : A % 2 = r % 2) (hB2 : B % 2 = 0) (hAC4 : A % 4 = C % 4)
    (hB7 : (B - 2 * A - 2 * r) % 7 = 0) (hC7 : (C - 3 * A + 6 * r) % 7 = 0) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  have hy : (14 : ℤ) ∣ 2 * r + 2 * A - B := by omega
  have hz : (28 : ℤ) ∣ 6 * r + C - 3 * A := by omega
  have hw : (28 : ℤ) ∣ A + 2 * B + 3 * C := by omega
  exact decode_ternary hnorm hy hz hw

/-- Reflect a triple in a plane whose integer normal has squared length `p`.
The reflection is integral whenever the dot product is divisible by `p`. -/
theorem reflect_ternary {p A B C U V W k : ℤ}
    (hlen : U ^ 2 + V ^ 2 + W ^ 2 = p) (hdot : A * U + B * V + C * W = p * k) :
    (A - 2 * k * U) ^ 2 + (B - 2 * k * V) ^ 2 + (C - 2 * k * W) ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 := by
  calc
    _ = A ^ 2 + B ^ 2 + C ^ 2 - 4 * k * (A * U + B * V + C * W) +
        4 * k ^ 2 * (U ^ 2 + V ^ 2 + W ^ 2) := by ring
    _ = _ := by rw [hlen, hdot]; ring


end SquareLinearFourSquares


namespace SquareLinearFourSquares

abbrev Triple := ℤ × ℤ × ℤ

def norm (v : Triple) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def dot (v t : Triple) : ℤ := v.1 * t.1 + v.2.1 * t.2.1 + v.2.2 * t.2.2

def reflected (v t : Triple) (k : ℤ) : Triple :=
  (v.1 - 2 * k * t.1, v.2.1 - 2 * k * t.2.1, v.2.2 - 2 * k * t.2.2)

def reduce (modulus : ℤ) (v : Triple) : Triple :=
  (v.1 % modulus, v.2.1 % modulus, v.2.2 % modulus)

def triples (size : ℕ) : List Triple :=
  (List.range size).flatMap fun (a : ℕ) => (List.range size).flatMap fun (b : ℕ) =>
    (List.range size).map fun (c : ℕ) => ((a : ℤ), (b : ℤ), (c : ℤ))

def permutations (v : Triple) : List Triple :=
  let (a, b, c) := v
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

def orientations (v : Triple) : List Triple :=
  (permutations v).flatMap fun (a, b, c) =>
    [(a, b, c), (-a, b, c), (a, -b, c), (a, b, -c),
      (-a, -b, c), (-a, b, -c), (a, -b, -c), (-a, -b, -c)]

private theorem permutation_preserves_norm {v u : Triple} (h : u ∈ permutations v) : norm u = norm v := by
  rcases v with ⟨a, b, c⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> simp only [norm] <;> ring

theorem orientation_preserves_norm {v u : Triple} (h : u ∈ orientations v) : norm u = norm v := by
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp h
  rw [← permutation_preserves_norm hq]
  rcases q with ⟨a, b, c⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h <;> rw [h] <;> simp only [norm] <;> ring

def inCoset (v : Triple) : Bool :=
  let (a, b, c) := v
  decide (a % 2 = 1) && decide (b % 2 = 0) && decide (a % 4 = c % 4) &&
    decide ((b - 2 * a - 2) % 7 = 0) && decide ((c - 3 * a + 6) % 7 = 0)

def goodOrbit (v : Triple) : Bool := (orientations v).any inCoset

def badRepresentatives : List Triple :=
  [(0, 1, 5), (0, 9, 13), (1, 5, 14), (2, 5, 5), (2, 9, 9),
    (3, 6, 11), (3, 8, 11), (5, 5, 12), (9, 9, 12), (9, 13, 14)]

def hasBadRepresentative (v : Triple) : Bool :=
  (orientations v).any fun u => badRepresentatives.contains (reduce 28 u)

def normals : List Triple :=
  (orientations (4, 1, 0)) ++ (orientations (3, 2, 2))

def squareNorm17 (v : Triple) : Bool :=
  ([1, 2, 4, 8, 9, 13, 15, 16] : List ℤ).contains (norm v % 17)

def usefulNormals (bad : Triple) : List Triple :=
  normals.filter fun t => goodOrbit (reflected bad t (5 * dot bad t))

def residueOK (v : Triple) : Bool :=
  if norm v % 28 = 26 then goodOrbit v || hasBadRepresentative v else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residue_classification_row (a : ℕ) (ha : a < 28) :
    (List.range 28).all (fun b => (List.range 28).all (fun c => residueOK (a, b, c))) = true := by
  interval_cases a <;> decide +kernel

theorem residue_classification : (triples 28).all residueOK = true := by
  simp only [triples, List.all_flatMap, List.all_map]
  exact List.all_eq_true.mpr fun a ha => residue_classification_row a (List.mem_range.mp ha)

private def reflectionOK (useful : List Triple) (v : Triple) : Bool :=
  if squareNorm17 v then useful.any (fun t => decide (dot v t % 17 = 0)) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reflection_coverage_row (a : ℕ) (ha : a < 17) :
    badRepresentatives.all (fun bad =>
      let useful := usefulNormals bad
      (List.range 17).all (fun b => (List.range 17).all (fun c => reflectionOK useful (a, b, c)))) =
      true := by
  interval_cases a <;> decide +kernel

theorem reflection_coverage : badRepresentatives.all (fun bad =>
    (triples 17).all (reflectionOK (usefulNormals bad))) = true := by
  simp only [triples, List.all_flatMap, List.all_map]
  exact List.all_eq_true.mpr fun bad hb => List.all_eq_true.mpr fun a ha =>
    List.all_eq_true.mp (reflection_coverage_row a (List.mem_range.mp ha)) bad hb

theorem classify_residue (b : Triple) (hb : b ∈ triples 28) (h : norm b % 28 = 26) :
    goodOrbit b = true ∨ hasBadRepresentative b = true := by
  have he := List.all_eq_true.mp residue_classification b hb
  simpa only [residueOK, h, if_true, Bool.or_eq_true] using he

theorem normal_for_bad_residue (b : Triple) (hb : b ∈ badRepresentatives)
    (v : Triple) (hv : v ∈ triples 17) (hs : squareNorm17 v = true) :
    ∃ t ∈ usefulNormals b, dot v t % 17 = 0 := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp reflection_coverage b hb) v hv
  simp only [reflectionOK, hs, if_true] at he
  obtain ⟨t, ht, hdot⟩ := List.any_eq_true.mp he
  exact ⟨t, ht, of_decide_eq_true hdot⟩


end SquareLinearFourSquares


namespace SquareLinearFourSquares

private def scale (d : ℤ) (v : Triple) : Triple :=
  (d * v.1, d * v.2.1, d * v.2.2)

/-- The integral triple is congruent to a multiple of the tabulated one. -/
private def Scaled (m r : ℤ) (v b : Triple) : Prop :=
  v.1 ≡ r * b.1 [ZMOD m] ∧ v.2.1 ≡ r * b.2.1 [ZMOD m] ∧ v.2.2 ≡ r * b.2.2 [ZMOD m]

private theorem scaled_reduce {m r : ℤ} {v b : Triple} (h : Scaled m r v b) :
    Scaled m r v (reduce m b) :=
  ⟨h.1.trans ((Int.mod_modEq _ _).symm.mul_left r),
    h.2.1.trans ((Int.mod_modEq _ _).symm.mul_left r),
    h.2.2.trans ((Int.mod_modEq _ _).symm.mul_left r)⟩

private theorem scaled_norm {m r : ℤ} {v b : Triple} (h : Scaled m r v b) :
    norm v ≡ r ^ 2 * norm b [ZMOD m] := by
  simpa only [norm, mul_pow, mul_add] using
    ((h.1.pow 2).add (h.2.1.pow 2)).add (h.2.2.pow 2)

private theorem scaled_dot {m r : ℤ} {v b : Triple} (h : Scaled m r v b) (t : Triple) :
    dot v t ≡ r * dot b t [ZMOD m] := by
  have hh := ((h.1.mul_right t.1).add (h.2.1.mul_right t.2.1)).add
    (h.2.2.mul_right t.2.2)
  unfold dot
  convert hh using 1
  ring

private theorem lift_permutation {m r : ℤ} {v b c : Triple} (h : Scaled m r v b)
    (hc : c ∈ permutations b) : ∃ u ∈ permutations v, Scaled m r u c := by
  rcases v with ⟨x, y, z⟩
  rcases b with ⟨a, b, d⟩
  rcases h with ⟨hx, hy, hz⟩
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x,y,z), by simp [permutations], hx, hy, hz⟩
  · exact ⟨(x,z,y), by simp [permutations], hx, hz, hy⟩
  · exact ⟨(y,x,z), by simp [permutations], hy, hx, hz⟩
  · exact ⟨(y,z,x), by simp [permutations], hy, hz, hx⟩
  · exact ⟨(z,x,y), by simp [permutations], hz, hx, hy⟩
  · exact ⟨(z,y,x), by simp [permutations], hz, hy, hx⟩

private theorem lift_orientation {m r : ℤ} {v b c : Triple} (h : Scaled m r v b)
    (hc : c ∈ orientations b) : ∃ u ∈ orientations v, Scaled m r u c := by
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, hs⟩ := lift_permutation h hp
  rcases q with ⟨x, y, z⟩
  rcases p with ⟨a, b, d⟩
  rcases hs with ⟨hx, hy, hz⟩
  have mem (u : Triple)
      (hu : u ∈ [(x,y,z), (-x,y,z), (x,-y,z), (x,y,-z), (-x,-y,z), (-x,y,-z),
        (x,-y,-z), (-x,-y,-z)]) : u ∈ orientations v := List.mem_flatMap.mpr ⟨_, hq, hu⟩
  have hnx : -x ≡ r * (-a) [ZMOD m] := by simpa only [mul_neg] using hx.neg
  have hny : -y ≡ r * (-b) [ZMOD m] := by simpa only [mul_neg] using hy.neg
  have hnz : -z ≡ r * (-d) [ZMOD m] := by simpa only [mul_neg] using hz.neg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x,y,z), mem _ (by simp), hx, hy, hz⟩
  · exact ⟨(-x,y,z), mem _ (by simp), hnx, hy, hz⟩
  · exact ⟨(x,-y,z), mem _ (by simp), hx, hny, hz⟩
  · exact ⟨(x,y,-z), mem _ (by simp), hx, hy, hnz⟩
  · exact ⟨(-x,-y,z), mem _ (by simp), hnx, hny, hz⟩
  · exact ⟨(-x,y,-z), mem _ (by simp), hnx, hy, hnz⟩
  · exact ⟨(x,-y,-z), mem _ (by simp), hx, hny, hnz⟩
  · exact ⟨(-x,-y,-z), mem _ (by simp), hnx, hny, hnz⟩

private theorem decode_good_orbit {n r : ℤ} {v b : Triple} (h : Scaled 28 r v b)
    (hnorm : norm v = 28 * n - 2 * r ^ 2) (hgood : goodOrbit b = true) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  obtain ⟨u, hu, hcoset⟩ := List.any_eq_true.mp hgood
  obtain ⟨p, hp, hpmod⟩ := lift_orientation h hu
  have hnorm' := (orientation_preserves_norm hp).trans hnorm
  rcases p with ⟨x, y, z⟩
  rcases u with ⟨a, b, c⟩
  rcases hpmod with ⟨hx, hy, hz⟩
  simp only [inCoset, Bool.and_eq_true, decide_eq_true_eq] at hcoset
  rcases hcoset with ⟨⟨⟨⟨ha, hb⟩, hac⟩, hlinB⟩, hlinC⟩
  have ha' : a ≡ 1 [ZMOD 2] := by exact ha
  have hb' : b ≡ 0 [ZMOD 2] := by exact hb
  have hac' : a ≡ c [ZMOD 4] := hac
  have hlinB' : b - 2 * a - 2 ≡ 0 [ZMOD 7] := by exact hlinB
  have hlinC' : c - 3 * a + 6 ≡ 0 [ZMOD 7] := by exact hlinC
  have hx2 : x % 2 = r % 2 := by
    simpa only [mul_one, Int.ModEq] using (hx.of_dvd (by decide : (2 : ℤ) ∣ 28)).trans (ha'.mul_left r)
  have hy2 : y % 2 = 0 := by
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using (hy.of_dvd (by decide : (2 : ℤ) ∣ 28)).trans (hb'.mul_left r)
  have hxz4 := ((hx.of_dvd (by decide : (4 : ℤ) ∣ 28)).trans (hac'.mul_left r)).trans
    (hz.of_dvd (by decide : (4 : ℤ) ∣ 28)).symm
  have hB := ((hy.sub (hx.mul_left 2)).sub_right (2 * r)).of_dvd (by decide : (7 : ℤ) ∣ 28)
  have hC := ((hz.sub (hx.mul_left 3)).add_right (6 * r)).of_dvd (by decide : (7 : ℤ) ∣ 28)
  have hB7 : (y - 2 * x - 2 * r) % 7 = 0 := by
    have hEq : r * b - 2 * (r * a) - 2 * r = r * (b - 2 * a - 2) := by ring
    rw [hEq] at hB
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using hB.trans (hlinB'.mul_left r)
  have hC7 : (z - 3 * x + 6 * r) % 7 = 0 := by
    have hEq : r * c - 3 * (r * a) + 6 * r = r * (c - 3 * a + 6) := by ring
    rw [hEq] at hC
    simpa only [mul_zero, Int.ModEq, Int.zero_emod] using hC.trans (hlinC'.mul_left r)
  exact decode_ternary_of_residues hnorm' hx2 hy2 hxz4 hB7 hC7

private theorem scaled_refl (m : ℤ) (v : Triple) : Scaled m 1 v v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Int.ModEq]

private theorem reduced_mem_triples (m : ℕ) (hm : 0 < m) (v : Triple) :
    reduce (m : ℤ) v ∈ triples m := by
  rcases v with ⟨x, y, z⟩
  have hpos : (0 : ℤ) < m := by exact_mod_cast hm
  have bounded (a : ℤ) : (a % (m : ℤ)).toNat ∈ List.range m := by
    apply List.mem_range.mpr
    exact_mod_cast (show ((a % (m : ℤ)).toNat : ℤ) < m by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
      exact Int.emod_lt_of_pos _ hpos)
  unfold triples
  refine List.mem_flatMap.mpr ⟨_, bounded x, List.mem_flatMap.mpr ⟨_, bounded y, ?_⟩⟩
  refine List.mem_map.mpr ⟨_, bounded z, ?_⟩
  simp only [reduce, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]

private theorem normalized_class {n r d : ℤ} {v : Triple}
    (hnorm : norm v = 28 * n - 2 * r ^ 2) (hd : r * d ≡ 1 [ZMOD 28]) :
    let b := reduce 28 (scale d v)
    Scaled 28 r v b ∧ norm b % 28 = 26 := by
  dsimp only
  have h (a : ℤ) : a ≡ r * (d * a) [ZMOD 28] := by
    simpa only [one_mul, mul_assoc] using hd.symm.mul_right a
  have hscaled : Scaled 28 r v (scale d v) := ⟨h _, h _, h _⟩
  refine ⟨scaled_reduce hscaled, ?_⟩
  have hb := scaled_norm (scaled_reduce (scaled_refl 28 (scale d v)))
  have hnormScale : norm (scale d v) = d ^ 2 * norm v := by simp only [norm, scale]; ring
  rw [one_pow, one_mul, hnormScale, hnorm] at hb
  have hm : d ^ 2 * (28 * n - 2 * r ^ 2) ≡ -2 * (r * d) ^ 2 [ZMOD 28] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(d ^ 2 * n), by ring⟩
  have hneg : -2 * (r * d) ^ 2 ≡ -2 [ZMOD 28] := by
    simpa only [one_pow, mul_one] using (hd.pow 2).mul_left (-2)
  have hres : (-2 : ℤ) ≡ 26 [ZMOD 28] := by decide
  exact (hb.symm.trans (hm.trans (hneg.trans hres)) : _)

private theorem lift_reflection {r k : ℤ} {v b t : Triple} (h : Scaled 28 r v b)
    (hk : dot v t = 17 * k) : Scaled 28 r (reflected v t k) (reflected b t (5 * dot b t)) := by
  have hd := scaled_dot h t
  rw [hk] at hd
  have hinv : (5 * 17 : ℤ) ≡ 1 [ZMOD 28] := by decide
  have hk' : k ≡ r * (5 * dot b t) [ZMOD 28] := by
    have htrans := (hinv.mul_right k).symm.trans (by
      simpa only [mul_assoc] using hd.mul_left 5)
    simpa only [one_mul, mul_left_comm 5 r] using htrans
  have coord {a c : ℤ} (ha : a ≡ r * c [ZMOD 28]) (e : ℤ) :
      a - 2 * k * e ≡ r * (c - 2 * (5 * dot b t) * e) [ZMOD 28] := by
    convert ha.sub ((hk'.mul_left 2).mul_right e) using 1
    ring
  exact ⟨coord h.1 _, coord h.2.1 _, coord h.2.2 _⟩

private theorem normal_has_norm {t : Triple} (ht : t ∈ normals) : norm t = 17 := by
  rcases List.mem_append.mp ht with ht | ht
  · exact (orientation_preserves_norm ht).trans (by decide)
  · exact (orientation_preserves_norm ht).trans (by decide)

/-- Extend the checked residue tables to an integral triple and decode its
affine coset. -/
theorem decode_using_reflections
    (classify : ∀ b ∈ triples 28, norm b % 28 = 26 →
      goodOrbit b = true ∨ hasBadRepresentative b = true)
    (coverage : ∀ b ∈ badRepresentatives, ∀ v ∈ triples 17, squareNorm17 v = true →
      ∃ t ∈ usefulNormals b, dot v t % 17 = 0)
    {n r d : ℤ} {v : Triple} (hnorm : norm v = 28 * n - 2 * r ^ 2)
    (hd : r * d ≡ 1 [ZMOD 28]) (hsquare : squareNorm17 v = true) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = r ∧ x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by
  let b := reduce 28 (scale d v)
  obtain ⟨hv, hb⟩ := normalized_class hnorm hd
  rcases classify b (reduced_mem_triples 28 (by decide) _) hb with hgood | hbad
  · exact decode_good_orbit hv hnorm hgood
  obtain ⟨c, hc, hcrep⟩ := List.any_eq_true.mp hbad
  obtain ⟨u, hu, hurel⟩ := lift_orientation hv hc
  have hurel' := scaled_reduce hurel
  have hunorm := orientation_preserves_norm hu
  have husquare : squareNorm17 u = true := by simpa only [squareNorm17, hunorm] using hsquare
  let u₀ := reduce 17 u
  have hu₀ : Scaled 17 1 u u₀ := scaled_reduce (scaled_refl 17 u)
  have hunorm₀ := scaled_norm hu₀
  have hsquare₀ : squareNorm17 u₀ = true := by
    have he : norm u % 17 = norm u₀ % 17 := by
      simpa only [one_pow, one_mul, Int.ModEq] using hunorm₀
    simpa only [squareNorm17, he] using husquare
  obtain ⟨t, ht, hdot⟩ := coverage (reduce 28 c) (List.contains_iff_mem.mp hcrep)
    u₀ (reduced_mem_triples 17 (by decide) _) hsquare₀
  have he : dot u t % 17 = dot u₀ t % 17 := by
    simpa only [one_mul, Int.ModEq] using scaled_dot hu₀ t
  obtain ⟨k, hk⟩ : (17 : ℤ) ∣ dot u t := by omega
  obtain ⟨hnormal, htGood⟩ := List.mem_filter.mp ht
  have htnorm := normal_has_norm hnormal
  have href : norm (reflected u t k) = norm u := reflect_ternary htnorm hk
  exact decode_good_orbit (lift_reflection hurel' hk) ((href.trans hunorm).trans hnorm) htGood

end SquareLinearFourSquares



/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/


namespace ThreeSquares

open MeasureTheory Matrix Real

/-- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/


namespace ThreeSquares

open Matrix

/-- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/-- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/


namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/


namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/


namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/-- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares



namespace SquareLinearFourSquares

/-- At an odd square root the ternary norm is 2 modulo 4, so no excluded
Gauss–Legendre square class can occur. -/
theorem exists_ternary_for_odd_root {n s : ℕ} (hs : s % 2 = 1) (hbound : s ^ 4 ≤ 14 * n) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 28 * (n : ℤ) - 2 * (s : ℤ) ^ 4 := by
  let K := 28 * n - 2 * s ^ 4
  have hle : 2 * s ^ 4 ≤ 28 * n := by omega
  have hsum : K + 2 * s ^ 4 = 28 * n := Nat.sub_add_cancel hle
  have hk : K % 4 = 2 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, s = 2 * q + 1 := ⟨s / 2, by omega⟩
    have hmod : 2 * s ^ 4 = 4 * (8 * q ^ 4 + 16 * q ^ 3 + 12 * q ^ 2 + 4 * q) + 2 := by
      rw [hq]
      ring
    omega
  have hclass : ¬ ∃ a b : ℕ, K = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, ha⟩
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      have hdvd : 4 ∣ K := ⟨4 ^ a * (8 * b + 7), by rw [ha]; ring⟩
      omega
  obtain ⟨A, B, C, h⟩ := ThreeSquares.sum_three_sq_of_not K hclass
  have hi : (K : ℤ) + 2 * (s : ℤ) ^ 4 = 28 * (n : ℤ) := by exact_mod_cast hsum
  exact ⟨A, B, C, by linarith⟩


end SquareLinearFourSquares


namespace SquareLinearFourSquares

private theorem inverse_of_eligible_square (s : ℕ) (hodd : s % 2 = 1) (hseven : s % 7 ≠ 0) :
    (s : ℤ) ^ 2 * (s : ℤ) ^ 4 ≡ 1 [ZMOD 28] := by
  have table (u : ℕ) (hu : u < 28) (ho : u % 2 = 1) (h7 : u % 7 ≠ 0) :
      (u : ℤ) ^ 6 ≡ 1 [ZMOD 28] := by
    interval_cases u <;> norm_num [Int.ModEq] at *
  have hbase : (s : ℤ) ≡ ((s % 28 : ℕ) : ℤ) [ZMOD 28] := by
    rw [Int.natCast_emod]
    exact (Int.mod_modEq _ _).symm
  have hs := (hbase.pow 6).trans (table (s % 28) (Nat.mod_lt _ (by decide))
    (by omega) (by omega))
  rw [← pow_add]
  exact hs

theorem signed_at_eligible_root (n s : ℕ) (he : eligibleRoot n s = true) (hbound : s ^ 4 ≤ 14 * n) :
    ∃ x y z w : ℤ, x + 2 * y + 3 * z = (s : ℤ) ^ 2 ∧
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
  simp only [eligibleRoot, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hodd, hseven⟩, hsquare⟩ := he
  obtain ⟨A, B, C, hnorm⟩ := exists_ternary_for_odd_root hodd hbound
  have hn17 : (n : ℤ) ≡ ((n % 17 : ℕ) : ℤ) [ZMOD 17] := by
    rw [Int.natCast_emod]
    exact (Int.mod_modEq _ _).symm
  have hs17 : (s : ℤ) ≡ ((s % 17 : ℕ) : ℤ) [ZMOD 17] := by
    rw [Int.natCast_emod]
    exact (Int.mod_modEq _ _).symm
  have hk := (hn17.mul_left 28).sub ((hs17.pow 4).mul_left 2)
  have heq : (28 * (n : ℤ) - 2 * (s : ℤ) ^ 4) % 17 =
      (28 * ((n % 17 : ℕ) : ℤ) - 2 * ((s % 17 : ℕ) : ℤ) ^ 4) % 17 := hk
  have hsq : squareNorm17 (A, B, C) = true := by
    simpa only [squareNorm17, norm, hnorm, heq] using hsquare
  apply decode_using_reflections classify_residue normal_for_bad_residue
    (v := (A, B, C)) (d := (s : ℤ) ^ 4) _ (inverse_of_eligible_square s hodd hseven) hsq
  change A ^ 2 + B ^ 2 + C ^ 2 = 28 * (n : ℤ) - 2 * ((s : ℤ) ^ 2) ^ 2
  rwa [← pow_mul]

end SquareLinearFourSquares

theorem OMA.solution : OMA.R_oeis_a275344_R1.H1 := by
  intro n hn
  obtain ⟨s, t, hst, se, te, slo, shi, tlo, thi⟩ :=
    SquareLinearFourSquares.two_eligible_roots_above_cutoff hn
  exact ⟨s, t, hst, slo, tlo, SquareLinearFourSquares.signed_at_eligible_root n s se shi,
    SquareLinearFourSquares.signed_at_eligible_root n t te thi⟩
