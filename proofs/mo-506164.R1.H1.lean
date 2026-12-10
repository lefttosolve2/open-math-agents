import OMAReductions.R_mo_506164_R1

-- Credit: @Takagi-Keen
/-
Port of the Apache-2.0 formalization by Carles Marín. Source revision:
https://github.com/karlesmarin/formalizations/tree/ee3696e88891b9732c01ed01017d573fc9c4eced
Module files were combined and the conditional rewrite names adapted to Lean 4.33.1.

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

section
/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# The Cauchy–Binet formula

For a rectangular pair `A : Matrix m n R`, `B : Matrix n m R` over a commutative ring,
the determinant of the (square) product `A * B` is the sum, over all `Fintype.card m`-element
subsets `S` of `n`, of the products of the two maximal minors selected by `S`:

`det (A * B) = ∑ S, det (A.submatrix e.symm (S.orderEmbOfFin _)) *
  det (B.submatrix (S.orderEmbOfFin _) e.symm)`

where `e : m ≃ Fin (Fintype.card m)` is the canonical enumeration and `S.orderEmbOfFin`
enumerates `S` in increasing order. If `Fintype.card m > Fintype.card n` the sum is empty and
the determinant vanishes; if `m ≃ n` the formula reduces to `det_mul`.

## Main results

* `Matrix.det_mul_eq_sum_det_submatrix_mul_prod`: the Leibniz-type expansion of `det (A * B)`
  over *all* index functions `g : m → n`, with the column-minor `det (A.submatrix id g)`
  weighted by `∏ i, B (g i) i`.
* `Matrix.det_mul_cauchyBinet`: the Cauchy–Binet formula.

## Implementation notes

The proof expands `det (A * B)` over all functions `g : m → n`
(`det_mul_eq_sum_det_submatrix_mul_prod`), discards the non-injective `g` (a repeated column),
and groups the injective ones by their image `S`: summing over the `(Fintype.card m)!`
relabellings of the columns of one minor reassembles the determinant of the other
(`Matrix.fiberSum`). A linear order on `n` is required only to name the sorted minors.
-/


open Equiv Finset

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Leibniz-type expansion of the determinant of a product: `det (A * B)` is the sum, over
*all* index functions `g : m → n`, of the column-minor `det (A.submatrix id g)` weighted by
`∏ i, B (g i) i`. This is the Cauchy–Binet formula before grouping the functions `g` by their
image. -/
theorem det_mul_eq_sum_det_submatrix_mul_prod (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ g : m → n, (A.submatrix id g).det * ∏ i, B (g i) i := by
  conv_lhs => rw [det_apply']
  simp_rw [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [Fintype n] in
/-- For a fixed column indexing `φ : Fin (card m) → n`, summing the summand of
`det_mul_eq_sum_det_submatrix_mul_prod` over all relabellings `π` of those columns rebuilds the
product of the two minors: the `A`-minor carries `sign π`, and summing the plain `B`-products
against that sign reconstructs the `B`-determinant. Holds for any `φ`. -/
private theorem fiberSum (A : Matrix m n R) (B : Matrix n m R)
    (φ : Fin (Fintype.card m) → n) :
    ∑ π : Equiv.Perm (Fin (Fintype.card m)),
        (A.submatrix id fun j => φ (π (Fintype.equivFin m j))).det
          * ∏ i, B (φ (π (Fintype.equivFin m i))) i
      = (A.submatrix (Fintype.equivFin m).symm φ).det
          * (B.submatrix φ (Fintype.equivFin m).symm).det := by
  set e := Fintype.equivFin m
  have hA : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (A.submatrix id fun j => φ (π (e j))).det
        = ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix e.symm φ).det := by
    intro π
    have e1 : (A.submatrix id fun j => φ (π (e j)))
        = ((A.submatrix e.symm φ).submatrix id ⇑π).submatrix ⇑e ⇑e := by
      ext i j; simp [submatrix_apply]
    rw [e1, Matrix.det_submatrix_equiv_self e, det_permute']
  have hB : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (∏ i, B (φ (π (e i))) i) = ∏ a, B (φ (π a)) (e.symm a) :=
    fun π => Fintype.prod_equiv e _ _ fun i => by simp
  simp_rw [hA, hB]
  rw [det_apply' (B.submatrix φ e.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [submatrix_apply]
  ring

section Regroup

variable [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
private theorem card_image_univ {g : m → n} (hg : Function.Injective g) :
    (Finset.image g Finset.univ).card = Fintype.card m := by
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ]

/-- The permutation of `Fin (card m)` recovered from an injective `g : m → n`: it relabels the
sorted image `S = image g` so that `S.orderEmbOfFin ∘ cbPerm ∘ equivFin = g`. -/
private noncomputable def cbPerm {g : m → n} (hg : Function.Injective g) :
    Equiv.Perm (Fin (Fintype.card m)) :=
  Equiv.ofBijective
    (fun a => ((Finset.image g Finset.univ).orderIsoOfFin (card_image_univ hg)).symm
      ⟨g ((Fintype.equivFin m).symm a), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      have h3 := ((Finset.image g Finset.univ).orderIsoOfFin
        (card_image_univ hg)).symm.injective hab
      exact (Fintype.equivFin m).symm.injective (hg (Subtype.ext_iff.mp h3))))

omit [DecidableEq m] [Fintype n] in
private theorem cbPerm_spec {g : m → n} (hg : Function.Injective g) (j : m) :
    (Finset.image g Finset.univ).orderEmbOfFin (card_image_univ hg)
      (cbPerm hg (Fintype.equivFin m j)) = g j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp only [cbPerm, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
    OrderIso.apply_symm_apply]

omit [DecidableEq m] [Fintype n] in
private theorem image_comp_orderEmbOfFin (S : Finset n) (hS : S.card = Fintype.card m)
    (π : Equiv.Perm (Fin (Fintype.card m))) :
    Finset.image (fun j => S.orderEmbOfFin hS (π (Fintype.equivFin m j))) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hS _
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨(Fintype.equivFin m).symm (π.symm a), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha⟩

/-- **The Cauchy–Binet formula.** The determinant of `A * B`, for a rectangular pair
`A : Matrix m n R` and `B : Matrix n m R`, is the sum over all `Fintype.card m`-element
subsets `S` of `n` of the product of the two maximal minors with columns (resp. rows)
selected by `S` in increasing order. -/
theorem det_mul_cauchyBinet (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ S : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix (Fintype.equivFin m).symm (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) (Fintype.equivFin m).symm).det := by
  classical
  rw [det_mul_eq_sum_det_submatrix_mul_prod]
  simp_rw [← fiberSum A B]
  rw [Finset.sum_sigma']
  have hvanish : ∀ g : m → n, ¬ Function.Injective g →
      (A.submatrix id g).det * ∏ i, B (g i) i = 0 := by
    intro g hg
    rw [Function.not_injective_iff] at hg
    obtain ⟨a, b, hgab, hab⟩ := hg
    rw [det_zero_of_column_eq hab fun x => by simp [submatrix_apply, hgab], zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => Function.Injective g) Finset.univ)
    (fun g _ hgf => hvanish g fun hinj => hgf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))]
  symm
  refine Finset.sum_bij
    (fun p _ => fun j => p.1.1.orderEmbOfFin p.1.2 (p.2 (Fintype.equivFin m j)))
    ?hi ?inj ?surj ?h
  case hi =>
    intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    exact (Fintype.equivFin m).injective
      (p.2.injective ((p.1.1.orderEmbOfFin p.1.2).injective hab))
  case inj =>
    rintro ⟨⟨S1, hS1⟩, π1⟩ _ ⟨⟨S2, hS2⟩, π2⟩ _ heq
    dsimp only at heq
    have hSeq : S1 = S2 := by
      rw [← image_comp_orderEmbOfFin S1 hS1 π1, ← image_comp_orderEmbOfFin S2 hS2 π2, heq]
    subst hSeq
    have hπ : π1 = π2 := by
      refine Equiv.ext fun a => ?_
      have h3 := congrFun heq ((Fintype.equivFin m).symm a)
      simp only [Equiv.apply_symm_apply] at h3
      exact (S1.orderEmbOfFin hS1).injective h3
    rw [hπ]
  case surj =>
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨⟨⟨Finset.image g Finset.univ, card_image_univ hg.2⟩, cbPerm hg.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    exact cbPerm_spec hg.2 j
  case h =>
    intro p _
    rfl

end Regroup

end Matrix
end

section
/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Oriented incidence matrix

This file defines the oriented incidence matrix `G.orientedIncMatrix R` of a simple graph `G`
over a linearly ordered vertex type, and proves the Gram factorization

`G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R`,

the standard factorization of the graph Laplacian `D - A`. This complements the unoriented
`G.incMatrix R`, whose Gram matrix is the signless Laplacian `D + A`
(`incMatrix_mul_transpose_diag` ff.): the signs are what produce the Laplacian.

## Main definitions

* `SimpleGraph.orientedIncMatrix`: the `α × Sym2 α` matrix with, in the column of an edge
  `e = s(u, w)` with `u < w`, entry `+1` at row `w` (the larger endpoint), `-1` at row `u`,
  and `0` elsewhere; columns of non-edges are zero.

## Main results

* `SimpleGraph.orientedIncMatrix_mul_transpose`: `N * Nᵀ = D - A`.

## Implementation notes

The orientation (each edge points from its smaller to its larger endpoint) is induced by the
linear order on the vertex type. Any orientation yields the same Gram matrix, since each edge
contributes `(±1)²` to a diagonal entry and `(+1) * (-1)` to an off-diagonal one.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {α : Type*} (G : SimpleGraph α)

/-- The oriented incidence matrix: for an edge `e` incident to `v`, the entry is `+1` if `v` is
the larger endpoint of `e` and `-1` if it is the smaller one; entries vanish off the incidence
set. -/
def orientedIncMatrix [Zero R] [One R] [Neg R] [LinearOrder α] [DecidableRel G.Adj] :
    Matrix α (Sym2 α) R :=
  .of fun v e => if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0

variable {R}

section Ring

variable [Ring R] [LinearOrder α] [DecidableRel G.Adj] {u v w : α} {e : Sym2 α}

theorem orientedIncMatrix_apply :
    G.orientedIncMatrix R v e
      = if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0 := rfl

theorem orientedIncMatrix_of_notMem_incidenceSet (h : e ∉ G.incidenceSet v) :
    G.orientedIncMatrix R v e = 0 := by
  rw [orientedIncMatrix_apply, if_neg h]

/-- On its incidence set the oriented entry squares to `1`, so the square of any entry is the
corresponding unoriented incidence entry. -/
theorem orientedIncMatrix_mul_self :
    G.orientedIncMatrix R v e * G.orientedIncMatrix R v e = G.incMatrix R v e := by
  rw [orientedIncMatrix_apply, incMatrix_apply']
  by_cases h : e ∈ G.incidenceSet v
  · rw [if_pos h, if_pos h]
    by_cases hs : v = e.sup <;> simp [hs]
  · simp [h]

/-- The two endpoints of an edge carry opposite signs: the product of the oriented entries of
`u ≠ w` at their common edge `s(u, w)` is `-1`. -/
theorem orientedIncMatrix_apply_mul_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) * G.orientedIncMatrix R w s(u, w) = -1 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp

/-- The two endpoints of an edge carry cancelling signs: the column of an edge sums to zero
over its two endpoints. -/
theorem orientedIncMatrix_apply_add_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) + G.orientedIncMatrix R w s(u, w) = 0 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp

/-- Distinct vertices see disjoint signed columns away from their common edge: the product of
oriented entries vanishes at every `e ≠ s(u, w)`. -/
theorem orientedIncMatrix_apply_mul_apply_of_ne (hne : u ≠ w) (he : e ≠ s(u, w)) :
    G.orientedIncMatrix R u e * G.orientedIncMatrix R w e = 0 := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hw : e ∈ G.incidenceSet w
    · exact absurd (G.incidenceSet_inter_incidenceSet_subset hne ⟨hu, hw⟩) he
    · rw [G.orientedIncMatrix_of_notMem_incidenceSet hw, mul_zero]
  · rw [G.orientedIncMatrix_of_notMem_incidenceSet hu, zero_mul]

end Ring

section Lap

variable [Ring R] [Fintype α] [LinearOrder α] [DecidableRel G.Adj]

/-- **Laplacian factorization.** The Gram matrix of the oriented incidence matrix is the graph
Laplacian: `N * Nᵀ = D - A`. (The unoriented incidence matrix gives `D + A` instead; the signs
are what make the Laplacian.) -/
theorem orientedIncMatrix_mul_transpose :
    G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R := by
  ext u w
  rw [mul_apply]
  simp_rw [transpose_apply]
  by_cases huw : u = w
  · subst huw
    simp_rw [G.orientedIncMatrix_mul_self]
    rw [sum_incMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, if_neg (G.irrefl), sub_zero]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huw, adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj u w
    · rw [if_pos hadj, Finset.sum_eq_single s(u, w)
        (fun e _ he => G.orientedIncMatrix_apply_mul_apply_of_ne huw he)
        (fun he => absurd (mem_univ _) he)]
      exact G.orientedIncMatrix_apply_mul_apply_of_adj hadj
    · rw [if_neg hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u, w) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hmem => hadj (G.mk'_mem_incidenceSet_left_iff.1 hmem)), zero_mul]
      · exact G.orientedIncMatrix_apply_mul_apply_of_ne huw he

end Lap

end SimpleGraph
end

section
/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# The reduced Laplacian and its Cauchy–Binet expansion

Deleting the row of a root vertex `v₀` from the oriented incidence matrix `N` of a simple graph gives
the reduced incidence matrix `N₀`, and `N₀ N₀ᵀ` is the reduced Laplacian `L₀` (the Laplacian with
the row and column of `v₀` removed). By the Cauchy–Binet formula, `det L₀` is the sum of the squares
of the maximal minors of `N₀`.

## Main definitions

* `SimpleGraph.reducedIncMatrix G R v₀`, `SimpleGraph.reducedLapMatrix G R v₀`.

## Main results

* `SimpleGraph.reducedLapMatrix_eq_mul_transpose`: `L₀ = N₀ N₀ᵀ`.
* `SimpleGraph.det_reducedLapMatrix_eq_sum_sq`: `det L₀ = ∑_S det(N₀[S])²` over the
  `(n - 1)`-subsets `S` of `Sym2 V`.
-/


open Finset Matrix Sym2

namespace SimpleGraph

/-- Linear order on unordered pairs, via the lexicographic order on `(inf, sup)`.  Scoped: this is
just the indexing device Cauchy–Binet needs, not a canonical structure. -/
scoped instance sym2LinearOrder {V : Type*} [LinearOrder V] : LinearOrder (Sym2 V) :=
  LinearOrder.lift' (fun e => toLex (e.inf, e.sup)) fun e₁ e₂ h =>
    Sym2.inf_eq_inf_and_sup_eq_sup.1 (by
      have := toLex.injective h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

/-- The reduced oriented incidence matrix: delete the row of the root `v₀`. -/
def reducedIncMatrix [Zero R] [One R] [Neg R] : Matrix {v // v ≠ v₀} (Sym2 V) R :=
  (G.orientedIncMatrix R).submatrix Subtype.val id

/-- The reduced Laplacian: delete row and column of the root `v₀`. -/
def reducedLapMatrix [AddGroupWithOne R] : Matrix {v // v ≠ v₀} {v // v ≠ v₀} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

variable {R}

/-- Lemma 1 restricted: the reduced Laplacian is the Gram matrix of the reduced oriented
incidence matrix. -/
theorem reducedLapMatrix_eq_mul_transpose [Ring R] :
    G.reducedLapMatrix R v₀ = G.reducedIncMatrix R v₀ * (G.reducedIncMatrix R v₀)ᵀ := by
  rw [reducedLapMatrix, ← orientedIncMatrix_mul_transpose,
    submatrix_mul _ _ _ id _ Function.bijective_id, reducedIncMatrix, transpose_submatrix]

/-- **Sum-of-squared-minors identity.** Cauchy–Binet applied to `L₀ = N₀ * N₀ᵀ`: the determinant
of the reduced Laplacian is the sum, over all `(card V − 1)`-subsets `S` of `Sym2 V`, of the
square of the maximal minor of `N₀` with columns `S`. -/
theorem det_reducedLapMatrix_eq_sum_sq [CommRing R] :
    (G.reducedLapMatrix R v₀).det
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v // v ≠ v₀}},
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 := by
  rw [reducedLapMatrix_eq_mul_transpose, Matrix.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sq]
  congr 1
  rw [← Matrix.det_transpose, transpose_submatrix, Matrix.transpose_transpose]

end SimpleGraph
end

section
/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Maximal minors of the reduced incidence matrix

For an `(n - 1)`-subset `S` of `Sym2 V`, the square of the maximal minor of the reduced incidence
matrix selected by `S` is `1` if the edges of `S` are edges of `G` and form a connected spanning
subgraph, and `0` otherwise. In the connected case the minor is made triangular by ordering the
vertices by distance to the root and matching each vertex with the edge to its parent, so the
minor is `±1`; otherwise a column is zero or the rows of a component away from the root sum to
zero.

## Main definitions

* `SimpleGraph.treeParent`, `SimpleGraph.parentEdge`: a parent of each non-root vertex, one step
  closer to the root, and the corresponding edge.

## Main results

* `SimpleGraph.det_minor_eq_zero_of_not_subset_edgeSet`,
  `SimpleGraph.det_minor_eq_zero_of_not_connected`: the vanishing cases.
* `SimpleGraph.sq_det_minor_eq_one_of_connected`: the connected case.
* `SimpleGraph.sq_det_minor_eq_ite`: the dichotomy.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {v₀ : V}

/-- Every non-root vertex of a connected graph has a neighbour strictly closer to the root:
the second vertex of a geodesic walk to the root. -/
theorem Connected.exists_adj_dist_succ (hconn : H.Connected) {u : V} (hu : u ≠ v₀) :
    ∃ w, H.Adj u w ∧ H.dist w v₀ + 1 = H.dist u v₀ := by
  obtain ⟨p, hp⟩ := (hconn u v₀).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · -- dist w v₀ + 1 ≤ dist u v₀ : the tail of a geodesic bounds dist w v₀
      have hq : H.dist w v₀ ≤ q.length := dist_le q
      have : q.length + 1 = H.dist u v₀ := by simpa using hp
      omega
    · -- dist u v₀ ≤ dist w v₀ + 1 : prepend the edge to a geodesic from w
      obtain ⟨r, hr⟩ := (hconn w v₀).exists_walk_length_eq_dist
      have := dist_le (Walk.cons h r)
      simpa [hr] using this

variable (hconn : H.Connected) (v₀)

/-- The parent of a non-root vertex: a fixed neighbour strictly closer to the root. -/
noncomputable def treeParent (u : {v : V // v ≠ v₀}) : V :=
  (hconn.exists_adj_dist_succ u.2).choose

theorem treeParent_adj (u : {v : V // v ≠ v₀}) : H.Adj ↑u (treeParent v₀ hconn u) :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.1

theorem treeParent_dist (u : {v : V // v ≠ v₀}) :
    H.dist (treeParent v₀ hconn u) v₀ + 1 = H.dist ↑u v₀ :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.2

/-- The parent edge of a non-root vertex. -/
noncomputable def parentEdge (u : {v : V // v ≠ v₀}) : Sym2 V :=
  s(↑u, treeParent v₀ hconn u)

theorem parentEdge_mem_edgeSet (u : {v : V // v ≠ v₀}) :
    parentEdge v₀ hconn u ∈ H.edgeSet := (treeParent_adj v₀ hconn u)

/-- Distance arithmetic kills the swap case: the parent-edge map is injective. -/
theorem parentEdge_injective : Function.Injective (parentEdge v₀ hconn) := by
  intro u u' h
  rw [parentEdge, parentEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext h₁
  · -- u = parent u' and parent u = u' force dist u = dist u + 2
    have d₁ := treeParent_dist v₀ hconn u
    have d₂ := treeParent_dist v₀ hconn u'
    rw [← h₁] at d₂
    rw [h₂] at d₁
    omega

/-- Membership of a vertex in a parent edge pins it down: the vertex itself, or the parent
(which is strictly closer to the root). -/
theorem eq_or_dist_lt_of_mem_parentEdge {x : V} {w : {v : V // v ≠ v₀}}
    (hx : x ∈ parentEdge v₀ hconn w) :
    x = ↑w ∨ H.dist x v₀ < H.dist ↑w v₀ := by
  rw [parentEdge, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · right
    have := treeParent_dist v₀ hconn w
    omega

/-!
## Part B — the degenerate cases: `det = 0`

(a) a non-edge in `S` gives a zero column; (b) if `fromEdgeSet S` is disconnected, the rows of a
component avoiding the root sum to zero.
-/

section PartB

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)

/-- **Case (a).** A `(card V − 1)`-subset containing a non-edge has a zero column in the reduced
incidence minor, so the minor is singular. -/
theorem det_minor_eq_zero_of_not_subset_edgeSet [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrix, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)

/-- **Case (b).** If the spanning subgraph on `S` is disconnected, some component misses the
root; its rows sum to zero, so the reduced incidence minor is singular. -/
theorem det_minor_eq_zero_of_not_connected [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hdis : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V)) with hH
  -- a vertex unreachable from the root
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ H.Reachable v₀ u₀ := by
    by_contra hall
    push Not at hall
    have : Nonempty V := ⟨v₀⟩
    exact hdis ⟨fun u v => (hall u).symm.trans (hall v)⟩
  have hu₀v₀ : u₀ ≠ v₀ := by rintro rfl; exact hu₀ (Reachable.refl u₀)
  -- the component indicator, on all of V
  set wt : V → R := fun v => if H.Reachable v u₀ then 1 else 0 with hwt
  have hwt_v₀ : wt v₀ = 0 := if_neg fun h => hu₀ h
  -- the full-vertex-sum of any S-edge column against wt vanishes
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix R v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [hH, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix R v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [hwt]
      by_cases h : H.Reachable a u₀
      · rw [if_pos h, if_pos (hHadj.symm.reachable.trans h)]
      · rw [if_neg h, if_neg fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  -- transport to a vecMul kernel vector of the minor
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀v₀⟩)) = (0 : R) := congrFun hzero (e ⟨u₀, hu₀v₀⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := if_pos (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrix]
    -- sum over the subtype = sum over V minus the (vanishing) root term
    calc ∑ i, wt ↑(e.symm i)
          * G.orientedIncMatrix R ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ≠ v₀}, wt ↑u
          * G.orientedIncMatrix R ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun i => rfl
      _ = ∑ v ∈ Finset.univ.erase v₀, wt v
          * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.erase v₀)
            (fun x => by simp [Finset.mem_erase])
            (fun v => wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))).symm
      _ = 0 := by
          have h2 : (∑ v ∈ Finset.univ.erase v₀,
                wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))
              + wt v₀ * G.orientedIncMatrix R v₀ (S.orderEmbOfFin hS j)
              = ∑ v, wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) :=
            Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀)
          rw [hwt_v₀, zero_mul, add_zero] at h2
          rw [h2]
          exact hsum

end PartB

/-!
## Part C — the connected case: `det² = 1`

Recolumn the minor by the parent-edge bijection and sort by the key `(dist · v₀, ·)`: the result
is upper-triangular with `±1` diagonal.  No acyclicity needed — connectivity plus the edge count
do all the work (and force `fromEdgeSet S` to be a spanning tree a posteriori).
-/

section PartC

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)

/-- **Case (c).** If `S` consists of `card V − 1` genuine edges spanning a connected graph, the
reduced incidence minor has determinant `±1`. -/
theorem sq_det_minor_eq_one_of_connected [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set k := Fintype.card {v : V // v ≠ v₀} with hk
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  set M := (G.reducedIncMatrix R v₀).submatrix e.symm (S.orderEmbOfFin hS) with hM
  -- parent edges live in S
  have hpe_mem : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ S := by
    intro u
    have h1 : (fromEdgeSet (↑S : Set (Sym2 V))).Adj ↑u (treeParent v₀ hconn u) :=
      treeParent_adj v₀ hconn u
    rw [fromEdgeSet_adj] at h1
    rw [parentEdge]
    exact Finset.mem_coe.1 h1.1
  -- parent edges are G-edges, incident to their vertex
  have hpe_inc : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ G.incidenceSet ↑u := by
    intro u
    exact ⟨hsub (hpe_mem u), by rw [parentEdge]; exact Sym2.mem_mk_left _ _⟩
  -- the sorting key
  set key : {v : V // v ≠ v₀} → ℕ ×ₗ V :=
    fun u => toLex ((fromEdgeSet (↑S : Set (Sym2 V))).dist ↑u v₀, ↑u) with hkey
  have hkey_inj : Function.Injective key := by
    intro u u' h
    have h2 := congrArg (Prod.snd ∘ ofLex) h
    exact Subtype.ext h2
  -- entry analysis: a nonzero entry against a parent edge forces equality or a key drop
  have hentry : ∀ u w : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : ↑u ∈ parentEdge v₀ hconn w := by
      by_contra hmem
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hinc => hmem hinc.2)
    rcases eq_or_dist_lt_of_mem_parentEdge v₀ hconn hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  -- squared diagonal entries are 1
  have hdiag : ∀ u : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  -- the parent-edge bijection onto S, as an equiv to Fin k
  have hbij : Function.Bijective
      (fun u : {v : V // v ≠ v₀} => (⟨parentEdge v₀ hconn u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => parentEdge_injective v₀ hconn (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ≠ v₀} ≃ Fin k :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm with hce
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge v₀ hconn u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [hce]
  -- the recolumned matrix is M reindexed by (e, ce)
  set T : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
    Matrix.of fun u w => G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) with hT
  have hTM : T = M.submatrix e ce := by
    ext u w
    rw [hT, hM]
    simp only [Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrix, hce_apply]
    rfl
  -- det T = ± det M, so the squares agree
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  -- sort the index by the key: an equiv Fin k ≃ {v ≠ v₀} along which the key is strictly mono
  have hkeycard : (Finset.univ.image key).card = k := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ≠ v₀} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin k ≃ {v : V // v ≠ v₀} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm with hσ
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    have h3 : (⟨key (σ i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ :
        {x // x ∈ Finset.univ.image key})
        = (Finset.univ.image key).orderIsoOfFin hkeycard i := by
      rw [hσ]
      exact (Equiv.ofBijective _ hbij2).apply_symm_apply _
    exact Subtype.ext_iff.1 h3
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    show key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  -- triangularity of the sorted matrix
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  -- assemble
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

end PartC

/-!
## Lemma 3 — the dichotomy, packaged for Lemma 4
-/

section Dichotomy

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

open scoped Classical in
/-- **The spanning-tree minor dichotomy.**  The squared maximal minor of the reduced oriented
incidence matrix is `1` when `S` spans a connected subgraph of genuine edges (with
`card V − 1` of them, a spanning tree), and `0` otherwise. -/
theorem sq_det_minor_eq_ite [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀}) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if ↑S ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).Connected then 1 else 0 := by
  classical
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected
    · rw [if_pos ⟨hsub, hconn⟩]
      exact sq_det_minor_eq_one_of_connected R G v₀ S hS hsub hconn
    · rw [if_neg fun h => hconn h.2,
        det_minor_eq_zero_of_not_connected R G v₀ S hS hsub hconn]
      ring
  · rw [if_neg fun h => hsub h.1,
      det_minor_eq_zero_of_not_subset_edgeSet R G v₀ S hS hsub]
    ring

end Dichotomy

end SimpleGraph
end

section
/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Kirchhoff's matrix-tree theorem

The determinant of the reduced Laplacian of a finite simple graph, over any integral domain, is the
number of its spanning trees. The Cauchy–Binet expansion writes the determinant as a sum of squared
maximal minors of the reduced incidence matrix, and each squared minor is `1` exactly when its
`n - 1` edges form a spanning tree.

## Main results

* `SimpleGraph.connected_fromEdgeSet_iff_isTree`: `n - 1` edges span a connected graph iff they
  form a tree.
* `SimpleGraph.det_reducedLapMatrix_eq_card_spanningTrees`: `det L₀ = #spanning trees`.

## References

* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. 148 (1847) 497–508.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 6.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

/-- Deleting one vertex drops the cardinality by exactly one. -/
theorem card_ne_root_add_one : Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {v : V // v ≠ v₀}
      = Fintype.card V - Fintype.card {v : V // v = v₀} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  omega

omit [DecidableRel G.Adj] in
/-- For a `(card V − 1)`-set of genuine edges, the spanning subgraph is connected iff it is a
tree: the edge count is exactly the tree count, so acyclicity is free. -/
theorem connected_fromEdgeSet_iff_isTree (S : Finset (Sym2 V))
    (hS : S.card = Fintype.card {v : V // v ≠ v₀}) (hsub : ↑S ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).Connected ↔ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  constructor
  · intro hconn
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
        G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
    have hcard_edge : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_fromEdgeSet, hno_diag, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_edge, hS, Nat.card_eq_fintype_card]
    exact card_ne_root_add_one v₀
  · exact fun h => h.connected

open scoped Classical in
/-- **Kirchhoff's matrix-tree theorem.**  Over any integral domain, the determinant of the
reduced Laplacian of `G` (delete the row and column of any root `v₀`) equals the number of
spanning trees of `G`, counted as the `(card V − 1)`-subsets of `Sym2 V` consisting of edges of
`G` that span a tree. -/
theorem det_reducedLapMatrix_eq_card_spanningTrees [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det
      = ((Finset.univ.filter
          (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
            ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree)).card : R) := by
  rw [det_reducedLapMatrix_eq_sum_sq]
  calc ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
          if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
            then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq_det_minor_eq_ite R G v₀ S.1 S.2]
        refine if_congr (and_congr_right fun hsub => ?_) rfl rfl
        exact connected_fromEdgeSet_iff_isTree G v₀ S.1 S.2 hsub
    _ = _ := by
        rw [Finset.sum_boole]

end SimpleGraph
end


/-!
The matrix-tree proof used here is Carles Marín's Apache-2.0 formalization,
revision ee3696e88891b9732c01ed01017d573fc9c4eced of karlesmarin/formalizations,
ported to the pinned toolchain in KirchhoffPinned. This file identifies its
edge-set count with the subgraph count in the registered problem.
-/

open Finset Matrix OMA.S_mo_506164
open scoped Classical

namespace SpanningTreeFormulas

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (root : V)

omit [Fintype V] [LinearOrder V] in
private theorem recovered_edges (s : Finset (Sym2 V)) (h : (s : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).edgeSet = s := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hd =>
    G.not_isDiag_of_mem_edgeSet (h he) hd)

private abbrev EdgeChoice :=
  {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ root}}

private abbrev ChosenTree :=
  {s : EdgeChoice root // (s.1 : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 V))).IsTree}

private noncomputable def treeChoicesEquiv :
    ChosenTree G root ≃ {T : SimpleGraph V // T ≤ G ∧ T.IsTree} where
  toFun s := ⟨SimpleGraph.fromEdgeSet (s.val.val : Set (Sym2 V)),
    SimpleGraph.edgeSet_subset_edgeSet.mp
      (by rw [recovered_edges G _ s.property.1]; exact s.property.1), s.property.2⟩
  invFun t :=
    ⟨⟨t.val.edgeFinset, by
        have ht := t.property.2.card_edgeFinset
        have hr := SimpleGraph.card_ne_root_add_one root
        omega⟩,
      by rw [SimpleGraph.coe_edgeFinset]; exact SimpleGraph.edgeSet_subset_edgeSet.mpr t.property.1,
      by simpa using t.property.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.coe_injective
    simp only [Subtype.coe_mk, SimpleGraph.coe_edgeFinset]
    exact recovered_edges G _ s.property.1
  right_inv t := by
    apply Subtype.ext
    simp

/-- Every principal cofactor of the graph Laplacian counts exactly the spanning
trees in MO-506164, for any finite vertex set with a chosen order and root. -/
theorem laplacian_cofactor_eq_treeCount (R : Type*) [CommRing R] [IsDomain R]
    [DecidableRel G.Adj] :
    ((G.lapMatrix R).submatrix (Subtype.val : {v : V // v ≠ root} → V) Subtype.val).det =
      (treeCount G : R) := by
  classical
  change (G.reducedLapMatrix R root).det = _
  rw [SimpleGraph.det_reducedLapMatrix_eq_card_spanningTrees]
  apply congrArg (Nat.cast : ℕ → R)
  change _ = Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}
  rw [← Nat.card_congr (treeChoicesEquiv G root), Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

/-- A principal minor supported on all but one vertex counts spanning trees. -/
theorem laplacian_minor_eq_treeCount (R : Type*) [CommRing R] [IsDomain R]
    [DecidableRel G.Adj] [Nonempty V] (s : Finset V)
    (hs : s.card = Fintype.card V - 1) :
    ((G.lapMatrix R).submatrix (Subtype.val : s → V) Subtype.val).det =
      (treeCount G : R) := by
  classical
  have hp : 0 < Fintype.card V := Fintype.card_pos
  have hc : sᶜ.card = 1 := by rw [Finset.card_compl, hs]; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  have hm (v : V) : v ∈ s ↔ v ≠ r := by
    have hh : v ∉ s ↔ v = r := by
      simpa only [Finset.mem_compl, Finset.mem_singleton] using
        (show v ∈ sᶜ ↔ v ∈ ({r} : Finset V) by rw [hr])
    tauto
  let e : s ≃ {v : V // v ≠ r} :=
    { toFun := fun v => ⟨v.val, (hm _).mp v.property⟩
      invFun := fun v => ⟨v.val, (hm _).mpr v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A : Matrix {v : V // v ≠ r} {v : V // v ≠ r} R :=
    (G.lapMatrix R).submatrix Subtype.val Subtype.val
  calc
    _ = (A.submatrix e e).det := rfl
    _ = A.det := Matrix.det_submatrix_equiv_self e A
    _ = _ := laplacian_cofactor_eq_treeCount G r R

/-- The linear coefficient of the Laplacian characteristic polynomial is the
signed number of vertices times the official tree count. This is the common
counting step for all three graph families, including disconnected graphs. -/
theorem laplacian_charpoly_coeff_one (R : Type*) [CommRing R] [IsDomain R]
    [DecidableRel G.Adj] [Nonempty V] :
    (G.lapMatrix R).charpoly.coeff 1 =
      (-1 : R) ^ (Fintype.card V - 1) * ((Fintype.card V : ℕ) : R) * (treeCount G : R) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hindex : Fintype.card V - (n - 1) = 1 := by change n - (n - 1) = 1; omega
  have hcoeff := Matrix.charpoly_coeff_eq_sum_minors (G.lapMatrix R) (n - 1)
    (show n - 1 ≤ n by omega)
  rw [hindex] at hcoeff
  rw [hcoeff]
  have hcount : (Finset.univ.powersetCard (n - 1) : Finset (Finset V)).card = n := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    change n.choose (n - 1) = n
    rw [Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V).powersetCard (n - 1))
    rfl (fun s hs => laplacian_minor_eq_treeCount G R s (Finset.mem_powersetCard.mp hs).2)
  rw [hsum, Finset.sum_const, hcount, nsmul_eq_mul, mul_assoc]

end SpanningTreeFormulas

namespace SpanningTreeFormulas

set_option maxHeartbeats 1600000 in
/-- Using the negative Laplacian removes the sign from the linear coefficient. -/
private theorem neg_laplacian_charpoly_coeff_one_ordered {V : Type*} [Fintype V]
    [LinearOrder V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-(G.lapMatrix ℝ)).charpoly.coeff 1 =
      (Fintype.card V : ℝ) * (treeCount G : ℝ) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hindex : Fintype.card V - (n - 1) = 1 := by change n - (n - 1) = 1; omega
  have hcoeff := Matrix.charpoly_coeff_eq_sum_minors (-(G.lapMatrix ℝ)) (n - 1)
    (show n - 1 ≤ n by omega)
  rw [hindex] at hcoeff
  have hminor (s : Finset V) (hs : s ∈ (Finset.univ : Finset V).powersetCard (n - 1)) :
      (((-(G.lapMatrix ℝ)).submatrix (Subtype.val : s → V) Subtype.val).det) =
        (-1 : ℝ) ^ (n - 1) * (treeCount G : ℝ) := by
    have hcard := (Finset.mem_powersetCard.mp hs).2
    change (-( (G.lapMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V))).det = _
    rw [Matrix.det_neg, Fintype.card_coe, hcard,
      laplacian_minor_eq_treeCount G ℝ s hcard]
  have hcount : (Finset.univ.powersetCard (n - 1) : Finset (Finset V)).card = n := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    change n.choose (n - 1) = n
    rw [Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
  have hsum := Finset.sum_congr rfl hminor
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← mul_pow]; simp
  calc
    _ = _ := hcoeff
    _ = (-1 : ℝ) ^ (n - 1) * ((n : ℝ) * ((-1 : ℝ) ^ (n - 1) * (treeCount G : ℝ))) := by
      rw [hsum, Finset.sum_const, hcount, nsmul_eq_mul]
    _ = _ := by change _ = (n : ℝ) * _; linear_combination (n : ℝ) * (treeCount G : ℝ) * hsign

/-- The final coefficient identity is independent of any vertex ordering. -/
theorem neg_laplacian_charpoly_coeff_one {V : Type*} [Fintype V] [d : DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-(G.lapMatrix ℝ)).charpoly.coeff 1 =
      (Fintype.card V : ℝ) * (treeCount G : ℝ) := by
  let ord : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  have he : d = ord.toDecidableEq := Subsingleton.elim _ _
  cases he
  exact neg_laplacian_charpoly_coeff_one_ordered G

end SpanningTreeFormulas

theorem OMA.solution : OMA.R_mo_506164_R1.H1 := by
  intro V instFin instEq instNonempty G instAdj
  exact SpanningTreeFormulas.neg_laplacian_charpoly_coeff_one G
