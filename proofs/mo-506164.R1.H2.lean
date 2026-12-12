import OMAReductions.R_mo_506164_R1

-- Credit: @Takagi-Keen

/-
The adjacent-transposition presentation below adapts the Tau Ceti project,
revision b092bfbfd1db, https://github.com/TauCetiProject/TauCeti.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors.
Modified for Lean 4.33.1. Local notation is expanded, only the needed portions
are included, and surjectivity uses Mathlib's adjacent-transposition generation.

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
-- From TauCeti.GroupTheory.Coxeter.Basic
section
namespace TauCeti

variable {B N : Type*} [Monoid N]

theorem prod_map_alternatingWord (f : B → N) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod
      = (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;>
      simp [parity_simps, ← pow_succ', ← mul_assoc, add_assoc, Nat.mul_add_div]

theorem prod_map_alternatingWord_two (f : B → N) (i i' : B) :
    ((CoxeterSystem.alternatingWord i i' 2).map f).prod = f i * f i' := by
  simp [prod_map_alternatingWord]

theorem prod_map_alternatingWord_three (f : B → N) (i i' : B) :
    ((CoxeterSystem.alternatingWord i i' 3).map f).prod = f i' * f i * f i' := by
  simp [prod_map_alternatingWord, Nat.even_iff, mul_assoc]

theorem prod_map_alternatingWord_eq_mul_pow {G : Type*} [Group G] (f : B → G) {i i' : B}
    (hi : f i * f i = 1) (hi' : f i' * f i' = 1) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod =
      ((CoxeterSystem.alternatingWord i' i m).map f).prod * (f i * f i') ^ m := by
  induction m generalizing i i' with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    
    have hsemi : SemiconjBy (f i') ((f i * f i') ^ m) ((f i' * f i) ^ m) :=
      SemiconjBy.pow_right (by simp only [SemiconjBy, mul_assoc]) m
    have hcancel (y : G) : f i * (f i * y) = y := by rw [← mul_assoc, hi, one_mul]
    simp only [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, ih hi' hi, pow_succ', mul_assoc,
      hcancel, hsemi.eq]

theorem pow_eq_one_of_prod_map_alternatingWord_eq {G : Type*} [Group G] (f : B → G)
    {i j : B} (hi : f i * f i = 1) (hj : f j * f j = 1) (m : ℕ)
    (h : ((CoxeterSystem.alternatingWord i j m).map f).prod =
      ((CoxeterSystem.alternatingWord j i m).map f).prod) :
    (f i * f j) ^ m = 1 := by
  rwa [prod_map_alternatingWord_eq_mul_pow f hi hj, mul_eq_left] at h

theorem reverse_alternatingWord (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' m).reverse
      = if Even m then CoxeterSystem.alternatingWord i' i m
        else CoxeterSystem.alternatingWord i i' m := by
  induction m generalizing i i' with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    conv_lhs => rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      List.reverse_append, ih]
    by_cases hm : Even m <;> simp [hm, CoxeterSystem.alternatingWord_succ', parity_simps]

end TauCeti

namespace CoxeterMatrix

variable {B G : Type*} (M : CoxeterMatrix B)

private theorem isLiftable_of_braidWord [Group G] {f : B → G} (hsq : ∀ i, f i * f i = 1)
    (hbraid : ∀ i i', ((CoxeterSystem.braidWord M i i').map f).prod =
      ((CoxeterSystem.braidWord M i' i).map f).prod) :
    M.IsLiftable f := by
  intro i i'
  have h := hbraid i i'
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric i' i,
    TauCeti.prod_map_alternatingWord, TauCeti.prod_map_alternatingWord] at h
  
  have hinv : f i' * f i = (f i * f i')⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hsq i), inv_eq_of_mul_eq_one_right (hsq i')]
  rw [hinv, inv_pow] at h
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (M i i')
  · 
    have hk2 : 2 * k / 2 = k := by omega
    simp only [hk, even_two_mul, ite_true, one_mul, hk2] at h
    rw [hk, pow_mul', pow_two, mul_eq_one_iff_eq_inv]
    exact h
  · 
    have hk2 : (2 * k + 1) / 2 = k := by omega
    have hodd : ¬ Even (2 * k + 1) := by simp [parity_simps]
    simp only [hk, hodd, ite_false, hk2] at h
    calc (f i * f i') ^ M i i' = f i * (f i' * (f i * f i') ^ k) * (f i * f i') ^ k := by
          rw [hk, pow_succ', two_mul, pow_add]
          simp only [mul_assoc]
      _ = 1 := by rw [h, ← mul_assoc (f i), hsq i, one_mul, inv_mul_cancel]

theorem isLiftable_iff [Monoid G] {f : B → G} :
    M.IsLiftable f ↔ (∀ i, f i * f i = 1) ∧
      ∀ i i', ((CoxeterSystem.braidWord M i i').map f).prod =
        ((CoxeterSystem.braidWord M i' i).map f).prod := by
  constructor
  · intro hf
    refine ⟨fun i ↦ by simpa [M.diagonal] using hf i i, fun i i' ↦ ?_⟩
    have h := congrArg (M.toCoxeterSystem.lift ⟨f, hf⟩)
      (M.toCoxeterSystem.wordProd_braidWord_eq i i')
    simpa only [CoxeterSystem.wordProd, map_list_prod, List.map_map, Function.comp_def,
      CoxeterSystem.lift_apply_simple] using h
  · 
    rintro ⟨hsq, hbraid⟩ i i'
    let u : B → Gˣ := fun i ↦ ⟨f i, f i, hsq i, hsq i⟩
    have hu : ∀ l : List B, (((l.map u).prod : Gˣ) : G) = (l.map f).prod := fun l ↦ by
      rw [← Units.coeHom_apply, map_list_prod, List.map_map]
      simp [u, Function.comp_def]
    have h := isLiftable_of_braidWord M (f := u) (fun i ↦ Units.ext (hsq i))
      (fun i i' ↦ Units.ext (by rw [hu, hu, hbraid])) i i'
    simpa [u] using congrArg Units.val h

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

protected def castMatrix {M' : CoxeterMatrix B} (h : M = M') : CoxeterSystem M' W :=
  h ▸ cs

@[simp]
theorem castMatrix_simple {M' : CoxeterMatrix B} (h : M = M') (i : B) :
    (cs.castMatrix h).simple i = cs.simple i := by
  subst h
  rfl

@[simp]
theorem wordProd_castMatrix {M' : CoxeterMatrix B} (h : M = M') (ω : List B) :
    (cs.castMatrix h).wordProd ω = cs.wordProd ω := by
  subst h
  rfl

include cs in

theorem subsingleton_of_isEmpty [IsEmpty B] : Subsingleton W :=
  cs.wordProd_surjective.subsingleton

theorem commute_simple_of_eq_two {i i' : B} (h : M i i' = 2) :
    Commute (cs.simple i) (cs.simple i') := by
  simpa [h, pow_two, ← eq_inv_iff_mul_eq_one, commute_iff_eq] using cs.simple_mul_simple_pow i i'

theorem isConj_wordProd_append_comm (l₁ l₂ : List B) :
    IsConj (cs.wordProd (l₁ ++ l₂)) (cs.wordProd (l₂ ++ l₁)) := by
  rw [wordProd_append, wordProd_append]
  exact isConj_iff.mpr ⟨(cs.wordProd l₁)⁻¹, by simp⟩

section ParabolicHom

variable {B' W' : Type*} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
  {f : B → B'}

def parabolicHom (hf : ∀ i j, M i j = M' (f i) (f j)) : W →* W' :=
  cs.lift ⟨fun i ↦ cs'.simple (f i), fun i j ↦ by rw [hf]; exact cs'.simple_mul_simple_pow _ _⟩

variable {cs'} (hf : ∀ i j, M i j = M' (f i) (f j))

@[simp]
theorem parabolicHom_simple (i : B) : cs.parabolicHom cs' hf (cs.simple i) = cs'.simple (f i) :=
  cs.lift_apply_simple _ i

@[simp]
theorem parabolicHom_wordProd (ω : List B) :
    cs.parabolicHom cs' hf (cs.wordProd ω) = cs'.wordProd (ω.map f) := by
  induction ω with
  | nil => simp
  | cons i ω ih => simp [wordProd_cons, ih]

@[simp]
theorem parabolicHom_id (hid : ∀ i j, M i j = M (id i) (id j)) :
    cs.parabolicHom cs hid = MonoidHom.id W :=
  cs.ext_simple fun i ↦ parabolicHom_simple cs hid i

theorem parabolicHom_comp {B'' W'' : Type*} [Group W''] {M'' : CoxeterMatrix B''}
    {cs'' : CoxeterSystem M'' W''} {g : B' → B''} (hg : ∀ i j, M' i j = M'' (g i) (g j))
    (hgf : ∀ i j, M i j = M'' ((g ∘ f) i) ((g ∘ f) j)) :
    (cs'.parabolicHom cs'' hg).comp (cs.parabolicHom cs' hf) = cs.parabolicHom cs'' hgf :=
  cs.ext_simple fun i ↦ by simp

@[simp]
theorem parabolicHom_reindex (e : B ≃ B') (he : ∀ i j, M i j = M.reindex e (e i) (e j)) :
    cs.parabolicHom (cs.reindex e) he = MonoidHom.id W :=
  cs.ext_simple fun i ↦ by simp

@[simp]
theorem _root_.CoxeterMatrix.toCoxeterSystem_parabolicHom_reindex (M : CoxeterMatrix B)
    (e : B ≃ B') (he : ∀ i j, M i j = M.reindex e (e i) (e j)) :
    M.toCoxeterSystem.parabolicHom (M.reindex e).toCoxeterSystem he =
      (M.reindexGroupEquiv e).symm.toMonoidHom :=
  M.toCoxeterSystem.ext_simple fun i ↦ by
    rw [parabolicHom_simple]
    simp [CoxeterMatrix.reindexGroupEquiv_symm_apply_simple]

end ParabolicHom

end CoxeterSystem
end

-- From TauCeti.GroupTheory.Coxeter.StrongExchange
section
namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

section Reduced

variable {cs}

theorem IsReduced.isChain_ne {ω : List B} (hω : cs.IsReduced ω) : ω.IsChain (· ≠ ·) := by
  revert hω
  induction ω with
  | nil => intro _; simp
  | cons a ρ ih =>
      cases ρ with
      | nil => intro _; simp
      | cons b τ =>
          intro hω
          have hρ : cs.IsReduced (b :: τ) := by simpa using hω.drop 1
          refine List.isChain_cons_cons.mpr ⟨?_, ih hρ⟩
          rintro rfl
          have hprod : (cs.wordProd (a :: a :: τ)) = (cs.wordProd τ) := by
            rw [cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          have hle := cs.length_wordProd_le τ
          have heq := hω.eq
          rw [hprod] at heq
          simp only [List.length_cons] at heq
          omega

theorem IsReduced.isLeftDescent_wordProd_cons {a : B} {ω : List B} (hω : cs.IsReduced (a :: ω)) :
    cs.IsLeftDescent ((cs.wordProd (a :: ω))) a := by
  have hω' : cs.IsReduced ω := by simpa using hω.drop 1
  rw [cs.isLeftDescent_iff, cs.wordProd_cons, cs.simple_mul_simple_cancel_left, hω'.eq,
    ← cs.wordProd_cons, hω.eq, List.length_cons]

end Reduced

theorem isReduced_cons_of_isLeftDescent {i : B} {w : W} (hd : cs.IsLeftDescent w i) {ω : List B}
    (hω : cs.IsReduced ω) (hprod : (cs.wordProd ω) = cs.simple i * w) : cs.IsReduced (i :: ω) := by
  have hw : (cs.wordProd (i :: ω)) = w := by
    rw [cs.wordProd_cons, hprod, cs.simple_mul_simple_cancel_left]
  have hlen : (cs.length (cs.simple i * w)) + 1 = (cs.length w) := cs.isLeftDescent_iff.mp hd
  rw [IsReduced, hw, List.length_cons, ← hω.eq, hprod, hlen]

theorem isReduced_cons_of_not_isLeftDescent {i : B} {w : W} (hd : ¬cs.IsLeftDescent w i)
    {ω : List B} (hω : cs.IsReduced ω) (hprod : (cs.wordProd ω) = w) : cs.IsReduced (i :: ω) := by
  rw [IsReduced, cs.wordProd_cons, hprod, List.length_cons, ← hω.eq, hprod]
  exact cs.not_isLeftDescent_iff.mp hd

private theorem simple_conj_conj (i : B) (w : W) :
    cs.simple i * (cs.simple i * w * cs.simple i) * cs.simple i = w := by
  rw [mul_assoc (cs.simple i) w, cs.simple_mul_simple_cancel_left,
    cs.simple_mul_simple_cancel_right]

private theorem simple_conj_eq_simple_iff (i : B) (w : W) :
    cs.simple i * w * cs.simple i = cs.simple i ↔ w = cs.simple i := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ cs.simple i * x * cs.simple i) h
    simpa [simple_conj_conj cs i w, cs.simple_mul_simple_self i] using h'
  · rintro rfl
    rw [cs.simple_mul_simple_self, one_mul]

private theorem leftInvSeq_alternatingWord_two_mul (i i' : B) {m : ℕ}
    (hm : (cs.simple i * cs.simple i') ^ m = 1) :
    (cs.leftInvSeq (CoxeterSystem.alternatingWord i' i (2 * m)))
      = ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k)
        ++ ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k) := by
  have hlen : ((cs.leftInvSeq (CoxeterSystem.alternatingWord i' i (2 * m)))).length = 2 * m := by
    rw [cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
  have hentry : ∀ n : ℕ, (cs.wordProd (CoxeterSystem.alternatingWord i i' (2 * n + 1)))
      = cs.simple i' * (cs.simple i * cs.simple i') ^ n := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp [hodd, hdiv]
  refine List.ext_getElem (by rw [hlen]; simp; omega) fun k h₁ h₂ ↦ ?_
  rw [hlen] at h₁
  rw [cs.getElem_leftInvSeq_alternatingWord i' i m k h₁, hentry k]
  rcases lt_or_ge k m with hk | hk
  · rw [List.getElem_append_left (by simpa using hk)]
    simp
  · have hk' : k = (k - m) + m := by omega
    have hpow : (cs.simple i * cs.simple i') ^ (k - m) = (cs.simple i * cs.simple i') ^ k := by
      conv_rhs => rw [hk']
      rw [pow_add, hm, mul_one]
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hpow]

section Cocycle

variable [DecidableEq W]

private def reflectionSwapFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

private theorem reflectionSwapFun_involutive (i : B) :
    Function.Involutive (reflectionSwapFun cs i) := by
  rintro ⟨w, e⟩
  have hz : ∀ e x : ZMod 2, e + x + x = e := by decide
  simp only [reflectionSwapFun, simple_conj_eq_simple_iff cs i w, simple_conj_conj cs i w,
    Prod.mk.injEq, true_and]
  exact hz _ _

private def reflectionSwap (i : B) : Equiv.Perm (W × ZMod 2) :=
  (reflectionSwapFun_involutive cs i).toPerm _

private theorem reflectionSwap_apply (i : B) (p : W × ZMod 2) :
    reflectionSwap cs i p
      = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := (rfl)

private theorem prod_map_reflectionSwap_apply (ω : List B) (w : W) (e : ZMod 2) :
    (ω.map (reflectionSwap cs)).prod (w, e)
      = ((cs.wordProd ω) * w * ((cs.wordProd ω))⁻¹, e + ((((cs.rightInvSeq ω)).count w : ℕ) : ZMod 2)) := by
  induction ω generalizing w e with
  | nil => simp
  | cons i ω ih =>
    
    have hris : (cs.rightInvSeq (i :: ω)) = (((cs.wordProd ω))⁻¹ * cs.simple i * (cs.wordProd ω)) :: (cs.rightInvSeq ω) := by
      simp [CoxeterSystem.rightInvSeq]
    have hiff : ((cs.wordProd ω) * w * ((cs.wordProd ω))⁻¹ = cs.simple i) ↔ (((cs.wordProd ω))⁻¹ * cs.simple i * (cs.wordProd ω) = w) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      group
    · simp only [List.count_cons, beq_iff_eq, Nat.cast_add,
        apply_ite ((↑) : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero, hiff]
      ring

private theorem isLiftable_reflectionSwap : M.IsLiftable (reflectionSwap cs) := by
  intro i i'
  have hm : (cs.simple i * cs.simple i') ^ M i i' = 1 := cs.simple_mul_simple_pow i i'
  have hprod : ((CoxeterSystem.alternatingWord i i' (2 * M i i')).map
      (reflectionSwap cs)).prod = (reflectionSwap cs i * reflectionSwap cs i') ^ M i i' := by
    simp [TauCeti.prod_map_alternatingWord]
  have hword : (cs.wordProd (CoxeterSystem.alternatingWord i i' (2 * M i i'))) = 1 := by
    rw [CoxeterSystem.wordProd]
    simp [TauCeti.prod_map_alternatingWord, hm]
  have hseq : (cs.rightInvSeq (CoxeterSystem.alternatingWord i i' (2 * M i i')))
      = ((cs.leftInvSeq (CoxeterSystem.alternatingWord i' i (2 * M i i')))).reverse := by
    rw [← cs.rightInvSeq_reverse, TauCeti.reverse_alternatingWord, if_pos (even_two_mul _)]
  refine Equiv.ext fun p ↦ ?_
  obtain ⟨w, e⟩ := p
  rw [← hprod, prod_map_reflectionSwap_apply, hword, hseq, List.count_reverse,
    leftInvSeq_alternatingWord_two_mul cs i i' hm, List.count_append, Nat.cast_add,
    CharTwo.add_self_eq_zero]
  simp

private noncomputable def reflectionSwapHom : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨reflectionSwap cs, isLiftable_reflectionSwap cs⟩

private noncomputable def reflectionParity (v t : W) : ZMod 2 :=
  (reflectionSwapHom cs v (t, 0)).2

private theorem reflectionSwapHom_wordProd (ω : List B) :
    reflectionSwapHom cs ((cs.wordProd ω)) = (ω.map (reflectionSwap cs)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ cs.lift_apply_simple _ i)

private theorem reflectionParity_wordProd (ω : List B) (t : W) :
    reflectionParity cs ((cs.wordProd ω)) t = ((((cs.rightInvSeq ω)).count t : ℕ) : ZMod 2) := by
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

private theorem reflectionSwapHom_apply (v : W) (p : W × ZMod 2) :
    reflectionSwapHom cs v p = (v * p.1 * v⁻¹, p.2 + reflectionParity cs v p.1) := by
  obtain ⟨w, e⟩ := p
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced v
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

private theorem reflectionParity_one (t : W) : reflectionParity cs 1 t = 0 := by
  simp [reflectionParity]

private theorem reflectionParity_mul (u v t : W) :
    reflectionParity cs (u * v) t
      = reflectionParity cs u (v * t * v⁻¹) + reflectionParity cs v t := by
  have h : reflectionSwapHom cs (u * v) (t, 0)
      = reflectionSwapHom cs u (reflectionSwapHom cs v (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h
  rw [reflectionSwapHom_apply cs (u * v) (t, 0), reflectionSwapHom_apply cs v (t, 0),
    reflectionSwapHom_apply cs u] at h2
  simpa [add_comm] using h2

private theorem reflectionParity_inv (v t : W) :
    reflectionParity cs v⁻¹ (v * t * v⁻¹) = reflectionParity cs v t := by
  have h : reflectionParity cs (v⁻¹ * v) t = 0 := by rw [inv_mul_cancel, reflectionParity_one]
  rw [reflectionParity_mul] at h
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h

private theorem reflectionParity_simple_self (i : B) :
    reflectionParity cs (cs.simple i) (cs.simple i) = 1 := by
  rw [reflectionParity, reflectionSwapHom, cs.lift_apply_simple, reflectionSwap_apply]
  simp

private theorem reflectionParity_self_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionParity cs t t = 1 := by
  obtain ⟨v, i, rfl⟩ := ht
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by group
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by group
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by group
  have key1 := reflectionParity_mul cs v (cs.simple i * v⁻¹) (v * cs.simple i * v⁻¹)
  rw [hsplit, hconj] at key1
  have key2 := reflectionParity_mul cs (cs.simple i) v⁻¹ (v * cs.simple i * v⁻¹)
  rw [hconj', reflectionParity_simple_self, reflectionParity_inv] at key2
  rw [key1, key2]
  generalize reflectionParity cs v (cs.simple i) = x
  revert x
  decide

private theorem isRightInversion_of_reflectionParity {v t : W}
    (h : reflectionParity cs v t = 1) : cs.IsRightInversion v t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  rw [reflectionParity_wordProd] at h
  refine cs.isRightInversion_of_mem_rightInvSeq hω ?_
  by_contra hmem
  rw [List.count_eq_zero.mpr hmem, Nat.cast_zero] at h
  exact zero_ne_one h

private theorem reflectionParity_of_isRightInversion {v t : W}
    (h : cs.IsRightInversion v t) : reflectionParity cs v t = 1 := by
  by_contra hne
  have h0 : reflectionParity cs v t = 0 := by
    revert hne
    generalize reflectionParity cs v t = x
    revert x
    decide
  have he : t * t * t⁻¹ = t := by rw [h.1.mul_self, one_mul, h.1.inv]
  have hvt : reflectionParity cs (v * t) t = 1 := by
    rw [reflectionParity_mul, he, h0, reflectionParity_self_of_isReflection cs h.1, zero_add]
  exact h.1.not_isRightInversion_mul_left_iff.mpr h (isRightInversion_of_reflectionParity cs hvt)

end Cocycle

theorem mem_rightInvSeq_of_isRightInversion (ω : List B) {t : W}
    (ht : cs.IsRightInversion ((cs.wordProd ω)) t) : t ∈ (cs.rightInvSeq ω) := by
  classical
  by_contra hmem
  have hp := reflectionParity_of_isRightInversion cs ht
  rw [reflectionParity_wordProd, List.count_eq_zero.mpr hmem, Nat.cast_zero] at hp
  exact zero_ne_one hp

theorem mem_leftInvSeq_of_isLeftInversion (ω : List B) {t : W}
    (ht : cs.IsLeftInversion ((cs.wordProd ω)) t) : t ∈ (cs.leftInvSeq ω) := by
  rw [← List.mem_reverse, ← cs.rightInvSeq_reverse]
  refine mem_rightInvSeq_of_isRightInversion cs _ ?_
  rwa [cs.wordProd_reverse, CoxeterSystem.isRightInversion_inv_iff]

@[simp]
theorem mem_rightInvSeq_iff_isRightInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ (cs.rightInvSeq ω) ↔ cs.IsRightInversion ((cs.wordProd ω)) t :=
  ⟨cs.isRightInversion_of_mem_rightInvSeq hω, mem_rightInvSeq_of_isRightInversion cs ω⟩

@[simp]
theorem mem_leftInvSeq_iff_isLeftInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ (cs.leftInvSeq ω) ↔ cs.IsLeftInversion ((cs.wordProd ω)) t :=
  ⟨cs.isLeftInversion_of_mem_leftInvSeq hω, mem_leftInvSeq_of_isLeftInversion cs ω⟩

theorem strongExchange {ω : List B} {t : W} (ht : cs.IsLeftInversion ((cs.wordProd ω)) t) :
    ∃ j < ω.length, t * (cs.wordProd ω) = (cs.wordProd (ω.eraseIdx j)) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_leftInvSeq_of_isLeftInversion cs ω ht)
  rw [cs.length_leftInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem ((cs.leftInvSeq ω)) 1 (by rw [cs.length_leftInvSeq]; exact hj),
    cs.getD_leftInvSeq_mul_wordProd]

theorem strongExchange_right {ω : List B} {t : W} (ht : cs.IsRightInversion ((cs.wordProd ω)) t) :
    ∃ j < ω.length, (cs.wordProd ω) * t = (cs.wordProd (ω.eraseIdx j)) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_isRightInversion cs ω ht)
  rw [cs.length_rightInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem ((cs.rightInvSeq ω)) 1 (by rw [cs.length_rightInvSeq]; exact hj),
    cs.wordProd_mul_getD_rightInvSeq]

theorem exchangeCondition {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsLeftDescent ((cs.wordProd ω)) i) :
    ∃ j < ω.length, cs.simple i * (cs.wordProd ω) = (cs.wordProd (ω.eraseIdx j)) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange cs ((cs.isLeftInversion_simple_iff_isLeftDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : (cs.length ((cs.wordProd (ω.eraseIdx j)))) + 1 = ω.length := by
    rw [← hje, cs.isLeftDescent_iff.mp hi, hω.eq]
  
  exact show (cs.length ((cs.wordProd (ω.eraseIdx j)))) = (ω.eraseIdx j).length from by omega

theorem exchangeCondition_right {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsRightDescent ((cs.wordProd ω)) i) :
    ∃ j < ω.length, (cs.wordProd ω) * cs.simple i = (cs.wordProd (ω.eraseIdx j)) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange_right cs ((cs.isRightInversion_simple_iff_isRightDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : (cs.length ((cs.wordProd (ω.eraseIdx j)))) + 1 = ω.length := by
    rw [← hje, cs.isRightDescent_iff.mp hi, hω.eq]
  
  exact show (cs.length ((cs.wordProd (ω.eraseIdx j)))) = (ω.eraseIdx j).length from by omega

private theorem simple_mul_eq_mul_simple_of_length_eq_aux {i j : B} {w : W}
    (hw : (cs.length (cs.simple i * w)) = (cs.length w) + 1) (h₁ : (cs.length (cs.simple i * w * cs.simple j)) = (cs.length w))
    (h₂ : (cs.length (cs.simple i * w)) = (cs.length (w * cs.simple j))) :
    cs.simple i * w = w * cs.simple j := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hred : cs.IsReduced (i :: ω) := by
    rw [IsReduced, cs.wordProd_cons, hw, hω.eq, List.length_cons]
  have hdesc : cs.IsRightDescent ((cs.wordProd (i :: ω))) j := by
    rw [IsRightDescent, cs.wordProd_cons, h₁, hw]
    omega
  obtain ⟨k, hk, hprod, -⟩ := cs.exchangeCondition_right hred hdesc
  rw [cs.wordProd_cons] at hprod
  rcases k with _ | k
  · 
    rw [List.eraseIdx_cons_zero] at hprod
    conv_rhs => rw [← hprod]
    rw [mul_assoc _ (cs.simple j), cs.simple_mul_simple_self, mul_one]
  · 
    rw [List.eraseIdx_cons_succ, cs.wordProd_cons, mul_assoc, mul_right_inj] at hprod
    have hle := cs.length_wordProd_le (ω.eraseIdx k)
    rw [← hprod, List.length_eraseIdx_of_lt (by simpa using hk), ← h₂, hw, hω.eq] at hle
    omega

theorem simple_mul_eq_mul_simple_of_length_eq {i j : B} {w : W}
    (h₁ : (cs.length (cs.simple i * w * cs.simple j)) = (cs.length w))
    (h₂ : (cs.length (cs.simple i * w)) = (cs.length (w * cs.simple j))) :
    cs.simple i * w = w * cs.simple j := by
  rcases cs.length_simple_mul w i with hw | hw
  · exact simple_mul_eq_mul_simple_of_length_eq_aux cs hw h₁ h₂
  
  have h := simple_mul_eq_mul_simple_of_length_eq_aux cs (w := cs.simple i * w)
    (by rw [cs.simple_mul_simple_cancel_left]; omega)
    (by rw [cs.simple_mul_simple_cancel_left]; exact h₂.symm)
    (by rw [cs.simple_mul_simple_cancel_left]; exact h₁.symm)
  rw [cs.simple_mul_simple_cancel_left] at h
  conv_rhs => rw [h]
  rw [mul_assoc _ (cs.simple j), cs.simple_mul_simple_self, mul_one]

theorem deletionCondition {ω : List B} (hω : ¬ cs.IsReduced ω) :
    ∃ j k, j < k ∧ k < ω.length ∧ (cs.wordProd ω) = (cs.wordProd ((ω.eraseIdx k).eraseIdx j)) := by
  classical
  have hex : ∃ k, ¬ cs.IsReduced (List.take (k + 1) ω) :=
    ⟨ω.length, by rwa [List.take_of_length_le (by omega)]⟩
  set k := Nat.find hex
  have hk : ¬ cs.IsReduced (List.take (k + 1) ω) := Nat.find_spec hex
  have hred : cs.IsReduced (List.take k ω) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      simp [CoxeterSystem.IsReduced]
    · have h := Nat.find_min hex (m := k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [not_not, hk1] at h
      exact h
  have hklt : k < ω.length := by
    by_contra hcon
    rw [List.take_of_length_le (by omega)] at hred
    exact hω hred
  have hlenk : (List.take k ω).length = k := by rw [List.length_take]; omega
  have hlen1 : (List.take (k + 1) ω).length = k + 1 := by rw [List.length_take]; omega
  have hprod : (cs.wordProd (List.take (k + 1) ω)) = (cs.wordProd (List.take k ω)) * cs.simple ω[k] := by
    rw [← List.take_concat_get hklt, List.concat_eq_append, cs.wordProd_append,
      cs.wordProd_singleton]
  have hdesc : cs.IsRightDescent ((cs.wordProd (List.take k ω))) ω[k] := by
    by_contra hcon
    rw [cs.not_isRightDescent_iff] at hcon
    
    exact hk (show (cs.length ((cs.wordProd (List.take (k + 1) ω)))) = (List.take (k + 1) ω).length from by
      rw [hprod, hcon, hred.eq, hlenk, hlen1])
  obtain ⟨j, hj, hje, -⟩ := exchangeCondition_right cs hred hdesc
  rw [hlenk] at hj
  refine ⟨j, k, hj, hklt, ?_⟩
  have hera : (ω.eraseIdx k).eraseIdx j
      = ((List.take k ω).eraseIdx j) ++ List.drop (k + 1) ω := by
    rw [List.eraseIdx_eq_take_drop_succ ω k,
      List.eraseIdx_append_of_lt_length (by rw [hlenk]; exact hj)]
  rw [hera, cs.wordProd_append, ← hje, ← hprod, ← cs.wordProd_append, List.take_append_drop]

theorem exists_isReduced_sublist (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ (cs.wordProd σ) = (cs.wordProd ω) := by
  suffices H : ∀ n : ℕ, ∀ ω : List B, ω.length ≤ n →
      ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ (cs.wordProd σ) = (cs.wordProd ω) from H ω.length ω le_rfl
  intro n
  induction n with
  | zero =>
    intro ω hω
    
    obtain rfl : ω = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hω)
    exact ⟨[], List.Sublist.refl [], by simp [CoxeterSystem.IsReduced], rfl⟩
  | succ n ih =>
    intro ω hω
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    obtain ⟨j, k, -, hk, hprod⟩ := deletionCondition cs hred
    have hlen : ((ω.eraseIdx k).eraseIdx j).length ≤ n := by
      have h₁ := (List.eraseIdx_sublist (ω.eraseIdx k) j).length_le
      have h₂ := List.length_eraseIdx_add_one hk
      omega
    obtain ⟨σ, hσ, hσred, hσprod⟩ := ih ((ω.eraseIdx k).eraseIdx j) hlen
    exact ⟨σ, hσ.trans ((List.eraseIdx_sublist (ω.eraseIdx k) j).trans
      (List.eraseIdx_sublist ω k)), hσred, by rw [hσprod, ← hprod]⟩

end CoxeterSystem
end

-- From TauCeti.GroupTheory.Coxeter.Parabolic
section
namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def parabolic (J : Set B) : Subgroup W := Subgroup.closure (cs.simple '' J)

theorem simple_mem_parabolic {J : Set B} {i : B} (hi : i ∈ J) : (cs.simple i) ∈ cs.parabolic J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

@[simp]
theorem parabolic_le_iff {J : Set B} {H : Subgroup W} :
    cs.parabolic J ≤ H ↔ ∀ i ∈ J, (cs.simple i) ∈ H := by
  rw [parabolic, Subgroup.closure_le, Set.image_subset_iff]
  exact Iff.rfl

theorem parabolic_mono {J J' : Set B} (h : J ⊆ J') : cs.parabolic J ≤ cs.parabolic J' :=
  Subgroup.closure_mono (Set.image_mono h)

@[simp]
theorem parabolic_empty : cs.parabolic (∅ : Set B) = ⊥ := by
  rw [parabolic, Set.image_empty, Subgroup.closure_empty]

theorem wordProd_mem_parabolic {J : Set B} {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) :
    (cs.wordProd ω) ∈ cs.parabolic J := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons]
    exact mul_mem (cs.simple_mem_parabolic (hω a (by simp)))
      (ih fun i hi => hω i (List.mem_cons_of_mem a hi))

@[simp]
theorem parabolic_univ : cs.parabolic (Set.univ : Set B) = ⊤ := by
  refine le_antisymm le_top fun w _ => ?_
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact cs.wordProd_mem_parabolic fun i _ => Set.mem_univ i

theorem sum_parabolic_univ [Fintype W] [Fintype (cs.parabolic Set.univ)]
    {A : Type*} [AddCommMonoid A] (f : W → A) :
    (∑ w : cs.parabolic Set.univ, f w) = ∑ w : W, f w := by
  apply Fintype.sum_bijective Subtype.val
  · refine ⟨Subtype.val_injective, fun w => ⟨⟨w, ?_⟩, rfl⟩⟩
    rw [cs.parabolic_univ]
    exact Subgroup.mem_top w
  · intro w
    rfl

theorem exists_wordProd_eq_of_mem_parabolic {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ (cs.wordProd ω) = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, cs.wordProd_singleton i⟩
  | one => exact ⟨[], by simp, cs.wordProd_nil⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ω₁, h₁, rfl⟩ := ihx
    obtain ⟨ω₂, h₂, rfl⟩ := ihy
    refine ⟨ω₁ ++ ω₂, fun i hi => ?_, cs.wordProd_append ω₁ ω₂⟩
    rcases List.mem_append.mp hi with hi | hi
    exacts [h₁ i hi, h₂ i hi]
  | inv x _ ih =>
    obtain ⟨ω, h, rfl⟩ := ih
    exact ⟨ω.reverse, fun i hi => h i (by simpa using hi), cs.wordProd_reverse ω⟩

theorem mem_parabolic_iff_exists_wordProd_eq {J : Set B} {w : W} :
    w ∈ cs.parabolic J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ (cs.wordProd ω) = w :=
  ⟨cs.exists_wordProd_eq_of_mem_parabolic,
    fun ⟨_, hω, hp⟩ => hp ▸ cs.wordProd_mem_parabolic hω⟩

theorem parabolic_hom_ext {G : Type*} [Monoid G] {J : Set B} {φ ψ : cs.parabolic J →* G}
    (h : ∀ i (hi : i ∈ J), φ ⟨(cs.simple i), cs.simple_mem_parabolic hi⟩ =
      ψ ⟨(cs.simple i), cs.simple_mem_parabolic hi⟩) : φ = ψ :=
  MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage
    (by rintro ⟨_, _⟩ ⟨i, hi, rfl⟩; exact h i hi)

theorem exists_isReduced_wordProd_eq_of_mem_parabolic {J : Set B} {w : W}
    (hw : w ∈ cs.parabolic J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ (cs.wordProd ω) = w := by
  obtain ⟨ω, hωJ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  obtain ⟨σ, hsub, hred, hprod⟩ := cs.exists_isReduced_sublist ω
  exact ⟨σ, hred, fun i hi => hωJ i (hsub.subset hi), hprod⟩

theorem simple_mem_parabolic_of_isLeftDescent {J : Set B} {w : W} (hw : w ∈ cs.parabolic J)
    {i : B} (hi : cs.IsLeftDescent w i) : (cs.simple i) ∈ cs.parabolic J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
  obtain ⟨k, -, hke, -⟩ := cs.exchangeCondition hred hi
  have h : (cs.simple i) = (cs.wordProd (ω.eraseIdx k)) * ((cs.wordProd ω))⁻¹ := by
    rw [← hke, mul_assoc, mul_inv_cancel, mul_one]
  rw [h]
  exact mul_mem
    (cs.wordProd_mem_parabolic fun a ha => hωJ a (List.mem_of_mem_eraseIdx ha)) (inv_mem hw)

theorem simple_mem_parabolic_of_isReduced {J : Set B} :
    ∀ ω : List B, cs.IsReduced ω → (cs.wordProd ω) ∈ cs.parabolic J → ∀ i ∈ ω, (cs.simple i) ∈ cs.parabolic J := by
  intro ω
  induction ω with
  | nil => simp
  | cons a ω ih =>
    intro hred hw
    have hcancel : (cs.wordProd ω) = (cs.simple a) * (cs.wordProd (a :: ω)) := by
      rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
    have hredω : cs.IsReduced ω := by simpa using hred.drop 1
    have hsa : (cs.simple a) ∈ cs.parabolic J :=
      cs.simple_mem_parabolic_of_isLeftDescent hw hred.isLeftDescent_wordProd_cons
    have hωmem : (cs.wordProd ω) ∈ cs.parabolic J := by rw [hcancel]; exact mul_mem hsa hw
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hsa
    · exact ih hredω hωmem i hi

theorem exists_rightDescent_mem_of_mem_parabolic_of_ne_one {J : Set B} {v : W}
    (hv : v ∈ cs.parabolic J) (hv₁ : v ≠ 1) : ∃ i ∈ J, cs.IsRightDescent v i := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hv
  obtain rfl | ⟨ω', i, rfl⟩ := List.eq_nil_or_concat' ω
  · exact absurd cs.wordProd_nil hv₁
  
  refine ⟨i, hωJ i (by simp), ?_⟩
  rw [IsRightDescent, hred.eq, cs.wordProd_append, cs.wordProd_singleton,
    cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le ω')

def IsMinimalCosetRep (J : Set B) (u : W) : Prop := ∀ v ∈ cs.parabolic J, (cs.length u) ≤ (cs.length (u * v))

theorem isMinimalCosetRep_one (J : Set B) : cs.IsMinimalCosetRep J 1 := fun v _ ↦ by
  simp

theorem exists_isMinimalCosetRep (J : Set B) (w : W) :
    ∃ v ∈ cs.parabolic J, cs.IsMinimalCosetRep J (w * v) := by
  classical
  have hex : ∃ n : ℕ, ∃ v, v ∈ cs.parabolic J ∧ (cs.length (w * v)) = n :=
    ⟨(cs.length (w * 1)), 1, one_mem _, rfl⟩
  obtain ⟨v₀, hv₀mem, hv₀⟩ := Nat.find_spec hex
  refine ⟨v₀, hv₀mem, fun v hv => ?_⟩
  rw [hv₀, mul_assoc]
  exact Nat.find_le ⟨v₀ * v, mul_mem hv₀mem hv, rfl⟩

private theorem not_isRightDescent_mul_of_isMinimalCosetRep_aux {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) {v : W} (hv : v ∈ cs.parabolic J) (huv : (cs.length (u * v)) = (cs.length u) + (cs.length v))
    {i : B} (hi : (cs.simple i) ∈ cs.parabolic J) (hvi : ¬ cs.IsRightDescent v i) :
    ¬ cs.IsRightDescent (u * v) i := by
  intro hdesc
  obtain ⟨α, hαred, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω, hωred, rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append] at huv hdesc
  
  have hcat : cs.IsReduced (α ++ ω) :=
    show (cs.length ((cs.wordProd (α ++ ω)))) = (α ++ ω).length by rw [huv, hαred.eq, hωred.eq, List.length_append]
  obtain ⟨k, hk, hke, -⟩ := cs.exchangeCondition_right hcat hdesc
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k α.length with hkα | hkα
  · 
    rw [List.eraseIdx_append_of_lt_length hkα, cs.wordProd_append, cs.wordProd_append] at hke
    have hmin := hu _ (mul_mem (mul_mem hv hi) (inv_mem hv))
    rw [← mul_assoc, ← mul_assoc, hke, mul_inv_cancel_right, hαred.eq] at hmin
    have := cs.length_wordProd_le (α.eraseIdx k)
    have := List.length_eraseIdx_add_one hkα
    omega
  · 
    rw [List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, cs.wordProd_append,
      mul_assoc] at hke
    have hle := cs.length_wordProd_le (ω.eraseIdx (k - α.length))
    rw [← mul_left_cancel hke, cs.not_isRightDescent_iff.mp hvi, hωred.eq] at hle
    have := List.length_eraseIdx_add_one (by omega : k - α.length < ω.length)
    omega

theorem length_mul_of_isMinimalCosetRep {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u)
    {v : W} (hv : v ∈ cs.parabolic J) : (cs.length (u * v)) = (cs.length u) + (cs.length v) := by
  obtain ⟨n, hn⟩ : ∃ n, (cs.length v) = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => simp [cs.length_eq_zero_iff.mp hn]
  | succ n ih =>
    
    obtain ⟨j, hj, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hv fun h => by
      simp [h] at hn
    have hlen := cs.isRightDescent_iff.mp hdesc
    have hvj : v * (cs.simple j) ∈ cs.parabolic J := mul_mem hv (cs.simple_mem_parabolic hj)
    have hIH := ih hvj (by omega)
    have h := cs.not_isRightDescent_iff.mp <|
      cs.not_isRightDescent_mul_of_isMinimalCosetRep_aux hu hvj hIH (cs.simple_mem_parabolic hj)
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc)
    rw [hIH, ← mul_assoc, cs.simple_mul_simple_cancel_right] at h
    omega

theorem not_isRightDescent_mul_of_isMinimalCosetRep {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) {v : W} (hv : v ∈ cs.parabolic J) {i : B}
    (hi : (cs.simple i) ∈ cs.parabolic J) (hvi : ¬ cs.IsRightDescent v i) :
    ¬ cs.IsRightDescent (u * v) i :=
  cs.not_isRightDescent_mul_of_isMinimalCosetRep_aux hu hv
    (cs.length_mul_of_isMinimalCosetRep hu hv) hi hvi

@[simp]
theorem isMinimalCosetRep_iff {J : Set B} {u : W} :
    cs.IsMinimalCosetRep J u ↔ ∀ i ∈ J, ¬ cs.IsRightDescent u i := by
  refine ⟨fun hu i hi hdesc => (hu _ (cs.simple_mem_parabolic hi)).not_gt ?_, fun hu => ?_⟩
  · rwa [IsRightDescent] at hdesc
  
  obtain ⟨v₀, hv₀, hmin⟩ := cs.exists_isMinimalCosetRep J u
  obtain ⟨m, y, hy, hm, rfl⟩ : ∃ m y, y ∈ cs.parabolic J ∧ cs.IsMinimalCosetRep J m ∧ u = m * y :=
    ⟨u * v₀, v₀⁻¹, inv_mem hv₀, hmin, (mul_inv_cancel_right u v₀).symm⟩
  rcases eq_or_ne y 1 with rfl | hy₁
  · rwa [mul_one]
  
  obtain ⟨i, hiJ, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hy hy₁
  refine absurd (cs.isRightDescent_iff.mpr ?_) (hu i hiJ)
  rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hm (mul_mem hy (cs.simple_mem_parabolic hiJ)),
    cs.length_mul_of_isMinimalCosetRep hm hy, ← cs.isRightDescent_iff.mp hdesc, add_assoc]

theorem existsUnique_isMinimalCosetRep_mul (J : Set B) (w : W) :
    ∃! p : W × W, cs.IsMinimalCosetRep J p.1 ∧ p.2 ∈ cs.parabolic J ∧ w = p.1 * p.2 := by
  obtain ⟨v₀, hv₀mem, hmin⟩ := cs.exists_isMinimalCosetRep J w
  refine ⟨(w * v₀, v₀⁻¹), ⟨hmin, inv_mem hv₀mem, by rw [mul_assoc, mul_inv_cancel, mul_one]⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, rfl⟩
  have hmem : u⁻¹ * (u * v * v₀) ∈ cs.parabolic J := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact mul_mem hv hv₀mem
  have hmem' : (u * v * v₀)⁻¹ * u ∈ cs.parabolic J := by simpa using inv_mem hmem
  have h1 : (cs.length (u * v * v₀)) = (cs.length u) + (cs.length (u⁻¹ * (u * v * v₀))) := by
    have h := cs.length_mul_of_isMinimalCosetRep hu hmem
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at h
  have h2 : (cs.length u) = (cs.length (u * v * v₀)) + (cs.length ((u * v * v₀)⁻¹ * u)) := by
    have h := cs.length_mul_of_isMinimalCosetRep hmin hmem'
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at h
  have h4 : u⁻¹ * (u * v * v₀) = 1 := by
    rw [← cs.length_eq_zero_iff]
    omega
  have h5 : v * v₀ = 1 := by rw [← h4, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hvv : v = v₀⁻¹ := by
    have h := congrArg (· * v₀⁻¹) h5
    simpa [mul_assoc] using h
  have hXu : u * v * v₀ = u := by rw [mul_assoc, h5, mul_one]
  rw [Prod.mk.injEq]
  exact ⟨hXu.symm, hvv⟩

noncomputable def minimalCosetRepProdParabolicEquiv (J : Set B) :
    {u : W // cs.IsMinimalCosetRep J u} × cs.parabolic J ≃ W :=
  Equiv.ofBijective (fun p ↦ p.1.val * p.2.val) <| by
    refine ⟨fun ⟨u, v⟩ ⟨u', v'⟩ h ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul J (u.val * v.val)
      have h₁ := huniq (u.val, v.val) ⟨u.property, v.property, rfl⟩
      have h₂ := huniq (u'.val, v'.val) ⟨u'.property, v'.property, h⟩
      rw [← h₂, Prod.mk.injEq] at h₁
      exact Prod.ext (Subtype.ext h₁.1) (Subtype.ext h₁.2)
    · obtain ⟨⟨u, v⟩, ⟨hu, hv, hw⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul J w
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hw.symm⟩

@[simp]
theorem minimalCosetRepProdParabolicEquiv_apply (J : Set B)
    (p : {u : W // cs.IsMinimalCosetRep J u} × cs.parabolic J) :
    cs.minimalCosetRepProdParabolicEquiv J p = p.1.val * p.2.val :=
  (rfl)

theorem IsMinimalCosetRep.eq_of_inv_mul_mem {J : Set B} {u v : W} (hu : cs.IsMinimalCosetRep J u)
    (hv : cs.IsMinimalCosetRep J v) (h : u⁻¹ * v ∈ cs.parabolic J) : u = v := by
  obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul J v
  have h₁ := huniq (u, u⁻¹ * v) ⟨hu, h, (mul_inv_cancel_left u v).symm⟩
  have h₂ := huniq (v, 1) ⟨hv, one_mem _, (mul_one v).symm⟩
  exact congrArg Prod.fst (h₁.trans h₂.symm)

noncomputable def minimalCosetRep (J : Set B) (w : W) : W :=
  w * (cs.exists_isMinimalCosetRep J w).choose

theorem isMinimalCosetRep_minimalCosetRep (J : Set B) (w : W) :
    cs.IsMinimalCosetRep J (cs.minimalCosetRep J w) :=
  (cs.exists_isMinimalCosetRep J w).choose_spec.2

@[simp]
theorem inv_mul_minimalCosetRep_mem (J : Set B) (w : W) :
    w⁻¹ * cs.minimalCosetRep J w ∈ cs.parabolic J := by
  rw [minimalCosetRep, inv_mul_cancel_left]
  exact (cs.exists_isMinimalCosetRep J w).choose_spec.1

theorem eq_minimalCosetRep_iff {J : Set B} {u w : W} :
    u = cs.minimalCosetRep J w ↔ cs.IsMinimalCosetRep J u ∧ w⁻¹ * u ∈ cs.parabolic J := by
  refine ⟨?_, fun ⟨hu, hw⟩ ↦
    hu.eq_of_inv_mul_mem cs (cs.isMinimalCosetRep_minimalCosetRep J w) ?_⟩
  · rintro rfl
    exact ⟨cs.isMinimalCosetRep_minimalCosetRep J w, cs.inv_mul_minimalCosetRep_mem J w⟩
  · simpa [mul_assoc] using mul_mem (inv_mem hw) (cs.inv_mul_minimalCosetRep_mem J w)

theorem IsMinimalCosetRep.minimalCosetRep_eq {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u) :
    cs.minimalCosetRep J u = u :=
  ((cs.eq_minimalCosetRep_iff).mpr ⟨hu, by simp⟩).symm

@[simp]
theorem minimalCosetRep_eq_self_iff {J : Set B} {w : W} :
    cs.minimalCosetRep J w = w ↔ cs.IsMinimalCosetRep J w :=
  ⟨fun h ↦ h ▸ cs.isMinimalCosetRep_minimalCosetRep J w, fun h ↦ h.minimalCosetRep_eq cs⟩

@[simp]
theorem minimalCosetRep_minimalCosetRep (J : Set B) (w : W) :
    cs.minimalCosetRep J (cs.minimalCosetRep J w) = cs.minimalCosetRep J w :=
  (cs.isMinimalCosetRep_minimalCosetRep J w).minimalCosetRep_eq cs

theorem minimalCosetRep_eq_minimalCosetRep_iff {J : Set B} {v w : W} :
    cs.minimalCosetRep J v = cs.minimalCosetRep J w ↔ v⁻¹ * w ∈ cs.parabolic J := by
  refine ⟨fun h ↦ ?_, fun h ↦ (cs.eq_minimalCosetRep_iff).mpr
    ⟨cs.isMinimalCosetRep_minimalCosetRep J v, ?_⟩⟩
  · have := mul_mem (cs.inv_mul_minimalCosetRep_mem J v)
      (inv_mem (cs.inv_mul_minimalCosetRep_mem J w))
    rwa [h, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  · simpa [mul_assoc] using mul_mem (inv_mem h) (cs.inv_mul_minimalCosetRep_mem J v)

theorem IsMinimalCosetRep.simple_mul_of_isLeftDescent {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) {i : B} (hi : cs.IsLeftDescent u i) :
    cs.IsMinimalCosetRep J ((cs.simple i) * u) := by
  refine cs.isMinimalCosetRep_iff.mpr fun j hj hdesc ↦ ?_
  
  have h₁ := cs.isRightDescent_iff.mp hdesc
  have h₂ := cs.not_isRightDescent_iff.mp (cs.isMinimalCosetRep_iff.mp hu j hj)
  have h₃ := cs.isLeftDescent_iff.mp hi
  rcases cs.length_simple_mul (u * (cs.simple j)) i with h | h <;> rw [← mul_assoc] at h <;> omega

theorem IsMinimalCosetRep.simple_mul_or_exists_eq_mul_simple {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) (i : B) :
    cs.IsMinimalCosetRep J ((cs.simple i) * u) ∨ ∃ j ∈ J, (cs.simple i) * u = u * (cs.simple j) := by
  by_cases hi : cs.IsLeftDescent u i
  · exact Or.inl (hu.simple_mul_of_isLeftDescent cs hi)
  by_cases hmin : cs.IsMinimalCosetRep J ((cs.simple i) * u)
  · exact Or.inl hmin
  
  obtain ⟨j, hj, hdesc⟩ : ∃ j ∈ J, cs.IsRightDescent ((cs.simple i) * u) j := by
    simpa using hmin
  have h₁ := cs.isRightDescent_iff.mp hdesc
  have h₂ := cs.not_isRightDescent_iff.mp (cs.isMinimalCosetRep_iff.mp hu j hj)
  have h₃ := cs.not_isLeftDescent_iff.mp hi
  exact Or.inr ⟨j, hj, cs.simple_mul_eq_mul_simple_of_length_eq (by omega) (by omega)⟩

theorem length_mul_of_forall_not_isLeftDescent {J : Set B} {x : W} (hx : x ∈ cs.parabolic J)
    {v : W} (hv : ∀ i ∈ J, ¬ cs.IsLeftDescent v i) : (cs.length (x * v)) = (cs.length x) + (cs.length v) := by
  have hmin : cs.IsMinimalCosetRep J v⁻¹ :=
    cs.isMinimalCosetRep_iff.mpr fun i hi hd => hv i hi (cs.isRightDescent_inv_iff.mp hd)
  have h := cs.length_mul_of_isMinimalCosetRep hmin (inv_mem hx)
  rw [← mul_inv_rev] at h
  simp only [cs.length_inv] at h
  omega

theorem existsUnique_mem_parabolic_mul (J : Set B) (w : W) :
    ∃! p : W × W,
      p.1 ∈ cs.parabolic J ∧ (∀ i ∈ J, ¬ cs.IsLeftDescent p.2 i) ∧ w = p.1 * p.2 := by
  obtain ⟨⟨u, v⟩, ⟨hu, hv, hw⟩, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul J w⁻¹
  refine ⟨(v⁻¹, u⁻¹), ⟨inv_mem hv, fun i hi hd =>
    cs.isMinimalCosetRep_iff.mp hu i hi (cs.isLeftDescent_inv_iff.mp hd),
    by rw [← mul_inv_rev, ← hw, inv_inv]⟩, ?_⟩
  rintro ⟨x, v'⟩ ⟨hx, hv', rfl⟩
  have hmin : cs.IsMinimalCosetRep J v'⁻¹ :=
    cs.isMinimalCosetRep_iff.mpr fun i hi hd => hv' i hi (cs.isRightDescent_inv_iff.mp hd)
  have h := huniq (v'⁻¹, x⁻¹) ⟨hmin, inv_mem hx, by rw [mul_inv_rev]⟩
  rw [Prod.mk.injEq] at h
  rw [Prod.mk.injEq]
  exact ⟨by rw [← h.2, inv_inv], by rw [← h.1, inv_inv]⟩

noncomputable def parabolicProdEquiv (J : Set B) :
    cs.parabolic J × {v : W // ∀ i ∈ J, ¬ cs.IsLeftDescent v i} ≃ W :=
  Equiv.ofBijective (fun p ↦ p.1.val * p.2.val) <| by
    refine ⟨fun ⟨x, v⟩ ⟨x', v'⟩ h ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := cs.existsUnique_mem_parabolic_mul J (x.val * v.val)
      have h₁ := huniq (x.val, v.val) ⟨x.property, v.property, rfl⟩
      have h₂ := huniq (x'.val, v'.val) ⟨x'.property, v'.property, h⟩
      rw [← h₂, Prod.mk.injEq] at h₁
      exact Prod.ext (Subtype.ext h₁.1) (Subtype.ext h₁.2)
    · obtain ⟨⟨x, v⟩, ⟨hx, hv, hw⟩, -⟩ := cs.existsUnique_mem_parabolic_mul J w
      exact ⟨(⟨x, hx⟩, ⟨v, hv⟩), hw.symm⟩

@[simp]
theorem parabolicProdEquiv_apply (J : Set B)
    (p : cs.parabolic J × {v : W // ∀ i ∈ J, ¬ cs.IsLeftDescent v i}) :
    cs.parabolicProdEquiv J p = p.1.val * p.2.val :=
  (rfl)

end CoxeterSystem
end

-- From TauCeti.GroupTheory.Coxeter.Dihedral
section
namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem eq_alternatingWord_aux :
    ∀ (n : ℕ) (i i' : B) (ω : List B), ω.length = n → (∀ j ∈ ω, j = i ∨ j = i') →
      ω.IsChain (· ≠ ·) → (∀ j ∈ ω.getLast?, j = i') → ω = alternatingWord i i' n := by
  intro n
  induction n with
  | zero =>
      intro i i' ω hlen _ _ _
      rw [List.length_eq_zero_iff] at hlen
      simp [hlen, alternatingWord]
  | succ n ih =>
      intro i i' ω hlen hmem hchain hlast
      obtain rfl | ⟨σ, a, rfl⟩ := List.eq_nil_or_concat' ω
      · simp at hlen
      have ha : i' = a := (hlast a (by simp)).symm
      subst ha
      have hσlen : σ.length = n := by simpa using hlen
      obtain ⟨hσchain, -, hjoin⟩ := List.isChain_append.mp hchain
      have hσ : σ = alternatingWord i' i n := by
        refine ih i' i σ hσlen (fun j hj => (hmem j (by simp [hj])).symm) hσchain ?_
        intro j hj
        have hjne : j ≠ i' := hjoin j hj i' (by simp)
        have hjmem : j ∈ σ := List.mem_of_mem_getLast? hj
        exact (hmem j (by simp [hjmem])).resolve_right hjne
      rw [alternatingWord_succ, hσ]
      simp

theorem eq_alternatingWord_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·))
    (hlast : ∀ j ∈ ω.getLast?, j = i') : ω = alternatingWord i i' ω.length :=
  eq_alternatingWord_aux ω.length i i' ω rfl hmem hchain hlast

theorem eq_alternatingWord_or_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·)) :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length := by
  rcases hgl : ω.getLast? with - | a
  · have hnil : ω = [] := List.getLast?_eq_none_iff.mp hgl
    subst hnil
    exact Or.inl (by simp [alternatingWord])
  · have hamem : a ∈ ω.getLast? := by simp [hgl]
    have hlast : ∀ j ∈ ω.getLast?, j = a := by
      intro j hj
      rw [hgl, Option.mem_some_iff] at hj
      exact hj.symm
    rcases hmem a (List.mem_of_mem_getLast? hamem) with rfl | rfl
    · exact Or.inr (eq_alternatingWord_of_forall_mem_pair (fun j hj => (hmem j hj).symm) hchain
        hlast)
    · exact Or.inl (eq_alternatingWord_of_forall_mem_pair hmem hchain hlast)

theorem eq_alternatingWord_or_of_isReduced {i i' : B} {ω : List B} (hω : cs.IsReduced ω)
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length :=
  eq_alternatingWord_or_of_forall_mem_pair hmem hω.isChain_ne

theorem wordProd_alternatingWord_eq_of_mem_parabolic_pair {i i' : B} {w : W}
    (hw : w ∈ cs.parabolic {i, i'}) :
    (cs.wordProd (alternatingWord i i' ((cs.length w)))) = w ∨ (cs.wordProd (alternatingWord i' i ((cs.length w)))) = w := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
  have hmem : ∀ j ∈ ω, j = i ∨ j = i' := fun j hj => by simpa using hωJ j hj
  rw [hred.eq]
  rcases cs.eq_alternatingWord_or_of_isReduced hred hmem with h | h
  · exact Or.inl (by rw [← h])
  · exact Or.inr (by rw [← h])

theorem not_wordProd_alternatingWord_of_not_isRightDescent {i i' : B} {w : W}
    (hdesc : ¬cs.IsRightDescent w i) (hw : w ≠ 1) :
    (cs.wordProd (alternatingWord i' i ((cs.length w)))) ≠ w := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt cs.length_eq_zero_iff.mp hw)
  intro heq
  have hmul : w * (cs.simple i) = (cs.wordProd (alternatingWord i i' k)) := by
    rw [← heq, hk, alternatingWord_succ, wordProd_concat, simple_mul_simple_cancel_right]
  apply hdesc
  rw [IsRightDescent, hmul, hk]
  exact (cs.length_wordProd_le _).trans_lt (by rw [length_alternatingWord]; omega)

theorem wordProd_alternatingWord_eq_of_mem_parabolic_pair_of_not_isRightDescent {i i' : B}
    {w : W} (hw : w ∈ cs.parabolic {i, i'}) (hdesc : ¬cs.IsRightDescent w i) :
    (cs.wordProd (alternatingWord i i' ((cs.length w)))) = w := by
  rcases eq_or_ne w 1 with rfl | hw1
  · simp [alternatingWord]
  · exact (cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair hw).resolve_right
      (cs.not_wordProd_alternatingWord_of_not_isRightDescent hdesc hw1)

theorem length_lt_of_mem_parabolic_pair_of_not_isRightDescent {i i' : B} (hM : M i i' ≠ 0)
    {w : W} (hw : w ∈ cs.parabolic {i, i'}) (hdesc : ¬cs.IsRightDescent w i) :
    (cs.length w) < M i i' := by
  have hword :=
    cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair_of_not_isRightDescent hw hdesc
  have hred : cs.IsReduced (alternatingWord i' i ((cs.length w) + 1)) := by
    rw [IsReduced, alternatingWord_succ, wordProd_concat, hword,
      cs.not_isRightDescent_iff.mp hdesc, List.concat_eq_append, List.length_append,
      length_alternatingWord, List.length_singleton]
  by_contra hge
  exact cs.not_isReduced_alternatingWord i' i (M.symmetric i' i ▸ hM)
    (by rw [M.symmetric]; omega) hred

theorem wordProd_alternatingWord_eq_mul_pow (i i' : B) (m : ℕ) :
    (cs.wordProd (alternatingWord i i' m)) = (cs.wordProd (alternatingWord i' i m)) * ((cs.simple i) * (cs.simple i')) ^ m :=
  TauCeti.prod_map_alternatingWord_eq_mul_pow cs.simple (cs.simple_mul_simple_self i)
    (cs.simple_mul_simple_self i') m

theorem wordProd_alternatingWord_eq_comm_iff (i i' : B) (m : ℕ) :
    (cs.wordProd (alternatingWord i i' m)) = (cs.wordProd (alternatingWord i' i m)) ↔ ((cs.simple i) * (cs.simple i')) ^ m = 1 := by
  rw [cs.wordProd_alternatingWord_eq_mul_pow, mul_eq_left]

theorem wordProd_alternatingWord_add_two_mul (i i' : B) {n : ℕ} (hn : ((cs.simple i) * (cs.simple i')) ^ n = 1)
    (m : ℕ) : (cs.wordProd (alternatingWord i i' (m + 2 * n))) = (cs.wordProd (alternatingWord i i' m)) := by
  have hpar : Even (m + 2 * n) ↔ Even m := by
    simp only [Nat.even_iff]
    omega
  have hhalf : (m + 2 * n) / 2 = m / 2 + n := by omega
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow, hhalf, pow_add, hn,
    mul_one]
  simp only [hpar]

theorem wordProd_alternatingWord_eq_of_isLeftDescent_pair {i i' : B} {w : W}
    (hw : w ∈ cs.parabolic {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    (cs.wordProd (alternatingWord i i' ((cs.length w)))) = w ∧ (cs.wordProd (alternatingWord i' i ((cs.length w)))) = w := by
  
  have key : ∀ j : B, j ∈ ({i, i'} : Set B) → cs.IsLeftDescent w j →
      ∃ ω : List B, cs.IsReduced ω ∧ (∀ a ∈ ω, a = i ∨ a = i') ∧ (cs.wordProd ω) = w ∧
        ω.length = (cs.length w) ∧ ω.head? = some j := by
    intro j hj hdj
    have hmem : (cs.simple j) * w ∈ cs.parabolic {i, i'} :=
      mul_mem (cs.simple_mem_parabolic_of_isLeftDescent hw hdj) hw
    obtain ⟨ω, hred, hωJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hmem
    have hredj : cs.IsReduced (j :: ω) := cs.isReduced_cons_of_isLeftDescent hdj hred hprod
    have hwprod : (cs.wordProd (j :: ω)) = w := by
      rw [cs.wordProd_cons, hprod, cs.simple_mul_simple_cancel_left]
    refine ⟨j :: ω, hredj, ?_, hwprod, ?_, rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa using hj
      · simpa using hωJ a ha
    · rw [← hwprod, hredj.eq]
  obtain ⟨ω, hredω, hmemω, hprodω, hlenω, hheadω⟩ := key i (by simp) hd
  have hA := cs.eq_alternatingWord_or_of_isReduced hredω hmemω
  rw [hlenω] at hA
  by_cases hne : i = i'
  · 
    subst hne
    rcases hA with hA | hA <;> exact ⟨hA ▸ hprodω, hA ▸ hprodω⟩
  obtain ⟨ω', hredω', hmemω', hprodω', hlenω', hheadω'⟩ := key i' (by simp) hd'
  have hωne : ω ≠ ω' := fun h => hne (by rw [← Option.some_inj, ← hheadω, h, hheadω'])
  have hB := cs.eq_alternatingWord_or_of_isReduced hredω' hmemω'
  rw [hlenω'] at hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.trans hB.symm) hωne
  · exact ⟨hA ▸ hprodω, hB ▸ hprodω'⟩
  · exact ⟨hB ▸ hprodω', hA ▸ hprodω⟩
  · exact absurd (hA.trans hB.symm) hωne

theorem pow_length_eq_one_of_isLeftDescent_pair {i i' : B} {w : W}
    (hw : w ∈ cs.parabolic {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ((cs.simple i) * (cs.simple i')) ^ ((cs.length w)) = 1 := by
  obtain ⟨h, h'⟩ := cs.wordProd_alternatingWord_eq_of_isLeftDescent_pair hw hd hd'
  exact (cs.wordProd_alternatingWord_eq_comm_iff i i' ((cs.length w))).mp (by rw [h, h'])

theorem length_eq_orderOf_of_isLeftDescent_pair {i i' : B} {w : W}
    (hw : w ∈ cs.parabolic {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    (cs.length w) = orderOf ((cs.simple i) * (cs.simple i')) := by
  have hpos : 0 < (cs.length w) := by
    have := cs.isLeftDescent_iff.mp hd
    omega
  have hdvd : orderOf ((cs.simple i) * (cs.simple i')) ∣ (cs.length w) :=
    orderOf_dvd_of_pow_eq_one (cs.pow_length_eq_one_of_isLeftDescent_pair hw hd hd')
  have hne0 : orderOf ((cs.simple i) * (cs.simple i')) ≠ 0 := by
    rintro h0
    rw [h0, zero_dvd_iff] at hdvd
    omega
  refine Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd ?_
  rcases Nat.lt_or_ge ((cs.length w)) (2 * orderOf ((cs.simple i) * (cs.simple i'))) with hlt | hge
  · exact hlt
  
  have hA := (cs.wordProd_alternatingWord_eq_of_isLeftDescent_pair hw hd hd').1
  have hper := cs.wordProd_alternatingWord_add_two_mul i i' (pow_orderOf_eq_one ((cs.simple i) * (cs.simple i')))
    ((cs.length w) - 2 * orderOf ((cs.simple i) * (cs.simple i')))
  have hsub : (cs.length w) - 2 * orderOf ((cs.simple i) * (cs.simple i')) + 2 * orderOf ((cs.simple i) * (cs.simple i')) = (cs.length w) := by omega
  rw [hsub] at hper
  have hle := cs.length_wordProd_le (alternatingWord i i' ((cs.length w) - 2 * orderOf ((cs.simple i) * (cs.simple i'))))
  rw [hper.symm.trans hA, length_alternatingWord] at hle
  omega

theorem length_le_of_isLeftDescent_pair {i i' : B} (hM : M i i' ≠ 0) {w : W}
    (hw : w ∈ cs.parabolic {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    (cs.length w) ≤ M i i' := by
  rw [cs.length_eq_orderOf_of_isLeftDescent_pair hw hd hd']
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hM)
    (orderOf_dvd_of_pow_eq_one (cs.simple_mul_simple_pow i i'))

theorem exists_mem_parabolic_pair_mul_of_isLeftDescent_pair {i i' : B} {w : W}
    (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ∃ x v : W, x ∈ cs.parabolic {i, i'} ∧ cs.IsLeftDescent x i ∧ cs.IsLeftDescent x i' ∧
      w = x * v ∧ (cs.length w) = (cs.length x) + (cs.length v) := by
  obtain ⟨⟨x, v⟩, ⟨hx, hv, rfl⟩, -⟩ := cs.existsUnique_mem_parabolic_mul {i, i'} w
  have hadd : ∀ y ∈ cs.parabolic ({i, i'} : Set B), (cs.length (y * v)) = (cs.length y) + (cs.length v) := fun y hy =>
    cs.length_mul_of_forall_not_isLeftDescent hy hv
  have hdesc : ∀ j : B, j ∈ ({i, i'} : Set B) → cs.IsLeftDescent (x * v) j →
      cs.IsLeftDescent x j := by
    intro j hj hdj
    have hsx : (cs.simple j) * x ∈ cs.parabolic ({i, i'} : Set B) :=
      mul_mem (cs.simple_mem_parabolic hj) hx
    have h₁ : (cs.length ((cs.simple j) * (x * v))) = (cs.length ((cs.simple j) * x)) + (cs.length v) := by
      rw [← mul_assoc]; exact hadd _ hsx
    rw [IsLeftDescent, h₁, hadd x hx] at hdj
    rw [IsLeftDescent]
    omega
  exact ⟨x, v, hx, hdesc i (by simp) hd, hdesc i' (by simp) hd', rfl, hadd x hx⟩

theorem exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair {i i' : B}
    {w : W} (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ∃ v : W, 0 < orderOf ((cs.simple i) * (cs.simple i')) ∧
      w = (cs.wordProd (alternatingWord i i' (orderOf ((cs.simple i) * (cs.simple i'))))) * v ∧
      w = (cs.wordProd (alternatingWord i' i (orderOf ((cs.simple i) * (cs.simple i'))))) * v ∧
      (cs.length w) = orderOf ((cs.simple i) * (cs.simple i')) + (cs.length v) := by
  obtain ⟨x, v, hx, hdx, hdx', rfl, hlen⟩ :=
    cs.exists_mem_parabolic_pair_mul_of_isLeftDescent_pair hd hd'
  obtain ⟨h, h'⟩ := cs.wordProd_alternatingWord_eq_of_isLeftDescent_pair hx hdx hdx'
  have hpos : 0 < (cs.length x) := by
    have := cs.isLeftDescent_iff.mp hdx
    omega
  rw [cs.length_eq_orderOf_of_isLeftDescent_pair hx hdx hdx'] at h h' hpos hlen
  exact ⟨v, hpos, by rw [h], by rw [h'], hlen⟩

theorem parabolic_pair_induction {P : W → B → Prop} (one : ∀ i, P 1 i)
    (mul : ∀ {u v : W} {i i' : B}, v ∈ cs.parabolic {i, i'} → ¬cs.IsRightDescent v i →
      P u i → P u i' → P (u * v) i)
    {w : W} {i : B} (h : ¬cs.IsRightDescent w i) : P w i := by
  induction hn : (cs.length w) using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    rcases eq_or_ne w 1 with rfl | hw
    · exact one i

    obtain ⟨i', hi'⟩ := cs.exists_rightDescent_of_ne_one hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul {i, i'} w
    dsimp only at hu hv huv
    subst huv
    have hu' := cs.isMinimalCosetRep_iff.mp hu
    have hlen := cs.length_mul_of_isMinimalCosetRep hu hv
    have hv₁ : v ≠ 1 := by
      rintro rfl
      exact hu' i' (by simp) (by simpa using hi')
    have hvpos : 0 < (cs.length v) := Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hv₁)
    have hvi : ¬cs.IsRightDescent v i := fun hd ↦ h <| by
      rw [IsRightDescent] at hd ⊢
      rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu
        (mul_mem hv (cs.simple_mem_parabolic (by simp))), hlen]
      omega
    exact mul hv hvi (ih _ (by omega) (hu' i (by simp)) rfl)
      (ih _ (by omega) (hu' i' (by simp)) rfl)

end CoxeterSystem
end

-- From TauCeti.GroupTheory.Coxeter.Length
section
namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

@[simp]
theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h => by
  simpa [h] using cs.length_simple i

@[simp]
theorem orderOf_simple (i : B) : orderOf (cs.simple i) = 2 :=
  orderOf_eq_prime (cs.simple_sq i) (cs.simple_ne_one i)

theorem length_simple_mul_mod_two (i : B) (w : W) :
    cs.length (cs.simple i * w) % 2 = (cs.length w + 1) % 2 := by
  rw [cs.length_mul_mod_two, cs.length_simple, Nat.add_comm]

@[simp]
theorem odd_length_simple_mul_iff (i : B) (w : W) :
    Odd (cs.length (cs.simple i * w)) ↔ Even (cs.length w) := by
  rw [Nat.odd_iff, Nat.even_iff, length_simple_mul_mod_two]
  omega

@[simp]
theorem even_length_simple_mul_iff (i : B) (w : W) :
    Even (cs.length (cs.simple i * w)) ↔ Odd (cs.length w) := by
  rw [Nat.even_iff, Nat.odd_iff, length_simple_mul_mod_two]
  omega

def lengthParityEquiv (i : B) :
    {w : W // Even (cs.length w)} ≃ {w : W // Odd (cs.length w)} :=
  (Equiv.mulLeft (cs.simple i)).subtypeEquiv fun w => (cs.odd_length_simple_mul_iff i w).symm

@[simp]
theorem lengthParityEquiv_apply_coe (i : B) (x : {w : W // Even (cs.length w)}) :
    (cs.lengthParityEquiv i x : W) = cs.simple i * (x : W) := (rfl)

@[simp]
theorem lengthParityEquiv_symm_apply_coe (i : B) (x : {w : W // Odd (cs.length w)}) :
    ((cs.lengthParityEquiv i).symm x : W) = cs.simple i * (x : W) := by
  conv_rhs => rw [← (cs.lengthParityEquiv i).apply_symm_apply x, lengthParityEquiv_apply_coe,
    simple_mul_simple_cancel_left]

theorem natCard_length_even_eq_natCard_length_odd [Nonempty B] :
    Nat.card {w : W // Even (cs.length w)} = Nat.card {w : W // Odd (cs.length w)} :=
  Nat.card_congr (cs.lengthParityEquiv (Classical.arbitrary B))

include cs in

theorem even_natCard_of_nonempty_index [Nonempty B] : Even (Nat.card W) :=
  even_iff_two_dvd.mpr <|
    cs.orderOf_simple (Classical.arbitrary B) ▸ orderOf_dvd_natCard _

noncomputable def lengthPowHom {G : Type*} [Monoid G] (a : G) (ha : a ^ 2 = 1) : W →* G where
  toFun w := a ^ cs.length w
  map_one' := by simp
  map_mul' u v := by
    rw [pow_eq_pow_mod (cs.length (u * v)) ha, cs.length_mul_mod_two,
      ← pow_eq_pow_mod (cs.length u + cs.length v) ha, pow_add]

@[simp]
theorem lengthPowHom_apply {G : Type*} [Monoid G] (a : G) (ha : a ^ 2 = 1) (w : W) :
    cs.lengthPowHom a ha w = a ^ cs.length w := (rfl)

@[simp]
theorem lengthPowHom_one {G : Type*} [Monoid G] (h : (1 : G) ^ 2 = 1 := one_pow 2) :
    cs.lengthPowHom (1 : G) h = 1 := by
  ext w
  simp

@[simp]
theorem lengthPowHom_mul_self {G : Type*} [CommMonoid G] (a : G) (ha : a ^ 2 = 1) :
    cs.lengthPowHom a ha * cs.lengthPowHom a ha = 1 := by
  ext w
  simp [← sq, pow_right_comm _ _ 2, ha]

theorem comp_lengthPowHom {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (a : G)
    (ha : a ^ 2 = 1) :
    f.comp (cs.lengthPowHom a ha) =
      cs.lengthPowHom (f a) (by rw [← map_pow, ha, map_one]) := by
  ext w
  simp

theorem exists_forall_isLeftDescent [Finite W] : ∃ w : W, ∀ i, cs.IsLeftDescent w i := by
  obtain ⟨w, hw⟩ := Finite.exists_max cs.length
  refine ⟨w, fun i ↦ ?_⟩
  rcases cs.length_simple_mul w i with h | h
  · have := hw (cs.simple i * w)
    omega
  · exact cs.isLeftDescent_iff.mpr h

section Transport

variable {B' H : Type*} [Group H] {M' : CoxeterMatrix B'}

theorem length_apply_le_of_map_simple (cs' : CoxeterSystem M' H) (φ : W →* H) (f : B → B')
    (hφ : ∀ i, φ (cs.simple i) = cs'.simple (f i)) (w : W) :
    cs'.length (φ w) ≤ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hmap : φ (cs.wordProd ω) = cs'.wordProd (ω.map f) := by
    simp only [wordProd, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hφ i)
  rw [hmap, hω.eq, ← List.length_map f]
  exact cs'.length_wordProd_le _

@[simp]
theorem wordProd_map (e : W ≃* H) (ω : List B) :
    (cs.map e).wordProd ω = e (cs.wordProd ω) := by
  rw [wordProd, wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => cs.map_simple e i)

@[simp]
theorem length_reindex (e : B ≃ B') (w : W) : (cs.reindex e).length w = cs.length w :=
  le_antisymm (by simpa using cs.length_apply_le_of_map_simple (cs.reindex e) (.id W) e (by simp) w)
    (by simpa using (cs.reindex e).length_apply_le_of_map_simple cs (.id W) e.symm (by simp) w)

@[simp]
theorem length_map (e : W ≃* H) (w : W) : (cs.map e).length (e w) = cs.length w :=
  le_antisymm (by simpa using cs.length_apply_le_of_map_simple (cs.map e) e id (by simp) w)
    (by simpa using (cs.map e).length_apply_le_of_map_simple cs e.symm id (by simp) (e w))

end Transport

theorem length_eq_of_simple_eq {M' : CoxeterMatrix B} (cs' : CoxeterSystem M' W)
    (h : ∀ i, cs.simple i = cs'.simple i) (w : W) : cs.length w = cs'.length w :=
  le_antisymm (cs'.length_apply_le_of_map_simple cs (.id W) id (fun i ↦ (h i).symm) w)
    (cs.length_apply_le_of_map_simple cs' (.id W) id h w)

end CoxeterSystem
end

-- From TauCeti.GroupTheory.Coxeter.ExchangeCondition
section
namespace CoxeterSystem

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

section Exchange

variable {cs} (φ : W →* G) (ℓ : G → ℕ)

private theorem map_mul_simple_eq {a b : W} {i : B} (h : φ a = φ (b * (cs.simple i))) :
    φ (a * (cs.simple i)) = φ b := by
  rw [map_mul, h, ← map_mul, simple_mul_simple_cancel_right]

private theorem length_le
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w))) (ω : List B) :
    ℓ (φ ((cs.wordProd ω))) ≤ ω.length :=
  (hℓ _).2 ⟨ω, rfl, rfl⟩

private theorem minimal_left
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {ω₁ ω₂ : List B} (h : ℓ (φ ((cs.wordProd (ω₁ ++ ω₂)))) = (ω₁ ++ ω₂).length) :
    ℓ (φ ((cs.wordProd ω₁))) = ω₁.length := by
  obtain ⟨ω, hω, hlen⟩ := (hℓ ((cs.wordProd ω₁))).1
  have hle := length_le φ ℓ hℓ (ω ++ ω₂)
  rw [cs.wordProd_append, map_mul, hω, ← map_mul, ← cs.wordProd_append, h] at hle
  simp only [List.length_append] at hle
  exact le_antisymm (length_le φ ℓ hℓ ω₁) (by omega)

private theorem minimal_right
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {ω₁ ω₂ : List B} (h : ℓ (φ ((cs.wordProd (ω₁ ++ ω₂)))) = (ω₁ ++ ω₂).length) :
    ℓ (φ ((cs.wordProd ω₂))) = ω₂.length := by
  obtain ⟨ω, hω, hlen⟩ := (hℓ ((cs.wordProd ω₂))).1
  have hle := length_le φ ℓ hℓ (ω₁ ++ ω)
  rw [cs.wordProd_append, map_mul, hω, ← map_mul, ← cs.wordProd_append, h] at hle
  simp only [List.length_append] at hle
  exact le_antisymm (length_le φ ℓ hℓ ω₂) (by omega)

private theorem isReduced_of_minimal
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {ω : List B} (h : ℓ (φ ((cs.wordProd ω))) = ω.length) : cs.IsReduced ω := by
  obtain ⟨ω', hω', heq⟩ := cs.exists_isReduced ((cs.wordProd ω))
  have hle := length_le φ ℓ hℓ ω'
  rw [← heq, h] at hle
  have hge := cs.length_wordProd_le ω
  have hω'len := hω'.eq
  rw [← heq] at hω'len
  rw [IsReduced]
  omega

private def WordsAgree (r : ℕ) : Prop :=
  ∀ x y : List B, x.length = r → y.length = r → ℓ (φ ((cs.wordProd x))) = r → φ ((cs.wordProd x)) = φ ((cs.wordProd y)) →
    (cs.wordProd x) = (cs.wordProd y)

private theorem wordsAgree_append_singleton
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {r : ℕ} (ih : WordsAgree (cs := cs) φ ℓ r) {x y : List B} {a : B}
    (hx : x.length = r) (hy : y.length = r) (hmin : ℓ (φ ((cs.wordProd (x ++ [a])))) = r + 1)
    (heq : φ ((cs.wordProd (x ++ [a]))) = φ ((cs.wordProd (y ++ [a])))) :
    (cs.wordProd (x ++ [a])) = (cs.wordProd (y ++ [a])) := by
  have heq' : φ ((cs.wordProd x)) = φ ((cs.wordProd y)) := by
    simpa only [cs.wordProd_append, map_mul, mul_left_inj] using heq
  have hmin' : ℓ (φ ((cs.wordProd x))) = r := by
    rw [← hx]
    exact minimal_left (ω₂ := [a]) φ ℓ hℓ
      (by rw [List.length_append, hx, List.length_singleton]; exact hmin)
  rw [cs.wordProd_append, cs.wordProd_append, ih x y hx hy hmin' heq']

private theorem wordsAgree_cons
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {r : ℕ} (ih : WordsAgree (cs := cs) φ ℓ r) {x y : List B} {a : B}
    (hx : x.length = r) (hy : y.length = r) (hmin : ℓ (φ ((cs.wordProd (a :: x)))) = r + 1)
    (heq : φ ((cs.wordProd (a :: x))) = φ ((cs.wordProd (a :: y)))) :
    (cs.wordProd (a :: x)) = (cs.wordProd (a :: y)) := by
  have heq' : φ ((cs.wordProd x)) = φ ((cs.wordProd y)) := by
    simpa only [cs.wordProd_cons, map_mul, mul_right_inj] using heq
  have hmin' : ℓ (φ ((cs.wordProd x))) = r := by
    rw [← hx]
    exact minimal_right (ω₁ := [a]) φ ℓ hℓ
      (by rw [List.singleton_append, List.length_cons, hx]; exact hmin)
  rw [cs.wordProd_cons, cs.wordProd_cons, ih x y hx hy hmin' heq']

private theorem exchange_step
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    {r : ℕ} (ih : WordsAgree (cs := cs) φ ℓ r) {x y : List B} {q : B}
    (hx : x.length = r + 1) (hy : y.length = r) (hmin : ℓ (φ ((cs.wordProd x))) = r + 1)
    (heq : φ ((cs.wordProd x)) = φ ((cs.wordProd (y ++ [q])))) :
    (cs.wordProd x) = (cs.wordProd (y ++ [q])) ∨
      φ ((cs.wordProd (x.tail ++ [q]))) = φ ((cs.wordProd x)) ∧ (cs.wordProd (x.tail ++ [q])) = (cs.wordProd (y ++ [q])) := by
  have hdesc : φ ((cs.wordProd x) * (cs.simple q)) = φ ((cs.wordProd y)) :=
    map_mul_simple_eq φ (by rwa [cs.wordProd_append, cs.wordProd_singleton] at heq)
  have hle : ℓ (φ ((cs.wordProd x) * (cs.simple q))) ≤ x.length := by
    rw [hdesc, hx]
    exact (hy ▸ length_le φ ℓ hℓ y).trans (Nat.le_succ r)
  obtain ⟨j, hj, hjeq⟩ := hexch x q (hmin.trans hx.symm) hle
  
  have hc : φ ((cs.wordProd (x.eraseIdx j ++ [q]))) = φ ((cs.wordProd x)) := by
    rw [cs.wordProd_append, cs.wordProd_singleton]
    exact map_mul_simple_eq φ hjeq
  have hlen : (x.eraseIdx j).length = r := by
    rw [List.length_eraseIdx_of_lt hj, hx, Nat.add_sub_cancel]
  
  have hcy : (cs.wordProd (x.eraseIdx j ++ [q])) = (cs.wordProd (y ++ [q])) :=
    wordsAgree_append_singleton φ ℓ hℓ ih hlen hy (by rw [hc, hmin]) (hc.trans heq)
  rcases j with _ | j
  · exact Or.inr ⟨by simpa using hc, by simpa using hcy⟩
  · 
    obtain ⟨a, x', rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    have hx' : x'.length = r := by simpa using hx
    have hj' : j < x'.length := by simpa using hj
    have hlen' : (x'.eraseIdx j ++ [q]).length = r := by
      rw [List.length_append, List.length_eraseIdx_of_lt hj', hx', List.length_singleton]
      omega
    left
    rw [← hcy, List.eraseIdx_cons_succ, List.cons_append]
    exact wordsAgree_cons φ ℓ hℓ ih hx' hlen' hmin (by simpa using hc.symm)

private theorem wordProd_alternatingWord_eq_of_minimal
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    {p q : B} {m : ℕ} (hm : 0 < m)
    (hmin : ℓ (φ ((cs.wordProd (alternatingWord q p m)))) = m)
    (heq : φ ((cs.wordProd (alternatingWord q p m))) = φ ((cs.wordProd (alternatingWord p q m)))) :
    (cs.wordProd (alternatingWord q p m)) = (cs.wordProd (alternatingWord p q m)) := by
  have hpow : (φ ((cs.simple q)) * φ ((cs.simple p))) ^ m = 1 := by
    have h := congrArg φ (cs.wordProd_alternatingWord_eq_mul_pow q p m)
    rwa [map_mul, heq, map_pow, map_mul, left_eq_mul] at h
  have hdvd : M q p ∣ m := horder q p ▸ orderOf_dvd_of_pow_eq_one hpow
  have hM : M q p ≠ 0 := by
    rintro h
    rw [h, zero_dvd_iff] at hdvd
    omega
  have hred := isReduced_of_minimal (ω := alternatingWord q p m) φ ℓ hℓ
    (by rw [length_alternatingWord]; exact hmin)
  have hle : m ≤ M q p := by
    by_contra hlt
    exact cs.not_isReduced_alternatingWord q p hM (by omega) hred
  have hmM : m = M q p := le_antisymm hle (Nat.le_of_dvd hm hdvd)
  have h := cs.wordProd_braidWord_eq q p
  simp only [braidWord] at h
  rwa [M.symmetric p q, ← hmM] at h

private theorem alternating_induction
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    {r : ℕ} (ih : WordsAgree (cs := cs) φ ℓ r) :
    ∀ n ≤ r, ∀ (u : List B) (p q : B), u.length = n → ∀ y : List B, y.length = r →
      ℓ (φ ((cs.wordProd (u ++ alternatingWord q p (r + 1 - n))))) = r + 1 →
      φ ((cs.wordProd (u ++ alternatingWord q p (r + 1 - n)))) = φ ((cs.wordProd (y ++ [q]))) →
      (cs.wordProd (u ++ alternatingWord q p (r + 1 - n))) = (cs.wordProd (y ++ [q])) := by
  intro n
  induction n with
  | zero =>
    intro _ u p q hu y hy hmin heq
    rw [List.length_eq_zero_iff.mp hu, List.nil_append, Nat.sub_zero] at hmin heq ⊢
    rcases exchange_step φ ℓ hℓ hexch ih (by simp) hy hmin heq with h | ⟨hφ, hπ⟩
    · exact h
    · 
      have hrot : (alternatingWord q p (r + 1)).tail ++ [q] = alternatingWord p q (r + 1) := by
        rw [alternatingWord_succ' q p, List.tail_cons, alternatingWord_succ,
          List.concat_eq_append]
      rw [hrot] at hφ hπ
      rw [← hπ]
      exact wordProd_alternatingWord_eq_of_minimal φ ℓ horder hℓ (Nat.succ_pos r) hmin hφ.symm
  | succ n ihn =>
    intro hn u p q hu y hy hmin heq
    obtain ⟨a, u', rfl⟩ := List.exists_cons_of_length_eq_add_one hu
    have hu' : u'.length = n := by simpa using hu
    obtain ⟨k, hk⟩ : ∃ k, r + 1 - (n + 1) = k + 1 := ⟨r - n - 1, by omega⟩
    have hkn : r + 1 - n = k + 2 := by omega
    rw [hk] at hmin heq ⊢
    have hxlen : (a :: u' ++ alternatingWord q p (k + 1)).length = r + 1 := by
      simp only [List.length_append, List.length_cons, length_alternatingWord, hu']
      omega
    rcases exchange_step φ ℓ hℓ hexch ih hxlen hy hmin heq with h | ⟨hφ, hπ⟩
    · exact h
    · 
      have hrot : (a :: u' ++ alternatingWord q p (k + 1)).tail ++ [q] =
          u' ++ alternatingWord p q (r + 1 - n) := by
        rw [hkn, List.cons_append, List.tail_cons, List.append_assoc,
          alternatingWord_succ p q, List.concat_eq_append]
      
      have hlast : a :: u' ++ alternatingWord q p (k + 1) =
          (a :: u' ++ alternatingWord p q k) ++ [p] := by
        rw [alternatingWord_succ, List.concat_eq_append, List.append_assoc]
      have hzlen : (a :: u' ++ alternatingWord p q k).length = r := by
        simp only [List.length_append, List.length_cons, length_alternatingWord, hu']
        omega
      rw [hrot] at hφ hπ
      have h := ihn (by omega) u' q p hu' _ hzlen (by rw [hφ, hmin])
        (hφ.trans (congrArg (fun z ↦ φ ((cs.wordProd z))) hlast))
      rw [← hπ, h, ← hlast]

private theorem wordsAgree
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    (r : ℕ) : WordsAgree (cs := cs) φ ℓ r := by
  induction r with
  | zero =>
    intro x y hx hy _ _
    rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]
  | succ r ih =>
    intro x y hx hy hmin heq
    rcases List.eq_nil_or_concat' x with rfl | ⟨x', p, rfl⟩
    · simp at hx
    rcases List.eq_nil_or_concat' y with rfl | ⟨y', q, rfl⟩
    · simp at hy
    have hx' : x'.length = r := by simpa using hx
    have hy' : y'.length = r := by simpa using hy
    have h := alternating_induction φ ℓ horder hℓ hexch ih r le_rfl x' p q hx' y' hy'
    rw [Nat.add_sub_cancel_left] at h
    exact h hmin heq

private theorem minimal_of_isReduced
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    {ω : List B} (hω : cs.IsReduced ω) : ℓ (φ ((cs.wordProd ω))) = ω.length := by
  induction ω using List.reverseRecOn with
  | nil => exact le_antisymm (length_le φ ℓ hℓ []) (Nat.zero_le _)
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by
      simpa using hω.take ω.length
    have hmin := ih hω'
    refine le_antisymm (length_le φ ℓ hℓ _) (not_lt.mp fun hlt ↦ ?_)
    rw [List.length_append, List.length_singleton, Nat.lt_succ_iff, cs.wordProd_append,
      cs.wordProd_singleton] at hlt
    obtain ⟨j, hj, hjeq⟩ := hexch ω i hmin hlt
    
    have hc : φ ((cs.wordProd (ω.eraseIdx j ++ [i]))) = φ ((cs.wordProd ω)) := by
      rw [cs.wordProd_append, cs.wordProd_singleton]
      exact map_mul_simple_eq φ hjeq
    have hlen : (ω.eraseIdx j ++ [i]).length = ω.length := by
      rw [List.length_append, List.length_eraseIdx_of_lt hj, List.length_singleton]
      omega
    have hπ := wordsAgree φ ℓ horder hℓ hexch ω.length ω _ rfl hlen hmin hc.symm
    
    have hshort : (cs.wordProd (ω ++ [i])) = (cs.wordProd (ω.eraseIdx j)) := by
      simp [cs.wordProd_append, hπ]
    have hred := hω.eq
    have hle := cs.length_wordProd_le (ω.eraseIdx j)
    rw [← hshort, hred, List.length_eraseIdx_of_lt hj, List.length_append,
      List.length_singleton] at hle
    omega

theorem length_eq_of_exchange
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    (w : W) : ℓ (φ w) = cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [minimal_of_isReduced φ ℓ horder hℓ hexch hω, hω.eq]

theorem injective_of_exchange
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ w, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = φ w ∧ ω.length = n} (ℓ (φ w)))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i))) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun w hw ↦ ?_
  have hlen := length_eq_of_exchange φ ℓ horder hℓ hexch w
  have hℓ1 : ℓ 1 = 0 := le_antisymm (by simpa using length_le φ ℓ hℓ []) (Nat.zero_le _)
  rw [hw, hℓ1, eq_comm, length_eq_zero_iff] at hlen
  exact hlen

variable (cs) in

noncomputable def ofExchange
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ g, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = g ∧ ω.length = n} (ℓ g))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i))) :
    CoxeterSystem M G :=
  cs.map (MulEquiv.ofBijective φ
    ⟨injective_of_exchange φ ℓ horder (fun w ↦ hℓ (φ w)) hexch, fun g ↦ by
      obtain ⟨ω, hω, -⟩ := (hℓ g).1
      exact ⟨(cs.wordProd ω), hω⟩⟩)

@[simp]
theorem ofExchange_simple
    (horder : ∀ i i', orderOf (φ ((cs.simple i)) * φ ((cs.simple i'))) = M i i')
    (hℓ : ∀ g, IsLeast {n | ∃ ω : List B, φ ((cs.wordProd ω)) = g ∧ ω.length = n} (ℓ g))
    (hexch : ∀ (ω : List B) (i : B), ℓ (φ ((cs.wordProd ω))) = ω.length →
      ℓ (φ ((cs.wordProd ω) * (cs.simple i))) ≤ ω.length → ∃ j < ω.length, φ ((cs.wordProd (ω.eraseIdx j))) = φ ((cs.wordProd ω) * (cs.simple i)))
    (i : B) : (cs.ofExchange φ ℓ horder hℓ hexch).simple i = φ ((cs.simple i)) := by
  rw [ofExchange, map_simple]
  exact MulEquiv.ofBijective_apply _ _ _

end Exchange
end CoxeterSystem
end

namespace TauCeti
def coxeterMatrixAInfty : CoxeterMatrix ℕ where
  M := Matrix.of fun i j : ℕ ↦ if i = j then 1 else if j + 1 = i ∨ i + 1 = j then 3 else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by grind [Matrix.of_apply]
  diagonal := by simp
  off_diagonal i j h := by grind [Matrix.of_apply]

theorem coxeterMatrixAInfty_apply (i j : ℕ) :
    coxeterMatrixAInfty i j = if i = j then 1 else if j + 1 = i ∨ i + 1 = j then 3 else 2 :=
  (rfl)

theorem coxeterMatrixAInfty_eq_three {i j : ℕ} (h : i + 1 = j ∨ j + 1 = i) :
    coxeterMatrixAInfty i j = 3 := by
  rw [coxeterMatrixAInfty_apply]
  split_ifs <;> omega

theorem coxeterMatrixAInfty_eq_two {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    coxeterMatrixAInfty i j = 2 := by
  rw [coxeterMatrixAInfty_apply]
  split_ifs <;> omega

variable {m : ℕ} {i j : Fin m}

theorem coxeterMatrixA_apply (i j : Fin m) :
    CoxeterMatrix.A m i j =
      if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 :=
  rfl

theorem coxeterMatrixA_eq_coxeterMatrixAInfty (i j : Fin m) :
    CoxeterMatrix.A m i j = coxeterMatrixAInfty i j := by
  simp only [coxeterMatrixA_apply, coxeterMatrixAInfty_apply, Fin.ext_iff]

theorem coxeterMatrixA_eq_three (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    CoxeterMatrix.A m i j = 3 := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixAInfty_eq_three h]

theorem coxeterMatrixA_eq_two (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    CoxeterMatrix.A m i j = 2 := by
  rw [coxeterMatrixA_eq_coxeterMatrixAInfty, coxeterMatrixAInfty_eq_two h]

theorem swap_braid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  rcases eq_or_ne a c with rfl | hac
  · rw [Equiv.swap_comm b a]
  · calc Equiv.swap a b * Equiv.swap b c * Equiv.swap a b
        = Equiv.swap b a * Equiv.swap c b * Equiv.swap b a := by
          rw [Equiv.swap_comm a b, Equiv.swap_comm b c]
      _ = Equiv.swap a c := Equiv.swap_mul_swap_mul_swap hcb (Ne.symm hac)
      _ = Equiv.swap c a := Equiv.swap_comm a c
      _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c :=
          (Equiv.swap_mul_swap_mul_swap hab hac).symm
namespace BraidGroup
variable {n : ℕ}
def strand (i : Fin (n - 1)) : Fin n := ⟨i, by have := i.isLt; omega⟩

def strandSucc (i : Fin (n - 1)) : Fin n := ⟨i + 1, by have := i.isLt; omega⟩

@[simp] theorem val_strand (i : Fin (n - 1)) : (strand i : ℕ) = i := (rfl)

@[simp] theorem val_strandSucc (i : Fin (n - 1)) : (strandSucc i : ℕ) = i + 1 := (rfl)

@[simp]
theorem strand_rev (i : Fin (n - 1)) : strand i.rev = (strandSucc i).rev := by
  ext
  simp only [val_strand, val_strandSucc, Fin.val_rev]
  omega

@[simp]
theorem strandSucc_rev (i : Fin (n - 1)) : strandSucc i.rev = (strand i).rev := by
  ext
  simp only [val_strand, val_strandSucc, Fin.val_rev]
  omega

theorem strand_ne_strandSucc (i : Fin (n - 1)) : strand i ≠ strandSucc i := by
  simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
  omega

theorem strandSucc_ne_strandSucc {i j : Fin (n - 1)} (h : i ≠ j) :
    strandSucc i ≠ strandSucc j := by
  simp only [ne_eq, Fin.ext_iff, val_strandSucc]
  exact fun hij ↦ h (Fin.ext (by omega))

theorem strand_ne_strandSucc_of_succ {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    strand i ≠ strandSucc j := by
  simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
  omega

theorem strand_eq_strandSucc_of_succ {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    strand j = strandSucc i := by
  apply Fin.ext
  simpa only [val_strand, val_strandSucc] using h.symm

theorem nodup_strand_strandSucc_strand_strandSucc {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    [strand i, strandSucc i, strand j, strandSucc j].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
    not_or, not_false_eq_true, Fin.ext_iff, val_strand, val_strandSucc]
  omega

def transposition (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (strand i) (strandSucc i)

theorem transposition_eq_swap (i : Fin (n - 1)) :
    transposition i = Equiv.swap (strand i) (strandSucc i) :=
  (rfl)

@[simp]
theorem transposition_apply_strand (i : Fin (n - 1)) : transposition i (strand i) = strandSucc i :=
  Equiv.swap_apply_left _ _

@[simp]
theorem transposition_apply_strandSucc (i : Fin (n - 1)) :
    transposition i (strandSucc i) = strand i :=
  Equiv.swap_apply_right _ _

theorem val_transposition_apply (i : Fin (n - 1)) (x : Fin n) :
    (transposition i x : ℕ) =
      if (x : ℕ) = i then (i : ℕ) + 1 else if (x : ℕ) = (i : ℕ) + 1 then (i : ℕ) else (x : ℕ) := by
  rw [transposition_eq_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

@[simp]
theorem symm_transposition (i : Fin (n - 1)) :
    (transposition i).symm = transposition i := by
  rw [transposition_eq_swap, Equiv.symm_swap]

@[simp]
theorem transposition_mul_self (i : Fin (n - 1)) :
    transposition i * transposition i = 1 :=
  Equiv.swap_mul_self _ _

@[simp]
theorem mul_transposition_mul_self (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    σ * transposition i * transposition i = σ :=
  Equiv.mul_swap_mul_self _ _ _

theorem revPerm_mul_transposition (i : Fin (n - 1)) :
    Fin.revPerm * transposition i = transposition i.rev * Fin.revPerm := by
  rw [transposition_eq_swap, Equiv.mul_swap_eq_swap_mul, Fin.revPerm_apply, Fin.revPerm_apply,
    Equiv.swap_comm, ← strand_rev, ← strandSucc_rev, ← transposition_eq_swap]

@[simp]
theorem revPerm_mul_transposition_mul_revPerm (i : Fin (n - 1)) :
    Fin.revPerm * transposition i * Fin.revPerm = transposition i.rev := by
  have hself : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext x
    simp
  rw [revPerm_mul_transposition, mul_assoc, hself, mul_one]

theorem transposition_injective : Function.Injective (transposition (n := n)) := by
  intro i j hij
  have := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ (strand i) : ℕ)) hij
  simp only [val_transposition_apply, val_strand] at this
  ext
  split_ifs at this <;> omega

theorem eq_strand_of_transposition_lt {i : Fin (n - 1)} {x y : Fin n} (hxy : x < y)
    (h : transposition i y < transposition i x) : x = strand i ∧ y = strandSucc i := by
  rw [Fin.lt_def] at hxy h
  simp only [val_transposition_apply] at h
  simp only [Fin.ext_iff, val_strand, val_strandSucc]
  split_ifs at h <;> omega

theorem transposition_eq_swap_castSucc_succ {m : ℕ} (i : Fin m) :
    transposition (n := m + 1) i = Equiv.swap i.castSucc i.succ :=
  by
    rw [transposition_eq_swap]
    have hstrand : strand (n := m + 1) i = i.castSucc := Fin.ext (by simp)
    have hstrandSucc : strandSucc (n := m + 1) i = i.succ := Fin.ext (by simp)
    rw [hstrand, hstrandSucc]

theorem transposition_mul_transposition_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    transposition i * transposition j = transposition j * transposition i :=
  (Equiv.Perm.disjoint_swap_swap (nodup_strand_strandSucc_strand_strandSucc h)).commute.eq

theorem transposition_braid {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    transposition i * transposition j * transposition i =
      transposition j * transposition i * transposition j := by
  suffices hforward : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      transposition i * transposition j * transposition i =
        transposition j * transposition i * transposition j by
    rcases h with h | h
    · exact hforward h
    · exact (hforward h).symm
  intro i j h
  have hij : i ≠ j := fun hij ↦ by
    have := congrArg Fin.val hij
    omega
  have hji := strand_eq_strandSucc_of_succ h
  have hab := strand_ne_strandSucc i
  have hcb := (strandSucc_ne_strandSucc hij).symm
  rw [transposition_eq_swap, transposition_eq_swap, hji]
  exact swap_braid hab hcb

end BraidGroup
end TauCeti


open TauCeti TauCeti.BraidGroup

namespace TauCeti

variable {n : ℕ}

private theorem orderOf_transposition_mul_transposition (i j : Fin (n - 1)) :
    orderOf (transposition i * transposition j) = CoxeterMatrix.A (n - 1) i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hne : transposition i * transposition j ≠ 1 := fun h ↦
    hij (transposition_injective (mul_eq_one_iff_eq_inv.mp h |>.trans
      (inv_eq_of_mul_eq_one_right (transposition_mul_self j))))
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [coxeterMatrixA_eq_three hadj]
    refine orderOf_eq_prime ?_ hne
    calc (transposition i * transposition j) ^ 3
        = (transposition i * transposition j * transposition i) *
            (transposition j * transposition i * transposition j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (transposition i * transposition j * transposition i) *
            (transposition i * transposition j * transposition i) := by
          rw [transposition_braid hadj]
      _ = 1 := by
          simp only [← mul_assoc, mul_transposition_mul_self, transposition_mul_self]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [coxeterMatrixA_eq_two h2]
    refine orderOf_eq_prime ?_ hne
    rw [pow_two, mul_assoc, ← mul_assoc (transposition j),
      ← transposition_mul_transposition_comm h2, mul_assoc, transposition_mul_self, mul_one,
      transposition_mul_self]

private theorem exists_prod_eraseIdx_eq_mul_transposition (ω : List (Fin (n - 1)))
    {i : Fin (n - 1)} (h : (ω.map transposition).prod (strandSucc i) <
      (ω.map transposition).prod (strand i)) :
    ∃ j < ω.length, ((ω.eraseIdx j).map transposition).prod =
      (ω.map transposition).prod * transposition i := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq,
      Fin.lt_def, val_strand, val_strandSucc] at h
    omega
  | cons a ω ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply] at h ⊢
    set τ := (ω.map transposition).prod
    rcases (τ.injective.ne (strand_ne_strandSucc i).symm).lt_or_gt with hτ | hlt
    · obtain ⟨j, hj, he⟩ := ih hτ
      exact ⟨j + 1, by simpa using hj, by simp [he, mul_assoc]⟩
    · obtain ⟨h₁, h₂⟩ := eq_strand_of_transposition_lt hlt h
      have hcomm : τ * transposition i = transposition a * τ := by
        rw [transposition_eq_swap, Equiv.mul_swap_eq_swap_mul, h₁, h₂, ← transposition_eq_swap]
      refine ⟨0, by simp, ?_⟩
      rw [List.eraseIdx_cons_zero, mul_assoc, hcomm, ← mul_assoc, transposition_mul_self, one_mul]

private noncomputable def toPerm (n : ℕ) : (CoxeterMatrix.A (n - 1)).Group →* Equiv.Perm (Fin n) :=
  (CoxeterMatrix.A (n - 1)).toCoxeterSystem.lift
    ⟨transposition, fun i j ↦ by
      rw [← orderOf_transposition_mul_transposition]
      exact pow_orderOf_eq_one _⟩

private theorem toPerm_simple (i : Fin (n - 1)) :
    toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.simple i) = transposition i :=
  CoxeterSystem.lift_apply_simple _ _ i

private theorem toPerm_wordProd (ω : List (Fin (n - 1))) :
    toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω) =
      (ω.map transposition).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ CoxeterSystem.lift_apply_simple _ _ i)

private theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm n) := by
  cases n with
  | zero => exact fun σ ↦ ⟨1, by ext x; exact x.elim0⟩
  | succ m =>
    have htop : Subgroup.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) = ⊤ :=
      Subgroup.closure_eq_top_of_mclosure_eq_top (Equiv.Perm.mclosure_swap_castSucc_succ m)
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(CoxeterMatrix.A m).toCoxeterSystem.simple i,
      (toPerm_simple (n := m+1) i).trans (transposition_eq_swap_castSucc_succ i)⟩

private noncomputable def wordLength (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | ∃ ω : List (Fin (n - 1)),
    toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω) = σ ∧ ω.length = k}

private theorem isLeast_wordLength (σ : Equiv.Perm (Fin n)) :
    IsLeast {k | ∃ ω : List (Fin (n - 1)),
      toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω) = σ ∧ ω.length = k}
      (wordLength n σ) := by
  obtain ⟨w, rfl⟩ := toPerm_surjective n σ
  obtain ⟨ω, rfl⟩ := (CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd_surjective w
  exact ⟨Nat.sInf_mem ⟨_, ω, rfl, rfl⟩, fun _ hk ↦ Nat.sInf_le hk⟩

private theorem exchange_toPerm (ω : List (Fin (n - 1))) (i : Fin (n - 1))
    (hω : wordLength n (toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω)) =
      ω.length)
    (hi : wordLength n (toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω *
      (CoxeterMatrix.A (n - 1)).toCoxeterSystem.simple i)) ≤ ω.length) :
    ∃ j < ω.length, toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
      toPerm n ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω *
        (CoxeterMatrix.A (n - 1)).toCoxeterSystem.simple i) := by
  simp only [map_mul, toPerm_simple, toPerm_wordProd] at hω hi ⊢
  set σ := (ω.map transposition).prod
  rcases (σ.injective.ne (strand_ne_strandSucc i).symm).lt_or_gt with hd | hlt
  · exact exists_prod_eraseIdx_eq_mul_transposition ω hd

  exfalso
  obtain ⟨ω', hω', hlen⟩ := (isLeast_wordLength (σ * transposition i)).1
  rw [toPerm_wordProd] at hω'
  have hrev : (ω'.map transposition).prod (strandSucc i) <
      (ω'.map transposition).prod (strand i) := by
    simpa [hω'] using hlt
  obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_eq_mul_transposition ω' hrev
  rw [hω', mul_transposition_mul_self] at he
  have hle := (isLeast_wordLength σ).2 ⟨ω'.eraseIdx j, by rw [toPerm_wordProd, he], rfl⟩
  rw [List.length_eraseIdx_of_lt hj] at hle
  omega

noncomputable def permCoxeterSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n)) :=
  (CoxeterMatrix.A (n - 1)).toCoxeterSystem.ofExchange (toPerm n) (wordLength n)
    (fun i j ↦ by
      rw [toPerm_simple, toPerm_simple]
      exact orderOf_transposition_mul_transposition i j)
    isLeast_wordLength exchange_toPerm

@[simp]
theorem permCoxeterSystem_simple (i : Fin (n - 1)) :
    (permCoxeterSystem n).simple i = transposition i := by
  rw [permCoxeterSystem, CoxeterSystem.ofExchange_simple, toPerm_simple]

end TauCeti


section
open Finset OMA.S_mo_506164
open scoped BigOperators

namespace SpanningTreeFormulas

/-- The row indexed by a vertex records its image under one move. -/
noncomputable def moveMatrix {V : Type*} (f : V → V) : Matrix V V ℝ := by
  classical
  exact fun x y => if f x = y then 1 else 0

/-- Fixed points of a move contribute zero, and each moving edge is counted once. -/
theorem lapMatrix_of_moves {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I → V → V)
    (adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, f i x = y)
    (unique : ∀ x i j, f i x ≠ x → f i x = f j x → i = j) :
    G.lapMatrix ℝ = ∑ i, (1 - moveMatrix (f i)) := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst y
    have degree : (univ.filter (fun i => f i x ≠ x)).card = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun i _ => f i x)
      · intro i hi
        exact (G.mem_neighborFinset _ _).mpr ((adj _ _).mpr
          ⟨(mem_filter.mp hi).2.symm, i, rfl⟩)
      · intro i hi j _ hij
        exact unique x i j (mem_filter.mp hi).2 hij
      · intro y hy
        obtain ⟨hn, i, hi⟩ := (adj _ _).mp ((G.mem_neighborFinset _ _).mp hy)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ hn.symm⟩, hi⟩
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, Matrix.one_apply_eq, moveMatrix]
    calc
      _ = ∑ i, if f i x ≠ x then (1 : ℝ) else 0 := by
        rw [if_neg (G.loopless.irrefl x), sub_zero, ← degree]
        exact Finset.natCast_card_filter _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases h : f i x = x <;> simp [h]
  · have fiber : (univ.filter (fun i => f i x = y)).card =
          (if G.Adj x y then 1 else 0) := by
      by_cases ha : G.Adj x y
      · obtain ⟨_, i, hi⟩ := (adj _ _).mp ha
        have one : univ.filter (fun j => f j x = y) = {i} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hj
            exact unique x j i (hj ▸ Ne.symm hxy) (hj.trans hi.symm)
          · rintro rfl
            exact hi
        simp [one, ha]
      · have none : ∀ i, f i x ≠ y := fun i hi => ha ((adj _ _).mpr ⟨hxy, i, hi⟩)
        simp [none, ha]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply,
      Matrix.one_apply_ne hxy, zero_sub, moveMatrix, Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    calc
      _ = ((univ.filter (fun i => f i x = y)).card : ℝ) := by rw [fiber]; split <;> simp
      _ = ∑ i, (if f i x = y then (1 : ℝ) else 0) := Finset.natCast_card_filter _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases h : f i x = y <;> simp [h]

private theorem swap_fixed_before {n : ℕ} {i j : Fin n} (h : i < j) :
    adjacentSwap j i.castSucc = i.castSucc := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => (ne_of_lt h) (Fin.castSucc_injective _ he)
  · intro he
    have hv := congrArg Fin.val he
    change i.val = j.val + 1 at hv
    omega

private theorem adjacentSwap_injective {n : ℕ} :
    Function.Injective (adjacentSwap (n := n)) := by
  have different {i j : Fin n} (h : i < j) : adjacentSwap i ≠ adjacentSwap j := by
    intro he
    have hv := congrArg (fun p : Equiv.Perm (Fin (n+1)) => p i.castSucc) he
    change adjacentSwap i i.castSucc = adjacentSwap j i.castSucc at hv
    rw [swap_fixed_before h] at hv
    simp only [adjacentSwap, Equiv.swap_apply_left] at hv
    have heq := congrArg Fin.val hv
    change i.val + 1 = i.val at heq
    omega
  intro i j h
  exact le_antisymm (le_of_not_gt (fun hj => different hj h.symm))
    (le_of_not_gt (fun hi => different hi h))

open Classical in
theorem permutohedron_lapMatrix (n : ℕ) :
    (permutohedron n).lapMatrix ℝ =
      ∑ i : Fin n, (1 - moveMatrix (fun x => x * adjacentSwap i)) := by
  classical
  apply lapMatrix_of_moves
  · intro x y
    constructor
    · rintro ⟨hne, i, hi | hi⟩
      · exact ⟨hne, i, hi⟩
      · refine ⟨hne, i, ?_⟩
        rw [← hi, mul_assoc]
        simp [adjacentSwap]
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, i, Or.inl hi⟩
  · intro x i j _ h
    exact adjacentSwap_injective (mul_left_cancel h)

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private theorem comparable_labels {N : ℕ} {w : Shape N} (T : Tableau w) (a b : Cell w)
    (hr : a.1 ≤ b.1) (hc : a.2.val ≤ b.2.val)
    (hne : a.1 < b.1 ∨ a.2.val < b.2.val) : T.val.symm a < T.val.symm b := by
  rcases lt_or_eq_of_le hr with h | h
  · rcases lt_or_eq_of_le hc with k | k
    · let c : Cell w := ⟨b.1, ⟨a.2.val, Nat.lt_trans k b.2.isLt⟩⟩
      exact lt_trans (T.property.2 a c h rfl) (T.property.1 c b rfl k)
    · exact T.property.2 a b h k
  · exact T.property.1 a b h (hne.resolve_left (not_lt_of_ge h.ge))

private theorem adjacent_cells {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (T : Tableau w) (i : Fin n) :
    let a := T.val i.castSucc
    let b := T.val i.succ
    (a.1 = b.1 ∧ b.2.val = a.2.val + 1) ∨
    (b.1.val = a.1.val + 1 ∧ a.2.val = b.2.val) ∨
    (a.1 < b.1 ∧ b.2.val < a.2.val) ∨ (b.1 < a.1 ∧ a.2.val < b.2.val) := by
  let a := T.val i.castSucc
  let b := T.val i.succ
  change (a.1 = b.1 ∧ b.2.val = a.2.val + 1) ∨
    (b.1.val = a.1.val + 1 ∧ a.2.val = b.2.val) ∨
    (a.1 < b.1 ∧ b.2.val < a.2.val) ∨ (b.1 < a.1 ∧ a.2.val < b.2.val)
  have ha : T.val.symm a = i.castSucc := T.val.symm_apply_apply _
  have hb : T.val.symm b = i.succ := T.val.symm_apply_apply _
  have backward : ¬ T.val.symm b < T.val.symm a := by rw [ha, hb]; exact not_lt_of_ge i.castSucc_lt_succ.le
  have gap (c : Cell w) (h₁ : T.val.symm a < T.val.symm c) (h₂ : T.val.symm c < T.val.symm b) :
      False := by
    rw [ha] at h₁
    rw [hb] at h₂
    change i.val < (T.val.symm c).val at h₁
    change (T.val.symm c).val < i.val + 1 at h₂
    omega
  rcases lt_trichotomy a.1 b.1 with hr | hr | hr
  · rcases lt_trichotomy a.2.val b.2.val with hc | hc | hc
    · let c : Cell w := ⟨b.1, ⟨a.2.val, Nat.lt_trans hc b.2.isLt⟩⟩
      exact (gap c (T.property.2 a c hr rfl) (T.property.1 c b rfl hc)).elim
    · right; left
      refine ⟨?_, hc⟩
      by_contra hn
      have hr' : a.1.val < b.1.val := hr
      let r : Fin (n+1) := ⟨a.1.val + 1, by have := b.1.isLt; omega⟩
      have hrb : r < b.1 := show a.1.val + 1 < b.1.val by omega
      have hwidth : (w b.1).val ≤ (w r).val := hw hrb.le
      let c : Cell w := ⟨r, ⟨b.2.val, Nat.lt_of_lt_of_le b.2.isLt hwidth⟩⟩
      exact gap c (T.property.2 a c (show a.1.val < a.1.val + 1 by omega) hc)
        (T.property.2 c b hrb rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hr,hc⟩))
  · left
    have hc : a.2.val < b.2.val := by
      rcases lt_trichotomy a.2.val b.2.val with h | h | h
      · exact h
      · have hab : a = b := Sigma.ext hr ((Fin.heq_ext_iff (by rw [hr])).mpr h)
        rw [← hab, ha] at hb
        exact (i.castSucc_lt_succ.ne hb).elim
      · exact (backward (T.property.1 b a hr.symm h)).elim
    refine ⟨hr, ?_⟩
    by_contra hn
    let c : Cell w := ⟨b.1, ⟨a.2.val + 1, by have := b.2.isLt; omega⟩⟩
    exact gap c (T.property.1 a c hr (show a.2.val < a.2.val + 1 by omega))
      (T.property.1 c b rfl (show a.2.val + 1 < b.2.val by omega))
  · by_cases hc : a.2.val < b.2.val
    · exact Or.inr (Or.inr (Or.inr ⟨hr,hc⟩))
    · exact (backward (comparable_labels T b a hr.le (le_of_not_gt hc) (Or.inl hr))).elim

private theorem swap_preserves_lt {n} (i : Fin n) {x y : Fin (n+1)} (h : x < y)
    (hne : ¬ (x = i.castSucc ∧ y = i.succ)) : adjacentSwap i x < adjacentSwap i y := by
  have val_swap (z : Fin (n+1)) : (adjacentSwap i z).val =
      if z.val = i.val then i.val + 1 else if z.val = i.val + 1 then i.val else z.val := by
    by_cases h₁ : z = i.castSucc
    · subst z; simp [adjacentSwap]
    by_cases h₂ : z = i.succ
    · subst z; simp [adjacentSwap]
    have hn₁ : z.val ≠ i.val := fun e => h₁ (Fin.ext e)
    have hn₂ : z.val ≠ i.val + 1 := fun e => h₂ (Fin.ext e)
    simp [adjacentSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hn₁, hn₂]
  have hn : ¬ (x.val = i.val ∧ y.val = i.val + 1) := fun ⟨a,b⟩ => hne ⟨Fin.ext a, Fin.ext b⟩
  change x.val < y.val at h
  change (adjacentSwap i x).val < (adjacentSwap i y).val
  rw [val_swap, val_swap]
  split_ifs <;> omega

private theorem swapped_standard {n} {w : Shape (n+1)} (T : Tableau w) (i : Fin n)
    (hr : (T.val i.castSucc).1 ≠ (T.val i.succ).1)
    (hc : (T.val i.castSucc).2.val ≠ (T.val i.succ).2.val) :
    IsStandard ((adjacentSwap i).trans T.val) := by
  have avoid (a b : Cell w)
      (h : ¬ ((T.val i.castSucc) = a ∧ (T.val i.succ) = b)) :
      ¬ (T.val.symm a = i.castSucc ∧ T.val.symm b = i.succ) := by
    rintro ⟨ha,hb⟩
    apply h
    exact ⟨ha ▸ T.val.apply_symm_apply a, hb ▸ T.val.apply_symm_apply b⟩
  constructor
  · intro a b hab h
    apply swap_preserves_lt i (T.property.1 a b hab h)
    exact avoid a b (fun ⟨he,hf⟩ => hr (he ▸ hf ▸ hab))
  · intro a b hab h
    apply swap_preserves_lt i (T.property.2 a b hab h)
    exact avoid a b (fun ⟨he,hf⟩ => hc (he ▸ hf ▸ h))

private def axial {n} {w : Shape (n+1)} (i : Fin n) (T : Tableau w) : ℤ :=
  content T i.succ - content T i.castSucc

private def swapped {n} {w : Shape (n+1)} (i : Fin n) (S T : Tableau w) : Prop :=
  ∀ j, S.val j = T.val (adjacentSwap i j)

private theorem swap_cases {n} {w : Shape (n+1)} (hw : Antitone w) (i : Fin n) (T : Tableau w) :
    axial i T ≠ 0 ∧ (axial i T = 1 ∨ axial i T = -1 ∨ ∃ S, swapped i S T) := by
  have crossed (hr : (T.val i.castSucc).1 ≠ (T.val i.succ).1)
      (hc : (T.val i.castSucc).2.val ≠ (T.val i.succ).2.val) : ∃ S, swapped i S T :=
    ⟨⟨_, swapped_standard T i hr hc⟩, fun _ => rfl⟩
  rcases adjacent_cells hw T i with ⟨hr,hc⟩ | ⟨hr,hc⟩ | ⟨hr,hc⟩ | ⟨hr,hc⟩
  · have hv := congrArg Fin.val hr
    have he : axial i T = 1 := by simp only [axial, content]; omega
    exact ⟨by omega, Or.inl he⟩
  · have he : axial i T = -1 := by simp only [axial, content]; omega
    exact ⟨by omega, Or.inr (Or.inl he)⟩
  · refine ⟨?_, Or.inr (Or.inr (crossed hr.ne hc.ne'))⟩
    simp only [axial, content]
    change (T.val i.castSucc).1.val < (T.val i.succ).1.val at hr
    omega
  · refine ⟨?_, Or.inr (Or.inr (crossed hr.ne' hc.ne))⟩
    simp only [axial, content]
    change (T.val i.succ).1.val < (T.val i.castSucc).1.val at hr
    omega

private theorem swapped_symm {n} {w : Shape (n+1)} {i : Fin n} {S T : Tableau w}
    (h : swapped i S T) : swapped i T S := by
  intro j
  simpa only [adjacentSwap, Equiv.swap_apply_self] using (h (adjacentSwap i j)).symm

/-- Consecutive labels cannot sit on the same content diagonal. -/
theorem adjacent_content_ne {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (T : Tableau w) (i : Fin n) : content T i.succ ≠ content T i.castSucc :=
  sub_ne_zero.mp (swap_cases hw i T).1

private theorem swapped_ne {n} {w : Shape (n+1)} {i : Fin n} {S T : Tableau w}
    (h : swapped i S T) : S ≠ T := by
  rintro rfl
  have hi := S.val.injective (h i.castSucc)
  exact i.castSucc_lt_succ.ne (by simpa [adjacentSwap] using hi)

private theorem swapped_unique {n} {w : Shape (n+1)} {i : Fin n} {S U T : Tableau w}
    (hs : swapped i S T) (hu : swapped i U T) : S = U :=
  Subtype.ext (Equiv.ext (fun j => (hs j).trans (hu j).symm))

private theorem swapped_axial {n} {w : Shape (n+1)} {i : Fin n} {S T : Tableau w}
    (h : swapped i S T) : axial i S = -axial i T := by
  have hc (j) : content S j = content T (adjacentSwap i j) := by unfold content; rw [h j]
  unfold axial
  rw [hc, hc]
  simp [adjacentSwap]

private noncomputable def diagWeight {n} {w : Shape (n+1)} (i : Fin n) (T : Tableau w) : ℝ :=
  (axial i T : ℝ)⁻¹

private noncomputable def swapWeight {n} {w : Shape (n+1)} (i : Fin n) (T : Tableau w) : ℝ :=
  Real.sqrt (1 - diagWeight i T ^ 2)

private theorem weights_norm {n} {w : Shape (n+1)} (i : Fin n) (T : Tableau w)
    (hn : axial i T ≠ 0) : diagWeight i T ^ 2 + swapWeight i T ^ 2 = 1 := by
  have ha : (1 : ℝ) ≤ |(axial i T : ℝ)| := by
    rcases lt_or_gt_of_ne hn with h | h
    · rw [abs_of_neg (by exact_mod_cast h)]
      exact_mod_cast (show (1 : ℤ) ≤ -axial i T by omega)
    · rw [abs_of_pos (by exact_mod_cast h)]
      exact_mod_cast (show (1 : ℤ) ≤ axial i T by omega)
  have hb : |diagWeight i T| ≤ 1 := by
    rw [diagWeight, abs_inv]
    exact (inv_le_one₀ (by linarith)).mpr ha
  have hc := abs_le.mp hb
  have hpos : 0 ≤ 1 + diagWeight i T := by linarith [hc.1]
  have hs : 0 ≤ 1 - diagWeight i T ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hpos]
  rw [swapWeight, Real.sq_sqrt hs]
  ring

private theorem generator_entry {n} {w : Shape (n+1)} (i : Fin n) (U T : Tableau w) :
    generator w i U T = if U = T then diagWeight i T else
      if swapped i U T then swapWeight i T else 0 := by
  simp [generator, swapped, swapWeight, diagWeight, axial]

private theorem column_pair {n} {w : Shape (n+1)} {i : Fin n} {S T : Tableau w}
    (h : swapped i S T) (U : Tableau w) :
    generator w i U T = (if U = T then diagWeight i T else 0) +
      (if U = S then swapWeight i T else 0) := by
  rw [generator_entry]
  by_cases hu : U = T
  · subst U; simp [Ne.symm (swapped_ne h)]
  by_cases hv : U = S
  · subst U; simp [hu, h]
  · have hn : ¬ swapped i U T := fun h' => hv (swapped_unique h' h)
    simp [hu, hv, hn]

/-- In Young's orthogonal form an adjacent transposition acts by an involution
on every partition shape.  A column either has a single entry of sign ±1 or
belongs to a two-dimensional reflection block. -/
theorem young_generator_mul_self {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) (i : Fin n) :
    generator w i * generator w i = 1 := by
  classical
  ext U T
  obtain ⟨hn, hcases⟩ := swap_cases hw i T
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hpair : ∃ S, swapped i S T
  · obtain ⟨S, hS⟩ := hpair
    have hT := swapped_symm hS
    have hnST := swapped_ne hS
    have hdiag : diagWeight i S = -diagWeight i T := by
      simp only [diagWeight, swapped_axial hS, Int.cast_neg, inv_neg]
    have hweight : swapWeight i S = swapWeight i T := by
      simp only [swapWeight, hdiag, neg_sq]
    calc
      _ = generator w i U T * diagWeight i T + generator w i U S * swapWeight i T := by
        simp_rw [column_pair hS (U := _)]
        simp [mul_add, mul_ite, Finset.sum_add_distrib]
        exact Or.inl (column_pair hS U)
      _ = _ := by
        rw [column_pair hS U, column_pair hT U, hdiag, hweight]
        by_cases hu : U = T
        · subst U
          simpa [Ne.symm hnST, pow_two] using weights_norm i T hn
        · by_cases hv : U = S
          · subst U; simp [hnST]; ring
          · simp [hu,hv]
  · have one : diagWeight i T = 1 ∨ diagWeight i T = -1 := by
      rcases hcases with h | h | h
      · left; simp [diagWeight,h]
      · right; simp [diagWeight,h]
      · exact (hpair h).elim
    have col (V : Tableau w) :
        generator w i V T = if V = T then diagWeight i T else 0 := by
      have h : ¬ swapped i V T := fun hv => hpair ⟨_,hv⟩
      simp [generator_entry, h]
    calc
      _ = generator w i U T * diagWeight i T := by
        simp_rw [col]
        simp [mul_ite]
        rw [col U]
        split <;> simp
      _ = _ := by
        rw [col U]
        rcases one with h | h <;> by_cases hu : U = T <;> simp [hu,h]

private theorem strict_swap_weight {n} {w : Shape (n+1)} {i : Fin n} {T : Tableau w}
    (h : axial i T ≤ -2 ∨ 2 ≤ axial i T) : swapWeight i T ≠ 0 := by
  have ha : 1 < |(axial i T : ℝ)| := by
    rcases h with h | h
    · rw [abs_of_neg (by exact_mod_cast (show axial i T < 0 by omega))]
      exact_mod_cast (show 1 < -axial i T by omega)
    · rw [abs_of_pos (by exact_mod_cast (show 0 < axial i T by omega))]
      exact_mod_cast (show 1 < axial i T by omega)
  have hd : |diagWeight i T| < 1 := by
    rw [diagWeight, abs_inv]
    exact (inv_lt_one₀ (by linarith)).mpr ha
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hpos : 0 < 1 + diagWeight i T := by linarith
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr hu) hpos]

private theorem descent_swap {n} {w : Shape (n+1)} (hw : Antitone w) (U T : Tableau w)
    (i : Fin n) (hd : U.val.symm (T.val i.succ) < U.val.symm (T.val i.castSucc)) :
    ∃ S, swapped i S T ∧ generator w i S T ≠ 0 := by
  have crossed (hr : (T.val i.castSucc).1 ≠ (T.val i.succ).1)
      (hc : (T.val i.castSucc).2.val ≠ (T.val i.succ).2.val)
      (h : axial i T ≤ -2 ∨ 2 ≤ axial i T) : ∃ S, swapped i S T ∧ generator w i S T ≠ 0 := by
    let S : Tableau w := ⟨_, swapped_standard T i hr hc⟩
    have hs : swapped i S T := fun _ => rfl
    exact ⟨S, hs, by simpa [generator_entry,swapped_ne hs,hs] using strict_swap_weight h⟩
  rcases adjacent_cells hw T i with ⟨hr,hc⟩ | ⟨hr,hc⟩ | ⟨hr,hc⟩ | ⟨hr,hc⟩
  · exact (hd.not_gt (U.property.1 _ _ hr (by omega))).elim
  · exact (hd.not_gt (U.property.2 _ _ (show (T.val i.castSucc).1.val < (T.val i.succ).1.val by omega) hc)).elim
  · apply crossed hr.ne hc.ne'
    left
    change (T.val i.castSucc).1.val < (T.val i.succ).1.val at hr
    simp only [axial,content]
    omega
  · apply crossed hr.ne' hc.ne
    right
    change (T.val i.succ).1.val < (T.val i.castSucc).1.val at hr
    simp only [axial,content]
    omega

private def agreement {n} {w : Shape (n+1)} (U T : Tableau w) : ℤ :=
  ∑ j : Fin (n+1), (j.val : ℤ) * ((U.val.symm (T.val j)).val : ℤ)

private theorem agreement_increases {n} {w : Shape (n+1)} (U : Tableau w) {T S : Tableau w}
    {i : Fin n} (hs : swapped i S T) (hd : U.val.symm (T.val i.succ) < U.val.symm (T.val i.castSucc)) :
    agreement U T < agreement U S := by
  let a : ℤ := (U.val.symm (T.val i.castSucc)).val
  let b : ℤ := (U.val.symm (T.val i.succ)).val
  let k : ℤ := i.val
  have hdiff : agreement U S - agreement U T = a-b := by
    unfold agreement
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : Fin (n+1), ((if j = i.castSucc then k*(b-a) else 0) +
          (if j = i.succ then (k+1)*(a-b) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hs j]
        by_cases hj : j = i.castSucc
        · subst j
          simp [adjacentSwap, i.castSucc_lt_succ.ne, a,b,k]
          ring
        by_cases hj' : j = i.succ
        · subst j
          simp [adjacentSwap, i.castSucc_lt_succ.ne', a,b,k]
          ring
        simp [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hj hj', hj, hj']
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hba : b < a := by
    change (U.val.symm (T.val i.succ)).val < (U.val.symm (T.val i.castSucc)).val at hd
    dsimp [a,b]
    exact_mod_cast hd
  omega

/-- The standard tableaux of one partition are connected by adjacent exchanges
having nonzero coefficients in the registered orthogonal matrices. -/
theorem young_tableaux_connected {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (start target : Tableau w) :
    Relation.ReflTransGen (fun T S : Tableau w => ∃ i : Fin n, T ≠ S ∧ generator w i S T ≠ 0)
      start target := by
  classical
  let step (T S : Tableau w) := ∃ i : Fin n, T ≠ S ∧ generator w i S T ≠ 0
  let choices := Finset.univ.filter (Relation.ReflTransGen step start)
  have hstart : start ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image choices (agreement target) ⟨start,hstart⟩
  have path : Relation.ReflTransGen step start T := (Finset.mem_filter.mp hT).2
  suffices he : T = target by exact he ▸ path
  let f : Fin (n+1) → Fin (n+1) := fun j => target.val.symm (T.val j)
  have hf : Function.Injective f := target.val.symm.injective.comp T.val.injective
  have sorted : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_contra hn
    have hd := lt_of_le_of_ne (le_of_not_gt hn) (fun h => i.castSucc_lt_succ.ne (hf h.symm))
    obtain ⟨S,hs,hg⟩ := descent_swap hw target T i hd
    have reach : Relation.ReflTransGen step start S := path.tail ⟨i,(swapped_ne hs).symm,hg⟩
    have hm := hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,reach⟩)
    exact (not_lt_of_ge hm) (agreement_increases target hs hd)
  have fid : f = id := sorted.eq_id
  exact Subtype.ext (Equiv.ext fun j =>
    target.val.symm.injective (by simpa [f] using congrFun fid j))

/-- Coordinate projections and the adjacent transpositions generate every
matrix unit on a single partition shape. -/
theorem young_full_matrix_algebra {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (A : Subalgebra ℝ (Matrix (Tableau w) (Tableau w) ℝ))
    (hdiag : ∀ T : Tableau w, Matrix.single T T (1 : ℝ) ∈ A)
    (hgen : ∀ i : Fin n, generator w i ∈ A) : A = ⊤ := by
  classical
  have unit (S T : Tableau w) : Matrix.single S T (1 : ℝ) ∈ A := by
    have path := young_tableaux_connected hw T S
    induction path with
    | refl => exact hdiag T
    | @tail V U _ edge ih =>
      obtain ⟨i, _, hne⟩ := edge
      have hentry := A.mul_mem (A.mul_mem (hdiag U) (hgen i)) (hdiag V)
      simp only [Matrix.single_mul_mul_single, one_mul, mul_one] at hentry
      have hstep := A.smul_mem hentry (generator w i U V)⁻¹
      simp only [Matrix.smul_single, smul_eq_mul, inv_mul_cancel₀ hne] at hstep
      simpa using A.mul_mem hstep ih
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Subalgebra.sum_mem
  intro i _
  apply Subalgebra.sum_mem
  intro j _
  simpa [Matrix.smul_single] using A.smul_mem (unit i j) (M i j)

/-- For a product of shapes, isolated tableau projections and the simultaneous
Young generators generate the full product algebra, with its blocks independent. -/
theorem young_full_product_algebra {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → Shape (n+1)) (hw : ∀ l, Antitone (w l))
    (A : Subalgebra ℝ (∀ l, Matrix (Tableau (w l)) (Tableau (w l)) ℝ))
    (hdiag : ∀ l (T : Tableau (w l)), Pi.single l (Matrix.single T T (1 : ℝ)) ∈ A)
    (hgen : ∀ i : Fin n, (fun l => generator (w l) i) ∈ A) : A = ⊤ := by
  classical
  have unit (l : I) (S T : Tableau (w l)) : Pi.single l (Matrix.single S T (1 : ℝ)) ∈ A := by
    have path := young_tableaux_connected (hw l) T S
    induction path with
    | refl => exact hdiag l T
    | @tail V U _ edge ih =>
      obtain ⟨i, _, hne⟩ := edge
      have hentry := A.mul_mem (A.mul_mem (hdiag l U) (hgen i)) (hdiag l V)
      rw [← Pi.single_mul_left, ← Pi.single_mul] at hentry
      simp only [Matrix.single_mul_mul_single, one_mul, mul_one] at hentry
      have hstep := A.smul_mem hentry (generator (w l) i U V)⁻¹
      rw [← Pi.single_smul, Matrix.smul_single] at hstep
      simp only [smul_eq_mul, inv_mul_cancel₀ hne] at hstep
      simpa only [← Pi.single_mul, Matrix.single_mul_single_same, one_mul] using A.mul_mem hstep ih
  apply top_unique
  intro M _
  have block (l : I) : Pi.single l (M l) ∈ A := by
    have hc (S T : Tableau (w l)) : Pi.single l (Matrix.single S T (M l S T)) ∈ A := by
      have h := A.smul_mem (unit l S T) (M l S T)
      simpa only [← Pi.single_smul, Matrix.smul_single, smul_eq_mul, mul_one] using h
    have hsum : (∑ S : Tableau (w l), ∑ T : Tableau (w l),
        Pi.single (M := fun j => Matrix (Tableau (w j)) (Tableau (w j)) ℝ) l
          (Matrix.single S T (M l S T))) = Pi.single l (M l) := by
      funext j
      by_cases hj : j = l
      · subst j
        simp only [Finset.sum_apply, Pi.single_eq_same]
        exact Matrix.sum_sum_single _
      · simp [Finset.sum_apply, Pi.single_eq_of_ne hj]
    rw [← hsum]
    exact A.sum_mem fun S _ => A.sum_mem fun T _ => hc S T
  rw [← Finset.univ_sum_single M]
  exact A.sum_mem fun l _ => block l

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix
open scoped BigOperators Classical

namespace SpanningTreeFormulas
namespace Braid

private abbrev Filling {N : ℕ} (w : Shape N) := Fin N ≃ Cell w

private def contents {N : ℕ} {w : Shape N} (p : Filling w) (j : Fin N) : ℤ :=
  (p j).2.val - ((p j).1.val : ℤ)

/-- The outer entries of three consecutive labels have distinct contents:
the other two rectangle corners would both have to carry the middle label. -/
theorem outer_content_ne {n : ℕ} {w : Shape (n+2)} (hw : Antitone w) (T : Tableau w) (i : Fin n) :
    content T i.succ.succ ≠ content T i.castSucc.castSucc := by
  let a := T.val i.castSucc.castSucc
  let b := T.val i.succ.succ
  have ha : T.val.symm a = i.castSucc.castSucc := T.val.symm_apply_apply _
  have hb : T.val.symm b = i.succ.succ := T.val.symm_apply_apply _
  have middle (c : Cell w) (hl : T.val.symm a < T.val.symm c) (hu : T.val.symm c < T.val.symm b) :
      T.val.symm c = i.succ.castSucc := by
    rw [ha] at hl
    rw [hb] at hu
    change i.val < (T.val.symm c).val at hl
    change (T.val.symm c).val < i.val+1+1 at hu
    apply Fin.ext
    change (T.val.symm c).val = i.val+1
    omega
  intro h
  change (b.2.val : ℤ) - b.1.val = (a.2.val : ℤ) - a.1.val at h
  rcases lt_trichotomy a.1 b.1 with hr | hr | hr
  · have hrow : a.1.val < b.1.val := hr
    have hc : a.2.val < b.2.val := by omega
    have hwidth : (w b.1).val ≤ (w a.1).val := hw hr.le
    let c : Cell w := ⟨a.1, ⟨b.2.val, Nat.lt_of_lt_of_le b.2.isLt hwidth⟩⟩
    let d : Cell w := ⟨b.1, ⟨a.2.val, Nat.lt_trans hc b.2.isLt⟩⟩
    have h₁ := middle c (T.property.1 a c rfl hc) (T.property.2 c b hr rfl)
    have h₂ := middle d (T.property.2 a d hr rfl) (T.property.1 d b rfl hc)
    have he : c = d := T.val.symm.injective (h₁.trans h₂.symm)
    have hrows := congrArg (fun u : Cell w => u.1) he
    change a.1 = b.1 at hrows
    exact hr.ne hrows
  · have hrow := congrArg Fin.val hr
    have hc : a.2.val = b.2.val := by omega
    have he : a = b := Sigma.ext hr ((Fin.heq_ext_iff (by rw [hr])).mpr hc)
    have hf := congrArg Fin.val (ha.symm.trans ((congrArg T.val.symm he).trans hb))
    change i.val = i.val+1+1 at hf
    omega
  · have hrow : b.1.val < a.1.val := hr
    have hc : b.2.val < a.2.val := by omega
    let c : Cell w := ⟨a.1, ⟨b.2.val, Nat.lt_trans hc a.2.isLt⟩⟩
    have bad := lt_trans (T.property.2 b c hr rfl) (T.property.1 c a rfl hc)
    rw [ha,hb] at bad
    change i.val+1+1 < i.val at bad
    omega

private def moved {n} {w : Shape (n+1)} (i : Fin n) (p : Filling w) : Filling w :=
  (adjacentSwap i).trans p

private noncomputable def diff {n} {w : Shape (n+1)} (i : Fin n) (p : Filling w) : ℝ :=
  ((contents p i.succ - contents p i.castSucc : ℤ) : ℝ)

private noncomputable def off (x : ℝ) := Real.sqrt (1 - x⁻¹ ^ 2)

private noncomputable def act {n} {w : Shape (n+1)} (i : Fin n) (F : Filling w → ℝ)
    (p : Filling w) : ℝ := (diff i p)⁻¹ * F p + off (diff i p) * F (moved i p)

private def restrictToStd {N : ℕ} {w : Shape N} (F : Filling w → ℝ) (T : Tableau w) := F T.val

private theorem entry {n} {w : Shape (n+1)} (i : Fin n) (U T : Tableau w) :
    generator w i U T =
      if U = T then (diff i T.val)⁻¹ else if U.val = moved i T.val then off (diff i T.val) else 0 := by
  have he : (∀ j, U.val j = T.val (adjacentSwap i j)) ↔ U.val = moved i T.val :=
    ⟨fun h => Equiv.ext (fun j => h j), fun h j => congrArg (fun p : Filling w => p j) h⟩
  simp only [generator, he, diff, contents, content, off]

private theorem moved_ne {n} {w : Shape (n+1)} (i : Fin n) (p : Filling w) : moved i p ≠ p := by
  intro h
  have he := congrArg (fun t : Filling w => t i.castSucc) h
  have hj := p.injective (show p i.succ = p i.castSucc by simpa [moved,adjacentSwap] using he)
  exact i.castSucc_lt_succ.ne hj.symm

/-- Restriction from all fillings intertwines the formal two-term exchange with
the registered matrix.  A nonstandard target has coefficient zero. -/
private theorem vec_action {n} {w : Shape (n+1)} (hw : Antitone w) (i : Fin n) (F : Filling w → ℝ) :
    (restrictToStd F) ᵥ* (generator w i) = restrictToStd (act i F) := by
  classical
  ext T
  by_cases h : IsStandard (moved i T.val)
  · let S : Tableau w := ⟨moved i T.val, h⟩
    have hn : S ≠ T := fun e => moved_ne i T.val (congrArg Subtype.val e)
    have col (U : Tableau w) : generator w i U T =
        (if U = T then (diff i T.val)⁻¹ else 0) + (if U = S then off (diff i T.val) else 0) := by
      have eu : U.val = moved i T.val ↔ U = S :=
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      rw [entry]
      by_cases h₁ : U = T <;> by_cases h₂ : U = S <;> simp_all
    change (∑ U, F U.val * generator w i U T) = _
    simp_rw [col]
    simp [mul_add, mul_ite, Finset.sum_add_distrib, act, restrictToStd, S, mul_comm]
  · have col (U : Tableau w) : generator w i U T = if U = T then (diff i T.val)⁻¹ else 0 := by
      have hn : U.val ≠ moved i T.val := fun e => h (e ▸ U.property)
      simp only [entry, if_neg hn]
    have hsq := congrArg (fun M : Matrix (Tableau w) (Tableau w) ℝ => M T T)
      (young_generator_mul_self hw i)
    change (generator w i * generator w i) T T = (1 : Matrix _ _ ℝ) T T at hsq
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hsq
    simp_rw [col] at hsq
    simp [mul_ite, col] at hsq
    have hz : off (diff i T.val) = 0 := by
      unfold off
      rw [show (diff i T.val)⁻¹ ^ 2 = 1 by simpa [pow_two] using hsq, sub_self, Real.sqrt_zero]
    change (∑ U, F U.val * generator w i U T) = _
    simp_rw [col]
    simp [mul_ite, act, restrictToStd, hz, mul_comm]

private theorem off_sq {x : ℝ} (hx : 1 ≤ |x|) : off x ^ 2 = 1-x⁻¹^2 := by
  have habs : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact (inv_le_one₀ (by linarith)).mpr hx
  obtain ⟨hl,hu⟩ := abs_le.mp habs
  have hpos : 0 ≤ 1 + x⁻¹ := by linarith
  exact Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hpos])

private theorem int_abs_one {z : ℤ} (hn : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (by exact_mod_cast h)]
    exact_mod_cast (show 1 ≤ -z by omega)
  · rw [abs_of_pos (by exact_mod_cast h)]
    exact_mod_cast (show 1 ≤ z by omega)

private theorem off_neg (x : ℝ) : off (-x) = off x := by simp [off]

private noncomputable def step {B : Type*} (s : B → B) (x : B → ℝ) (f : B → ℝ) (p : B) : ℝ :=
  (x p)⁻¹ * f p + off (x p) * f (s p)

/-- Compare the six final permutations of three labels.  The identity and the
two simple transpositions use ab=c(a+b), with c=1/(x+y); the remaining three
coefficients agree by commutativity. -/
private theorem six_paths {B : Type*} (s t : B → B) (x y : B → ℝ) (f : B → ℝ) (p : B)
    (s₂ : ∀ v, s (s v) = v) (t₂ : ∀ v, t (t v) = v)
    (braid : ∀ v, s (t (s v)) = t (s (t v)))
    (xs : ∀ v, x (s v) = -x v) (ys : ∀ v, y (s v) = x v + y v)
    (xt : ∀ v, x (t v) = x v + y v) (yt : ∀ v, y (t v) = -y v)
    (hx : 1 ≤ |x p|) (hy : 1 ≤ |y p|) (hz : x p + y p ≠ 0) :
    step s x (step t y (step s x f)) p = step t y (step s x (step t y f)) p := by
  have hxn : x p ≠ 0 := fun h => by norm_num [h] at hx
  have hyn : y p ≠ 0 := fun h => by norm_num [h] at hy
  have hc : (x p)⁻¹ * (y p)⁻¹ = (x p + y p)⁻¹ * ((x p)⁻¹ + (y p)⁻¹) := by
    field_simp [hz,hxn,hyn]
    ring
  simp only [step,s₂,t₂,braid,xs,ys,xt,yt,neg_add_cancel_left,add_neg_cancel_right,inv_neg,off_neg]
  linear_combination
    (((x p)⁻¹-(y p)⁻¹)*f p + off (x p)*f (s p) - off (y p)*f (t p))*hc
      + (x p + y p)⁻¹*f p*(off_sq hx) - (x p + y p)⁻¹*f p*(off_sq hy)

private def exchange {N} {w : Shape N} (a b : Fin N) (p : Filling w) : Filling w :=
  (Equiv.swap a b).trans p

private noncomputable def distance {N} {w : Shape N} (a b : Fin N) (p : Filling w) : ℝ :=
  ((contents p b - contents p a : ℤ) : ℝ)

private theorem contents_exchange {N} {w : Shape N} (a b j : Fin N) (v : Filling w) :
    contents (exchange a b v) j = contents v (Equiv.swap a b j) := rfl

private theorem exchange_twice {N} {w : Shape N} (a b : Fin N) (v : Filling w) :
    exchange a b (exchange a b v) = v := by
  apply Equiv.ext
  intro j
  simp only [exchange, Equiv.trans_apply, Equiv.swap_apply_self]

private theorem exchange_braid {N} {w : Shape N} {a b c : Fin N}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (v : Filling w) :
    exchange a b (exchange b c (exchange a b v)) = exchange b c (exchange a b (exchange b c v)) := by
  apply Equiv.ext
  intro j
  by_cases hj₁ : j = a
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne, hab,hac,hbc.symm,hac.symm]
  by_cases hj₂ : j = b
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne, hab,hac,hbc.symm,hac.symm]
  by_cases hj₃ : j = c
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne, hab,hac,hbc.symm,hac.symm]
  simp [exchange, Equiv.swap_apply_of_ne_of_ne, hj₁,hj₂,hj₃]

private theorem filling_braid {N} {w : Shape N} {a b c : Fin N}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (F : Filling w → ℝ) (p : Filling w)
    (hx : 1 ≤ |distance a b p|) (hy : 1 ≤ |distance b c p|) (hz : distance a c p ≠ 0) :
    step (exchange a b) (distance a b)
      (step (exchange b c) (distance b c) (step (exchange a b) (distance a b) F)) p =
    step (exchange b c) (distance b c)
      (step (exchange a b) (distance a b) (step (exchange b c) (distance b c) F)) p := by
  apply six_paths _ _ _ _ _ _ (exchange_twice a b) (exchange_twice b c)
    (exchange_braid hab hbc hac) _ _ _ _ hx hy
  all_goals first
    | (intro v; simp only [distance,contents_exchange,Equiv.swap_apply_left,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,Equiv.swap_apply_of_ne_of_ne hab hac,
        Int.cast_sub]; ring)
    | (convert hz using 1; simp only [distance, Int.cast_sub]; ring)

end Braid

open Braid in
/-- The registered Young matrices obey the braid relation on every partition. -/
theorem young_generator_braid {n : ℕ} {w : Shape (n+2)} (hw : Antitone w) (i : Fin n) :
    generator w i.castSucc * generator w i.succ * generator w i.castSucc =
      generator w i.succ * generator w i.castSucc * generator w i.succ := by
  classical
  apply Matrix.ext_iff_vecMul.mpr
  intro v
  let F (p : Filling w) : ℝ := if h : IsStandard p then v ⟨p,h⟩ else 0
  have hv : restrictToStd F = v := by
    funext T
    simp [restrictToStd,F,T.property]
  rw [← hv]
  simp only [← Matrix.vecMul_vecMul, vec_action hw]
  funext T
  let a := i.castSucc.castSucc
  let b := i.succ.castSucc
  let c := i.succ.succ
  have hab : a ≠ b := (show a < b from Nat.lt_succ_self _).ne
  have hbc : b ≠ c := (show b < c from Nat.lt_succ_self _).ne
  have hac : a ≠ c := (show a < c from Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)).ne
  have hx : 1 ≤ |distance a b T.val| :=
    int_abs_one (sub_ne_zero.mpr (adjacent_content_ne hw T i.castSucc))
  have hy : 1 ≤ |distance b c T.val| :=
    int_abs_one (sub_ne_zero.mpr (adjacent_content_ne hw T i.succ))
  have hz : distance a c T.val ≠ 0 := by
    change ((content T i.succ.succ - content T i.castSucc.castSucc : ℤ) : ℝ) ≠ 0
    exact_mod_cast (sub_ne_zero.mpr (outer_content_ne hw T i))
  exact filling_braid hab hbc hac F T.val hx hy hz

namespace Braid

private theorem disjoint_exchange_commute {N} {w : Shape N} {a b c d : Fin N}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (p : Filling w) :
    exchange a b (exchange c d p) = exchange c d (exchange a b p) := by
  apply Equiv.ext
  intro j
  by_cases ha : j = a
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  by_cases hb : j = b
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  by_cases hc : j = c
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  by_cases hd : j = d
  · subst j
    simp [exchange, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  simp [exchange, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]

private theorem filling_commute {N} {w : Shape N} {a b c d : Fin N}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (F : Filling w → ℝ) (p : Filling w) :
    step (exchange a b) (distance a b) (step (exchange c d) (distance c d) F) p =
      step (exchange c d) (distance c d) (step (exchange a b) (distance a b) F) p := by
  have hfirst : distance a b (exchange c d p) = distance a b p := by
    simp only [distance,contents_exchange,Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  have hsecond : distance c d (exchange a b p) = distance c d p := by
    simp only [distance,contents_exchange,Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  simp only [step,hfirst,hsecond,disjoint_exchange_commute hac had hbc hbd p]
  ring

end Braid

open Braid in
/-- Adjacent exchanges with disjoint pairs of labels commute on every partition. -/
theorem young_generator_commute {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) (i j : Fin n)
    (hgap : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    generator w i * generator w j = generator w j * generator w i := by
  classical
  have distinct : i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧
      i.succ ≠ j.castSucc ∧ i.succ ≠ j.succ := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> have hval := congrArg Fin.val e <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hval <;> omega
  obtain ⟨hac,had,hbc,hbd⟩ := distinct
  apply Matrix.ext_iff_vecMul.mpr
  intro v
  let F (p : Filling w) : ℝ := if h : IsStandard p then v ⟨p,h⟩ else 0
  have hv : restrictToStd F = v := by
    funext T
    simp [restrictToStd,F,T.property]
  rw [← hv]
  simp only [← Matrix.vecMul_vecMul, vec_action hw]
  funext T
  exact (filling_commute hac had hbc hbd F T.val).symm

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped Classical

namespace SpanningTreeFormulas

private theorem consecutive_braid {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) (i j : Fin n)
    (h : i.val+1 = j.val) :
    generator w i * generator w j * generator w i =
      generator w j * generator w i * generator w j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext h
    simpa only [hi,hj] using young_generator_braid hw k

private theorem cube_from_braid {T : Type*} [Fintype T] [DecidableEq T]
    (a b : Matrix T T ℝ) (ha : a*a=1) (hb : b*b=1) (braid : a*b*a=b*a*b) :
    (a*b)^3 = 1 := by
  calc
    (a*b)^3 = (a*b*a)*(b*a*b) := by noncomm_ring
    _ = (b*a*b)*(b*a*b) := by rw [braid]
    _ = b*(a*(b*b)*a)*b := by noncomm_ring
    _ = 1 := by rw [hb,mul_one,ha,mul_one,hb]

/-- The registered square-root matrices satisfy every relation in the type A presentation. -/
theorem young_liftable {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A n) (generator w) := by
  intro i j
  change (generator w i * generator w j) ^
    (if i=j then 1 else if j.val+1=i.val ∨ i.val+1=j.val then 3 else 2) = 1
  by_cases he : i=j
  · subst j
    simp [young_generator_mul_self hw]
  rw [if_neg he]
  by_cases near : j.val+1=i.val ∨ i.val+1=j.val
  · rw [if_pos near]
    apply cube_from_braid _ _ (young_generator_mul_self hw i) (young_generator_mul_self hw j)
    rcases near with h | h
    · exact (consecutive_braid hw j i h).symm
    · exact consecutive_braid hw i j h
  · rw [if_neg near]
    have neq : i.val ≠ j.val := fun h => he (Fin.ext h)
    have comm := young_generator_commute hw i j (by omega)
    let a := generator w i
    let b := generator w j
    change a*b=b*a at comm
    calc
      (a*b)^2 = a*(b*a)*b := by noncomm_ring
      _ = a*(a*b)*b := by rw [← comm]
      _ = (a*a)*(b*b) := by noncomm_ring
      _ = 1 := by simp [a,b,young_generator_mul_self hw]

noncomputable def youngRepresentation {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n+1)))) :
    Equiv.Perm (Fin (n+1)) →* Matrix (Tableau w) (Tableau w) ℝ :=
  cs.lift ⟨generator w, young_liftable hw⟩

theorem youngRepresentation_swap {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n+1))))
    (hs : ∀ i, cs.simple i = adjacentSwap i) (i : Fin n) :
    youngRepresentation hw cs (adjacentSwap i) = generator w i := by
  rw [← hs i]
  exact cs.lift_apply_simple (young_liftable hw) i

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped Classical BigOperators

namespace SpanningTreeFormulas

private def boxCoords {n : ℕ} {w : Shape n} (c : Cell w) : ℕ × ℕ :=
  (c.1.val, c.2.val)

private theorem coords_injective {n : ℕ} {w : Shape n} :
    Function.Injective (boxCoords (w := w)) := by
  rintro ⟨r, c⟩ ⟨s, d⟩ he
  obtain ⟨hrs, hcd⟩ := Prod.mk.inj he
  obtain rfl : r = s := Fin.ext hrs
  obtain rfl : c = d := Fin.ext hcd
  rfl

/-- The location of a label, expressed independently of its shape. -/
def tableauPosition {n : ℕ} {w : Shape n} (T : Tableau w) (i : Fin n) : ℕ × ℕ :=
  boxCoords (T.val i)

private theorem pos_injective {n : ℕ} {w : Shape n} (T : Tableau w) :
    Function.Injective (tableauPosition T) := coords_injective.comp T.val.injective

/-- A cell strictly northwest of the current label exists and carries an earlier label. -/
private theorem earlier_at {n : ℕ} {w : Shape n} (hw : Antitone w) (T : Tableau w)
    (i : Fin n) (r c : ℕ) (hr : r < (tableauPosition T i).1)
    (hc : c < (tableauPosition T i).2) : ∃ j < i, tableauPosition T j = (r,c) := by
  let a := T.val i
  change r < a.1.val at hr
  change c < a.2.val at hc
  let row : Fin n := ⟨r, lt_trans hr a.1.isLt⟩
  have rlt : row < a.1 := hr
  have bound : a.2.val < (w row).val := lt_of_lt_of_le a.2.isLt (hw rlt.le)
  let x : Cell w := ⟨row, ⟨c, lt_trans hc bound⟩⟩
  let y : Cell w := ⟨row, ⟨a.2.val, bound⟩⟩
  refine ⟨T.val.symm x, ?_, ?_⟩
  · have hxy := T.property.1 x y rfl hc
    have hya := T.property.2 y a rlt rfl
    simpa [a] using hxy.trans hya
  · unfold tableauPosition
    rw [Equiv.apply_symm_apply]
    rfl

/-- Equal content sequences force equal positions one label at a time, even across shapes. -/
theorem positions_of_equal_contents {n : ℕ} {v w : Shape n} (hv : Antitone v) (hw : Antitone w)
    (T : Tableau v) (U : Tableau w) (h : ∀ i, content T i = content U i) :
    ∀ i, tableauPosition T i = tableauPosition U i := by
  intro i
  induction i using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)) with
  | h i ih =>
    let a := tableauPosition T i
    let b := tableauPosition U i
    have hc := h i
    change (a.2 : ℤ) - a.1 = (b.2 : ℤ) - b.1 at hc
    have noNW : ¬ a.1 < b.1 := by
      intro hr
      have hcol : a.2 < b.2 := by omega
      obtain ⟨j,hj,hpos⟩ := earlier_at hw U i a.1 a.2 hr hcol
      exact hj.ne (pos_injective T ((ih j hj).trans hpos))
    have noSE : ¬ b.1 < a.1 := by
      intro hr
      have hcol : b.2 < a.2 := by omega
      obtain ⟨j,hj,hpos⟩ := earlier_at hv T i b.1 b.2 hr hcol
      exact hj.ne (pos_injective U ((ih j hj).symm.trans hpos))
    change a = b
    exact Prod.ext (by omega) (by omega)

private theorem width_le_of_positions {n : ℕ} {v w : Shape n}
    (T : Tableau v) (U : Tableau w) (h : ∀ i, tableauPosition T i = tableauPosition U i)
    (r : Fin n) : v r ≤ w r := by
  by_contra! hr
  let cell : Cell v := ⟨r, ⟨(w r).val, hr⟩⟩
  let j := T.val.symm cell
  have hp := h j
  have hpT : tableauPosition T j = (r.val, (w r).val) := by
    unfold tableauPosition
    rw [show T.val j = cell from T.val.apply_symm_apply _]
    rfl
  rw [hpT] at hp
  obtain ⟨hrow,hcol⟩ := Prod.mk.inj hp
  have er : r = (U.val j).1 := Fin.ext hrow
  have hb := (U.val j).2.isLt
  have hwid := congrArg (fun s => (w s).val) er
  omega

/-- Partition shapes and their standard tableaux are distinguished by the sequence of contents. -/
theorem shape_of_equal_contents {n : ℕ} {v w : Shape n} (hv : Antitone v) (hw : Antitone w)
    (T : Tableau v) (U : Tableau w) (h : ∀ i, content T i = content U i) : v = w := by
  have hp := positions_of_equal_contents hv hw T U h
  funext r
  exact le_antisymm (width_le_of_positions T U hp r)
    (width_le_of_positions U T (fun i => (hp i).symm) r)

theorem tableau_of_equal_contents {n : ℕ} {w : Shape n} (hw : Antitone w)
    (T U : Tableau w) (h : ∀ i, content T i = content U i) : T = U := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact coords_injective (positions_of_equal_contents hw hw T U h i)

noncomputable def contentMatrix {n : ℕ} (w : Shape n) (i : Fin n) : Matrix (Tableau w) (Tableau w) ℝ :=
  Matrix.diagonal fun T => (content T i : ℝ)

/-- Adjacent Young generators exchange consecutive content operators, with an identity correction. -/
theorem content_exchange {n : ℕ} (w : Shape (n+1)) (hw : Antitone w) (i : Fin n) :
    contentMatrix w i.succ * generator w i - generator w i * contentMatrix w i.castSucc = 1 := by
  classical
  ext U T
  simp only [Matrix.sub_apply, contentMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : U = T
  · subst T
    rw [Matrix.one_apply_eq]
    have hg : generator w i U U = ((content U i.succ : ℝ) - content U i.castSucc)⁻¹ := by
      simp [generator]
    rw [hg]
    have hz : (content U i.succ : ℝ) - (content U i.castSucc : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (adjacent_content_ne hw U i)
    rw [mul_comm _ (content U i.castSucc : ℝ), ← sub_mul, mul_inv_cancel₀ hz]
  · rw [Matrix.one_apply_ne he]
    by_cases hs : ∀ j, U.val j = T.val (adjacentSwap i j)
    · have hc : content U i.succ = content T i.castSucc := by
        have hl : U.val i.succ = T.val i.castSucc := by
          simpa only [adjacentSwap, Equiv.swap_apply_right] using hs i.succ
        exact congrArg (fun c : Cell w => (c.2.val : ℤ) - c.1.val) hl
      rw [hc, mul_comm]
      exact sub_self _
    · simp [generator, he, hs]

/-- The Jucys--Murphy recursion for the content diagonal operators of a partition. -/
theorem content_recursion {n : ℕ} (w : Shape (n+1)) (hw : Antitone w) (i : Fin n) :
    contentMatrix w i.succ =
      generator w i * contentMatrix w i.castSucc * generator w i + generator w i := by
  have he := congrArg (fun M : Matrix (Tableau w) (Tableau w) ℝ => M * generator w i)
    (content_exchange w hw i)
  simp only [sub_mul, Matrix.mul_assoc (contentMatrix w i.succ),
    young_generator_mul_self hw i, mul_one, one_mul] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

private theorem first_content {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) (T : Tableau w) :
    content T 0 = 0 := by
  let a := T.val 0
  have first : ∀ c : Cell w, ¬ T.val.symm c < T.val.symm a := by simp [a]
  have hrow : a.1.val = 0 := by
    by_contra! h
    have hz : (0 : Fin (n+1)) < a.1 := Nat.pos_of_ne_zero h
    let c : Cell w := ⟨0, ⟨a.2.val, lt_of_lt_of_le a.2.isLt (hw hz.le)⟩⟩
    exact first c (T.property.2 c a hz rfl)
  have hcol : a.2.val = 0 := by
    by_contra! h
    let c : Cell w := ⟨a.1, ⟨0, lt_of_le_of_lt (Nat.zero_le _) a.2.isLt⟩⟩
    exact first c (T.property.1 c a rfl (Nat.pos_of_ne_zero h))
  change (a.2.val : ℤ) - a.1.val = 0
  simp [hrow,hcol]

/-- Every content operator is in the algebra generated by the adjacent exchanges. -/
theorem contentMatrix_mem {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (A : Subalgebra ℝ (Matrix (Tableau w) (Tableau w) ℝ))
    (hA : ∀ i, generator w i ∈ A) (i : Fin (n+1)) : contentMatrix w i ∈ A := by
  induction i using Fin.induction with
  | zero =>
    have hz : contentMatrix w 0 = 0 := by
      apply Matrix.ext
      intro T U
      simp [contentMatrix, Matrix.diagonal_apply, first_content hw]
    rw [hz]
    exact A.zero_mem
  | succ i ih =>
    rw [content_recursion w hw i]
    exact A.add_mem (A.mul_mem (A.mul_mem (hA i) ih) (hA i)) (hA i)

/-- Finite interpolation makes a point mass from any separating family of coordinates. -/
theorem point_mass_mem {V J : Type*} [Fintype V] [DecidableEq V]
    (D : Subalgebra ℝ (V → ℝ)) (c : J → V → ℝ) (hc : ∀ j, c j ∈ D)
    (sep : ∀ x y : V, x ≠ y → ∃ j, c j x ≠ c j y) (x : V) : Pi.single x 1 ∈ D := by
  classical
  let f (y : {z : V // z ≠ x}) := Classical.choose (sep x y.val (Ne.symm y.property))
  let factor (y : {z : V // z ≠ x}) : V → ℝ :=
    (c (f y) x - c (f y) y.val)⁻¹ • (c (f y) - algebraMap ℝ (V → ℝ) (c (f y) y.val))
  have inD (y) : factor y ∈ D := D.smul_mem (D.sub_mem (hc _) (D.algebraMap_mem _)) _
  have mass : (∏ y, factor y) = Pi.single x 1 := by
    funext z
    rw [Finset.prod_apply]
    by_cases he : z = x
    · subst z
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro y _
      have hn := Classical.choose_spec (sep x y.val (Ne.symm y.property))
      change (c (f y) x - c (f y) y.val)⁻¹ * (c (f y) x - c (f y) y.val) = 1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hn)
    · rw [Pi.single_eq_of_ne he]
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨z,he⟩ : {z : V // z ≠ x}))
      simp [factor, Algebra.algebraMap_eq_smul_one]
  rw [← mass]
  exact D.prod_mem (fun y _ => inD y)

theorem tableau_projector_mem {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (A : Subalgebra ℝ (Matrix (Tableau w) (Tableau w) ℝ)) (hA : ∀ i, generator w i ∈ A)
    (T : Tableau w) : Matrix.single T T 1 ∈ A := by
  let D := A.comap (Matrix.diagonalAlgHom (n := Tableau w) (α := ℝ) ℝ)
  let c (i : Fin (n+1)) (U : Tableau w) : ℝ := content U i
  have hc (i) : c i ∈ D := contentMatrix_mem hw A hA i
  have sep (U V : Tableau w) (h : U ≠ V) : ∃ j, c j U ≠ c j V := by
    by_contra! he
    apply h
    apply tableau_of_equal_contents hw
    intro j
    have e : (content U j : ℝ) = (content V j : ℝ) := he j
    exact_mod_cast e
  rw [← Matrix.diagonal_single]
  exact point_mass_mem D c hc sep T

theorem young_generators_generate {n : ℕ} {w : Shape (n+1)} (hw : Antitone w)
    (A : Subalgebra ℝ (Matrix (Tableau w) (Tableau w) ℝ))
    (hA : ∀ i, generator w i ∈ A) : A = ⊤ :=
  young_full_matrix_algebra hw A (tableau_projector_mem hw A hA) hA

private noncomputable def jointDiagonal {I : Type} {n : ℕ} (w : I → Shape (n+1)) :
    ((a : Σ l, Tableau (w l)) → ℝ) →ₐ[ℝ] (∀ l, Matrix (Tableau (w l)) (Tableau (w l)) ℝ) :=
  AlgHom.pi fun l => (Matrix.diagonalAlgHom (n := Tableau (w l)) (α := ℝ) ℝ).comp
    (AlgHom.pi fun t => Pi.evalAlgHom ℝ (fun _ : Σ l, Tableau (w l) => ℝ) ⟨l,t⟩)

/-- In a family of different partition shapes, a polynomial in the simultaneous content
operators isolates a single tableau in a single block. -/
theorem joint_projector_mem {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (w : I → Shape (n+1))
    (hw : ∀ l, Antitone (w l)) (hi : Function.Injective w)
    (A : Subalgebra ℝ (∀ l, Matrix (Tableau (w l)) (Tableau (w l)) ℝ))
    (hg : ∀ i : Fin n, (fun l => generator (w l) i) ∈ A) (l : I) (T : Tableau (w l)) :
    Pi.single l (Matrix.single T T (1 : ℝ)) ∈ A := by
  let D := A.comap (jointDiagonal w)
  let c (i : Fin (n+1)) (p : Σ l, Tableau (w l)) : ℝ := content p.2 i
  have hd (i) : c i ∈ D := by
    change (fun l => contentMatrix (w l) i) ∈ A
    induction i using Fin.induction with
    | zero =>
      have hz : (fun l => contentMatrix (w l) 0) = 0 := by
        funext s
        apply Matrix.ext
        intro U V
        simp [contentMatrix, Matrix.diagonal_apply, first_content (hw s)]
      rw [hz]
      exact A.zero_mem
    | succ i ih =>
      have eqn : (fun l => contentMatrix (w l) i.succ) =
          (fun l => generator (w l) i) * (fun l => contentMatrix (w l) i.castSucc) *
            (fun l => generator (w l) i) + (fun l => generator (w l) i) :=
        funext fun l => content_recursion (w l) (hw l) i
      rw [eqn]
      exact A.add_mem (A.mul_mem (A.mul_mem (hg i) ih) (hg i)) (hg i)
  have sep : ∀ x y, x ≠ y → ∃ j, c j x ≠ c j y := by
    rintro ⟨r,U⟩ ⟨s,V⟩ h
    by_contra! he
    have same (j) : content U j = content V j := by
      have eqn : (content U j : ℝ) = (content V j : ℝ) := he j
      exact_mod_cast eqn
    obtain rfl : r = s := hi (shape_of_equal_contents (hw r) (hw s) U V same)
    exact h (congrArg (Sigma.mk r) (tableau_of_equal_contents (hw r) U V same))
  have hm := point_mass_mem D c hd sep (⟨l,T⟩ : Σ s, Tableau (w s))
  change jointDiagonal w (Pi.single ⟨l,T⟩ 1) ∈ A at hm
  convert! hm using 1
  funext s
  by_cases h : s = l
  · subst s
    rw [Pi.single_eq_same, ← Matrix.diagonal_single]
    apply congrArg Matrix.diagonal
    funext U
    by_cases h : U = T <;> simp [h]
  · rw [Pi.single_eq_of_ne h]
    apply Matrix.ext
    intro U V
    simp [jointDiagonal, Matrix.diagonal_apply, h]

/-- The actual adjacent generators generate the entire product of the Young matrix blocks. -/
theorem young_generators_generate_product {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (w : I → Shape (n+1)) (hw : ∀ l, Antitone (w l)) (hi : Function.Injective w)
    (A : Subalgebra ℝ (∀ l, Matrix (Tableau (w l)) (Tableau (w l)) ℝ))
    (hg : ∀ i : Fin n, (fun l => generator (w l) i) ∈ A) : A = ⊤ :=
  young_full_product_algebra w hw A (joint_projector_mem w hw hi A hg) hg

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- The sole partition omitted by the product in the registered permutohedron formula. -/
def oneRow (N : ℕ) : Shape N :=
  fun r => if r.val = 0 then ⟨N, Nat.lt_succ_self N⟩ else 0

theorem oneRow_antitone (N : ℕ) : Antitone (oneRow N) := by
  intro i j hij
  by_cases h : j.val = 0
  · have he : i.val = 0 := by change i.val ≤ j.val at hij; omega
    simp [oneRow, h, he]
  · simp [oneRow, h]

private theorem row_zero {n : ℕ} (c : Cell (oneRow (n+1))) : c.1 = 0 := by
  apply Fin.ext
  by_contra hn
  have bound := c.2.isLt
  have he : c.1 ≠ 0 := fun h => hn (congrArg Fin.val h)
  simp [oneRow, he] at bound

private def oneRowCells (n : ℕ) : Fin (n+1) ≃ Cell (oneRow (n+1)) where
  toFun j := ⟨0, ⟨j.val, by simpa [oneRow] using j.isLt⟩⟩
  invFun c := ⟨c.2.val, lt_of_lt_of_le c.2.isLt (Nat.le_of_lt_succ (oneRow (n+1) c.1).isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r,c⟩
    obtain rfl : r = 0 := row_zero (⟨r,c⟩ : Cell (oneRow (n+1)))
    rfl

def oneRowTableau (n : ℕ) : Tableau (oneRow (n+1)) :=
  ⟨oneRowCells n, by
    constructor
    · intro a b _ hab
      exact hab
    · intro a b h _
      rw [row_zero a, row_zero b] at h
      exact (lt_irrefl _ h).elim⟩

theorem oneRowTableau_unique (n : ℕ) (U : Tableau (oneRow (n+1))) : U = oneRowTableau n := by
  let f : Fin (n+1) → Fin (n+1) := fun i => U.val.symm ((oneRowCells n) i)
  have hm : StrictMono f := fun _ _ hij => U.property.1 _ _ rfl hij
  have hid := hm.eq_id
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact U.val.symm.injective (by simpa [f, oneRowTableau] using (congrFun hid i).symm)

theorem oneRowTableau_card (n : ℕ) : Nat.card (Tableau (oneRow (n+1))) = 1 := by
  let : Unique (Tableau (oneRow (n+1))) := ⟨⟨oneRowTableau n⟩, oneRowTableau_unique n⟩
  exact Nat.card_unique

theorem oneRow_generator {n : ℕ} (i : Fin n) : generator (oneRow (n+1)) i = 1 := by
  apply Matrix.ext
  intro U T
  rw [oneRowTableau_unique n U, oneRowTableau_unique n T, Matrix.one_apply_eq]
  have hc (j : Fin (n+1)) : content (oneRowTableau n) j = (j.val : ℤ) := by
    simp [oneRowTableau, oneRowCells, content]
  simp [generator, hc, Fin.val_succ, Fin.val_castSucc]

theorem partition_eq_oneRow_or_nontrivial {n : ℕ} (w : Shape (n+1)) (hw : Antitone w)
    (hsize : ∑ i, (w i).val = n+1) :
    w = oneRow (n+1) ∨ w ∈ nontrivialShapes n := by
  by_cases h : (w 0).val < n+1
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hsize, h⟩)
  · left
    have hzero : (w 0).val = n+1 := by have := (w 0).isLt; omega
    have he := Finset.sum_erase_add Finset.univ (fun i : Fin (n+1) => (w i).val) (Finset.mem_univ 0)
    rw [hsize, hzero] at he
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), (w i).val = 0 := by omega
    funext r
    apply Fin.ext
    by_cases hr : r = 0
    · subst r
      simpa [oneRow] using hzero
    · have ne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (w i).val)).mp hrest r
        (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)
      simpa [oneRow, ne] using hz

theorem oneRow_size (n : ℕ) : ∑ i, (oneRow (n+1) i).val = n+1 := by
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · simp [oneRow]
  · intro i _ hi
    simp [oneRow, hi]
  · simp

abbrev regularShape {n : ℕ} : Option ↥(nontrivialShapes n) → Shape (n+1)
  | none => oneRow (n+1)
  | some w => w.val

theorem regularShape_antitone {n : ℕ} (a : Option ↥(nontrivialShapes n)) :
    Antitone (regularShape a) := by
  cases a with
  | none => exact oneRow_antitone _
  | some w => exact (Finset.mem_filter.mp w.property).2.1

theorem regularShape_size {n : ℕ} (a : Option ↥(nontrivialShapes n)) :
    ∑ i, (regularShape a i).val = n+1 := by
  cases a with
  | none => exact oneRow_size _
  | some w => exact (Finset.mem_filter.mp w.property).2.2.1

theorem regularShape_injective (n : ℕ) : Function.Injective (regularShape (n := n)) := by
  have ne (w : ↥(nontrivialShapes n)) : w.val ≠ oneRow (n+1) := by
    have h := (Finset.mem_filter.mp w.property).2.2.2
    intro he
    rw [he] at h
    simp [oneRow] at h
  intro a b he
  cases a <;> cases b
  · rfl
  · exact (ne _ he.symm).elim
  · exact (ne _ he).elim
  · exact congrArg some (Subtype.ext he)

noncomputable def regularShapeEquiv (n : ℕ) :
    Option ↥(nontrivialShapes n) ≃ {w : Shape (n+1) // Antitone w ∧ ∑ i, (w i).val = n+1} :=
  Equiv.ofBijective (fun a => ⟨regularShape a,regularShape_antitone a,regularShape_size a⟩) ⟨
    fun _ _ h => regularShape_injective n (congrArg Subtype.val h),
    fun w => by
      obtain h | h := partition_eq_oneRow_or_nontrivial w.val w.property.1 w.property.2
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some ⟨w.val,h⟩,rfl⟩⟩

end SpanningTreeFormulas
end

section
open Matrix Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas.Regular

variable {G Λ : Type*} [Group G] [Fintype G] [Fintype Λ]
variable {T : Λ → Type*} [∀ l, Fintype (T l)] [∀ l, DecidableEq (T l)]

/-- Each row of a representing matrix labels one copy of its representation. -/
abbrev CoeffIndex (T : Λ → Type*) := Σ p : Σ l, T l, T p.1

variable (ρ : ∀ l, G →* Matrix (T l) (T l) ℝ)

/-- All matrix coefficients as functions on the group. -/
def coeffMatrix : Matrix G (CoeffIndex T) ℝ :=
  fun g p => ρ p.1.1 g p.1.2 p.2

/-- Inverse Fourier transform, in the opposite direction to the coefficient matrix. -/
noncomputable def dualMatrix : Matrix (CoeffIndex T) G ℝ :=
  fun p h => ((Fintype.card (T p.1.1) : ℝ) / Fintype.card G) *
    ρ p.1.1 h⁻¹ p.2 p.1.2

/-- The regular character equals the dimension-weighted sum of the given characters. -/
def HasRegularCharacter : Prop := ∀ g : G,
  ∑ l, (Fintype.card (T l) : ℝ) * (ρ l g).trace =
    if g = 1 then (Fintype.card G : ℝ) else 0

theorem coeffIndex_card (hc : HasRegularCharacter ρ) :
    Fintype.card G = Fintype.card (CoeffIndex T) := by
  have h := hc 1
  simp only [map_one, Matrix.trace_one] at h
  have hd : Fintype.card G = ∑ l, Fintype.card (T l) * Fintype.card (T l) := by
    exact_mod_cast h.symm
  rw [hd]
  simp only [CoeffIndex, Fintype.card_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  change _ = ∑ _ : T l, Fintype.card (T l)
  simp

theorem coeff_mul_dual (hc : HasRegularCharacter ρ) :
    coeffMatrix ρ * dualMatrix ρ = 1 := by
  classical
  ext g h
  rw [Matrix.mul_apply]
  change ∑ p : CoeffIndex T, ρ p.1.1 g p.1.2 p.2 *
    (((Fintype.card (T p.1.1) : ℝ) / Fintype.card G) * ρ p.1.1 h⁻¹ p.2 p.1.2) = _
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  calc
    _ = ∑ l, (Fintype.card (T l) : ℝ) * (ρ l (g*h⁻¹)).trace / Fintype.card G := by
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul, Matrix.trace, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [← Finset.sum_div, hc]
      by_cases he : g = h
      · subst h
        simp [Fintype.card_ne_zero]
      · simp [he, mul_inv_eq_one]

theorem dual_mul_coeff (hc : HasRegularCharacter ρ) :
    dualMatrix ρ * coeffMatrix ρ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ (coeffIndex_card ρ hc)).mp (coeff_mul_dual ρ hc)

noncomputable def rightMove (s : G) : Matrix G G ℝ :=
  fun g h => if g * s = h then 1 else 0

/-- Right translation of the matrix coefficients acts by the representing matrix,
once for each possible row index. -/
theorem rightMove_coeff (s : G) :
    rightMove s * coeffMatrix ρ = coeffMatrix ρ *
      Matrix.blockDiagonal' (fun p : Σ l, T l => ρ p.1 s) := by
  classical
  ext g p
  obtain ⟨q,b⟩ := p
  have left : (rightMove s * coeffMatrix ρ) g ⟨q,b⟩ = ρ q.1 (g*s) q.2 b := by
    rw [Matrix.mul_apply]
    calc
      _ = rightMove s g (g*s) * coeffMatrix ρ (g*s) ⟨q,b⟩ := by
        apply Fintype.sum_eq_single (g*s)
        intro h hh
        simp [rightMove, Ne.symm hh]
      _ = _ := by simp [rightMove, coeffMatrix]
  rw [left, map_mul, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
  symm
  rw [Fintype.sum_eq_single q]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro q' hq
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hq, mul_zero]

/-- The explicit matrix-coefficient change of basis works for every group element
simultaneously. The weighted character identity supplies both inverse identities. -/
theorem regular_fourier_decomposition (hc : HasRegularCharacter ρ) :
    coeffMatrix ρ * dualMatrix ρ = 1 ∧ dualMatrix ρ * coeffMatrix ρ = 1 ∧
    ∀ s : G, dualMatrix ρ * rightMove s * coeffMatrix ρ =
      Matrix.blockDiagonal' (fun p : Σ l, T l => ρ p.1 s) := by
  refine ⟨coeff_mul_dual ρ hc, dual_mul_coeff ρ hc, fun s => ?_⟩
  rw [Matrix.mul_assoc, rightMove_coeff, ← Matrix.mul_assoc, dual_mul_coeff ρ hc, one_mul]

end SpanningTreeFormulas.Regular



namespace SpanningTreeFormulas.DiagramBridge

open OMA.S_mo_506164

private def cellEmbedding {n} (w : Shape n) : Cell w ↪ ℕ × ℕ where
  toFun a := (a.1.val, a.2.val)
  inj' := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    have hr : i = u := Fin.ext (congrArg Prod.fst h)
    subst u
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))

/-- The usual downwards closed Young diagram attached to a registered shape. -/
def diagram {n} (w : Shape n) (hw : Antitone w) : YoungDiagram where
  cells := univ.map (cellEmbedding w)
  isLowerSet := by
    rintro ⟨u,v⟩ ⟨r,s⟩ h hu
    obtain ⟨⟨i,j⟩, _, hp⟩ := Finset.mem_map.mp hu
    change (i.val, j.val) = (u,v) at hp
    cases hp
    obtain ⟨hr,hc⟩ := Prod.mk_le_mk.mp h
    let row : Fin n := ⟨r, hr.trans_lt i.isLt⟩
    have len : (w i).val ≤ (w row).val := hw (show row ≤ i from hr)
    let cell : Cell w := ⟨row, ⟨s, (hc.trans_lt j.isLt).trans_le len⟩⟩
    exact Finset.mem_map.mpr ⟨cell, mem_univ _, rfl⟩

/-- Mapping a box preserves its row and column literally. -/
noncomputable def cellEquiv {n} (w : Shape n) (hw : Antitone w) :
    Cell w ≃ ↥(diagram w hw).cells :=
  Equiv.ofBijective (fun a => ⟨cellEmbedding w a, Finset.mem_map.mpr ⟨a, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (cellEmbedding w).injective (congrArg Subtype.val h), fun b => by
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp b.property
      exact ⟨a, Subtype.ext ha⟩⟩

theorem cellEquiv_coord {n} (w : Shape n) (hw : Antitone w) (a : Cell w) :
    (cellEquiv w hw a).val = (a.1.val, a.2.val) := rfl

private theorem cellEquiv_back {n} (w : Shape n) (hw : Antitone w) (a : ↥(diagram w hw).cells) :
    (((cellEquiv w hw).symm a).1.val, ((cellEquiv w hw).symm a).2.val) = a.val := by
  exact congrArg Subtype.val ((cellEquiv w hw).apply_symm_apply a)

theorem diagram_card {n} (w : Shape n) (hw : Antitone w) :
    (diagram w hw).card = ∑ i, (w i).val := by
  calc
    _ = Fintype.card (Cell w) := by simpa using (Fintype.card_congr (cellEquiv w hw)).symm
    _ = _ := by simp [Cell, Fintype.card_sigma]

private theorem diagram_mem {n} (w : Shape n) (hw : Antitone w) (i j : ℕ) :
    (i,j) ∈ diagram w hw ↔ ∃ h : i < n, j < (w ⟨i,h⟩).val := by
  change (i,j) ∈ univ.map (cellEmbedding w) ↔ _
  constructor
  · intro h
    obtain ⟨⟨r,c⟩,_,hp⟩ := Finset.mem_map.mp h
    change (r.val,c.val) = (i,j) at hp
    cases hp
    exact ⟨r.isLt,c.isLt⟩
  · rintro ⟨h,hj⟩
    exact Finset.mem_map.mpr ⟨⟨⟨i,h⟩,⟨j,hj⟩⟩, mem_univ _, rfl⟩

theorem diagram_rowLen {n} (w : Shape n) (hw : Antitone w) (i : Fin n) :
    (diagram w hw).rowLen i.val = (w i).val := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, diagram_mem]
  exact ⟨fun ⟨_,hj⟩ => hj, fun hj => ⟨i.isLt,hj⟩⟩

private theorem row_bound (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact card_le_card (Finset.filter_subset _ _)

private theorem col_bound (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact card_le_card (Finset.filter_subset _ _)

private def rowsOf {n} (μ : YoungDiagram) (h : μ.card = n) : Shape n :=
  fun i => ⟨μ.rowLen i.val, Nat.lt_succ_of_le ((row_bound μ _).trans_eq h)⟩

private theorem rowsOf_anti {n} (μ : YoungDiagram) (h : μ.card = n) :
    Antitone (rowsOf μ h) := fun _ _ hij => μ.rowLen_anti _ _ hij

private theorem diagram_rowsOf {n} (μ : YoungDiagram) (h : μ.card = n) :
    diagram (rowsOf μ h) (rowsOf_anti μ h) = μ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [diagram_mem]
  constructor
  · rintro ⟨_,hj⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  · intro hc
    exact ⟨((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le (col_bound μ j)).trans_eq h,
      YoungDiagram.mem_iff_lt_rowLen.mp hc⟩

noncomputable def shapeEquiv (n : ℕ) :
    { w : Shape n // Antitone w ∧ (∑ i, (w i).val) = n } ≃
      { μ : YoungDiagram // μ.card = n } where
  toFun w := ⟨diagram w.val w.property.1, (diagram_card _ _).trans w.property.2⟩
  invFun μ := ⟨rowsOf μ.val μ.property, rowsOf_anti _ _, by
    rw [← diagram_card _ (rowsOf_anti μ.val μ.property), diagram_rowsOf, μ.property]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    exact Fin.ext (diagram_rowLen w.val w.property.1 i)
  right_inv μ := Subtype.ext (diagram_rowsOf μ.val μ.property)

/-- The fields are those of Tau Ceti's StandardYoungTableau (Apache-2.0):
the cells are coordinate pairs and a tableau labels the cells in the forward direction. -/
structure CoordinateTableau (μ : YoungDiagram) where
  labels : ↥μ.cells ≃ Fin μ.card
  row_strict : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hc : (i, j₂) ∈ μ),
    labels ⟨(i, j₁), μ.up_left_mem (by rfl) h.le hc⟩ < labels ⟨(i, j₂), hc⟩
  col_strict : ∀ {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hc : (i₂, j) ∈ μ),
    labels ⟨(i₁, j), μ.up_left_mem h.le (by rfl) hc⟩ < labels ⟨(i₂, j), hc⟩

private theorem CoordinateTableau.ext {μ} {U T : CoordinateTableau μ}
    (h : U.labels = T.labels) : U = T := by
  cases U with
  | mk e hr hc =>
    cases T with
    | mk f hr' hc' =>
      change e = f at h
      cases h
      rfl

private theorem row_lt {μ} (T : CoordinateTableau μ) (a b : ↥μ.cells)
    (hr : a.val.1 = b.val.1) (hc : a.val.2 < b.val.2) : T.labels a < T.labels b := by
  rcases a with ⟨⟨r,i⟩,ha⟩
  rcases b with ⟨⟨s,j⟩,hb⟩
  obtain rfl : r = s := hr
  exact T.row_strict hc hb

private theorem col_lt {μ} (T : CoordinateTableau μ) (a b : ↥μ.cells)
    (hr : a.val.1 < b.val.1) (hc : a.val.2 = b.val.2) : T.labels a < T.labels b := by
  rcases a with ⟨⟨r,i⟩,ha⟩
  rcases b with ⟨⟨s,j⟩,hb⟩
  obtain rfl : i = j := hc
  exact T.col_strict hr hb

variable {n : ℕ} (w : Shape n) (hw : Antitone w) (hn : (diagram w hw).card = n)

/-- Bijection to coordinate tableaux, preserving positions and labels. -/
noncomputable def tableauEquiv : Tableau w ≃ CoordinateTableau (diagram w hw) where
  toFun T := {
    labels := ((cellEquiv w hw).symm.trans T.val.symm).trans (finCongr hn.symm)
    row_strict := by
      intro i j k hj hc
      let a : ↥(diagram w hw).cells := ⟨(i,j), (diagram w hw).up_left_mem (by rfl) hj.le hc⟩
      let b : ↥(diagram w hw).cells := ⟨(i,k), hc⟩
      let A := (cellEquiv w hw).symm a
      let B := (cellEquiv w hw).symm b
      have hA : (A.1.val,A.2.val) = (i,j) := cellEquiv_back w hw a
      have hB : (B.1.val,B.2.val) = (i,k) := cellEquiv_back w hw b
      exact T.property.1 A B (Fin.ext ((congrArg Prod.fst hA).trans (congrArg Prod.fst hB).symm))
        (calc A.2.val = j := congrArg Prod.snd hA
              _ < k := hj
              _ = B.2.val := (congrArg Prod.snd hB).symm)
    col_strict := by
      intro i k j hi hc
      let a : ↥(diagram w hw).cells := ⟨(i,j), (diagram w hw).up_left_mem hi.le (by rfl) hc⟩
      let b : ↥(diagram w hw).cells := ⟨(k,j), hc⟩
      let A := (cellEquiv w hw).symm a
      let B := (cellEquiv w hw).symm b
      have hA : (A.1.val,A.2.val) = (i,j) := cellEquiv_back w hw a
      have hB : (B.1.val,B.2.val) = (k,j) := cellEquiv_back w hw b
      exact T.property.2 A B
        (show A.1.val < B.1.val from
          calc A.1.val = i := congrArg Prod.fst hA
               _ < k := hi
               _ = B.1.val := (congrArg Prod.fst hB).symm)
        ((congrArg Prod.snd hA).trans (congrArg Prod.snd hB).symm)
  }
  invFun T := ⟨((finCongr hn.symm).trans T.labels.symm).trans (cellEquiv w hw).symm, by
    constructor
    · intro a b hr hc
      exact row_lt T (cellEquiv w hw a) (cellEquiv w hw b) (congrArg Fin.val hr) hc
    · intro a b hr hc
      exact col_lt T (cellEquiv w hw a) (cellEquiv w hw b) hr hc⟩
  left_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change (cellEquiv w hw).symm (cellEquiv w hw (T.val
      ((finCongr hn.symm).symm ((finCongr hn.symm) i)))) = T.val i
    simp only [Equiv.symm_apply_apply]
  right_inv T := by
    apply CoordinateTableau.ext
    ext a
    simp

theorem tableauEquiv_position (T : Tableau w) (i : Fin n) :
    ((tableauEquiv w hw hn T).labels.symm ((finCongr hn.symm) i)).val =
      ((T.val i).1.val, (T.val i).2.val) := by
  change ((cellEquiv w hw) (T.val ((finCongr hn.symm).symm ((finCongr hn.symm) i)))).val = _
  rw [Equiv.symm_apply_apply]; rfl

theorem tableauEquiv_content (T : Tableau w) (i : Fin n) :
    let c := ((tableauEquiv w hw hn T).labels.symm ((finCongr hn.symm) i)).val
    (c.2 : ℤ) - (c.1 : ℤ) = content T i := by
  dsimp only
  rw [tableauEquiv_position]; rfl

/-- The relabeling convention used by the coordinate tableaux is inverse to the
permutation of the label-to-cell map. For an adjacent swap the two permutations coincide. -/
theorem tableauEquiv_relabel_iff (U T : Tableau w) (σ : Equiv.Perm (Fin n)) :
    (∀ j, U.val j = T.val (σ j)) ↔
      ∀ c : ↥(diagram w hw).cells, (tableauEquiv w hw hn U).labels c =
        finCongr hn.symm (σ.symm (finCongr hn ((tableauEquiv w hw hn T).labels c))) := by
  constructor
  · intro h c
    apply (finCongr hn).injective
    change U.val.symm ((cellEquiv w hw).symm c) = σ.symm (T.val.symm ((cellEquiv w hw).symm c))
    apply U.val.injective
    rw [U.val.apply_symm_apply, h, σ.apply_symm_apply, T.val.apply_symm_apply]
  · intro h j
    have hl := congrArg (fun z => σ (finCongr hn z)) (h (cellEquiv w hw (U.val j)))
    change σ (U.val.symm ((cellEquiv w hw).symm (cellEquiv w hw (U.val j)))) =
      σ (σ.symm (T.val.symm ((cellEquiv w hw).symm (cellEquiv w hw (U.val j))))) at hl
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hl
    exact T.val.symm_apply_eq.mp hl.symm

end SpanningTreeFormulas.DiagramBridge
end

section
open OMA.S_mo_506164 Matrix Module Polynomial
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private def fiberOfSigma {I : Type*} (W : I → Type*) (i : I) :
    W i ≃ {x : Sigma W // x.1 = i} where
  toFun a := ⟨⟨i, a⟩, rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j, a⟩, rfl⟩; rfl

/-- Different blocks can have different sizes, including zero. -/
theorem charpoly_of_blockDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (A : ∀ i, Matrix (W i) (W i) ℝ) :
    (blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  classical
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let M := (blockDiagonal' A).charmatrix
  have tri : M.BlockTriangular Sigma.fst := by
    rintro ⟨r, x⟩ ⟨s, y⟩ h
    have hrs : r ≠ s := (ne_of_gt h)
    have hxy : (⟨r, x⟩ : Sigma W) ≠ ⟨s, y⟩ := fun he => hrs (congrArg Sigma.fst he)
    simp only [M, charmatrix_apply_ne _ _ _ hxy, blockDiagonal'_apply', dif_neg hrs,
      map_zero, neg_zero]
  change M.det = _
  rw [tri.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let B := M.toSquareBlock Sigma.fst i
  have block : B.submatrix (fiberOfSigma W i) (fiberOfSigma W i) = (A i).charmatrix := by
    apply Matrix.ext
    intro x y
    change (blockDiagonal' A).charmatrix ⟨i, x⟩ ⟨i, y⟩ = (A i).charmatrix x y
    by_cases he : x = y
    · subst y
      simp [charmatrix_apply_eq]
    · have hxy : (⟨i,x⟩ : Sigma W) ≠ ⟨i,y⟩ := fun h => he (Sigma.mk.inj_iff.mp h).2.eq
      simp [charmatrix_apply_ne _ _ _ hxy, charmatrix_apply_ne _ _ _ he]
  exact (det_submatrix_equiv_self (fiberOfSigma W i) B).symm.trans (congrArg det block)

end SpanningTreeFormulas
end

section
open Matrix Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas.Regular

variable {G Λ : Type*}
section
variable [Group G]
variable {T : Λ → Type*} [∀ l, Fintype (T l)] [∀ l, DecidableEq (T l)]
variable (ρ : ∀ l, G →* Matrix (T l) (T l) ℝ)

def jointRepresentation : G →* (∀ l, Matrix (T l) (T l) ℝ) where
  toFun g l := ρ l g
  map_one' := funext fun l => (ρ l).map_one
  map_mul' g h := funext fun l => (ρ l).map_mul g h

noncomputable def jointAlgebraMap :
    MonoidAlgebra ℝ G →ₐ[ℝ] (∀ l, Matrix (T l) (T l) ℝ) :=
  MonoidAlgebra.lift ℝ _ G (jointRepresentation ρ)

theorem joint_element_mem_range (g : G) :
    (fun l => ρ l g) ∈ (jointAlgebraMap ρ).range := by
  refine ⟨MonoidAlgebra.single g 1, ?_⟩
  change (MonoidAlgebra.lift ℝ _ G (jointRepresentation ρ)) (MonoidAlgebra.single g 1) =
    jointRepresentation ρ g
  exact (MonoidAlgebra.lift_single (jointRepresentation ρ) g (1 : ℝ)).trans (one_smul ℝ _)

variable [Fintype G]

/-- Vectorizing all the blocks turns group-algebra evaluation into multiplication
by the transposed matrix of coefficients. -/
theorem jointAlgebraMap_entry (f : MonoidAlgebra ℝ G) (p : CoeffIndex T) :
    (jointAlgebraMap ρ f) p.1.1 p.1.2 p.2 =
      ((coeffMatrix ρ).transpose *ᵥ (fun g => f.coeff g)) p := by
  have hf : jointAlgebraMap ρ f = ∑ g : G, f.coeff g • jointRepresentation ρ g := by
    rw [jointAlgebraMap, MonoidAlgebra.lift_apply]
    exact f.coeff.sum_fintype (fun g b => b • jointRepresentation ρ g) (fun g => zero_smul ℝ _)
  rw [hf]
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, jointRepresentation, coeffMatrix]
  apply Finset.sum_congr rfl
  intro g _
  exact mul_comm _ _

end

variable [Fintype G] [Fintype Λ] {T : Λ → Type*} [∀ l, Fintype (T l)]

theorem coeffIndex_card_of_squares
    (hdim : Fintype.card G = ∑ l, Fintype.card (T l)^2) :
    Fintype.card G = Fintype.card (CoeffIndex T) := by
  rw [hdim]
  simp only [CoeffIndex, Fintype.card_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  change Fintype.card (T l)^2 = ∑ _ : T l, Fintype.card (T l)
  simp [pow_two]

variable [Group G] [∀ l, DecidableEq (T l)] (ρ : ∀ l, G →* Matrix (T l) (T l) ℝ)

/-- Surjectivity onto all matrix blocks supplies the dual basis. Equality of
dimensions promotes a left inverse to a two-sided inverse. -/
theorem exists_inverse_of_joint_surjective
    (hs : Function.Surjective (jointAlgebraMap ρ))
    (hdim : Fintype.card G = Fintype.card (CoeffIndex T)) :
    ∃ Q : Matrix (CoeffIndex T) G ℝ,
      Q * coeffMatrix ρ = 1 ∧ coeffMatrix ρ * Q = 1 := by
  classical
  have hv : Function.Surjective (coeffMatrix ρ).transpose.mulVec := by
    intro v
    let block (l : Λ) : Matrix (T l) (T l) ℝ := fun a b => v ⟨⟨l,a⟩,b⟩
    obtain ⟨f,hf⟩ := hs block
    refine ⟨fun g => f.coeff g, funext fun p => ?_⟩
    rw [← jointAlgebraMap_entry ρ f p, hf]
  obtain ⟨S,hS⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hv
  have hl : S.transpose * coeffMatrix ρ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hS
  exact ⟨S.transpose, hl, (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ hdim).mpr hl⟩

/-- The weighted trace identity follows from generation of the block algebra and
the combinatorial sum of squared dimensions. -/
theorem hasRegularCharacter_of_joint_surjective
    (hs : Function.Surjective (jointAlgebraMap ρ))
    (hdim : Fintype.card G = ∑ l, Fintype.card (T l)^2) : HasRegularCharacter ρ := by
  classical
  obtain ⟨Q, hl, hr⟩ := exists_inverse_of_joint_surjective ρ hs (coeffIndex_card_of_squares hdim)
  intro g
  let B := Matrix.blockDiagonal' (fun p : Σ l, T l => ρ p.1 g)
  have hB : Q * rightMove g * coeffMatrix ρ = B := by
    rw [Matrix.mul_assoc, rightMove_coeff, ← Matrix.mul_assoc, hl, one_mul]
  calc
    _ = B.trace := by
      rw [Matrix.trace_blockDiagonal', Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      change _ = ∑ _ : T l, (ρ l g).trace
      simp
    _ = (rightMove g).trace := by
      rw [← hB, Matrix.trace_mul_cycle, hr, one_mul]
    _ = _ := by
      by_cases hg : g = 1
      · subst g
        simp [rightMove, Matrix.trace, Matrix.diag_apply]
      · have hx (x : G) : x * g ≠ x := by simpa using hg
        simp [rightMove, Matrix.trace, Matrix.diag_apply, hx, hg]

open OMA.S_mo_506164 in
/-- For the registered matrices, generation of all the blocks has already been
proved. Only the group action extending the matrices and the tableau count enter here. -/
theorem hasRegularCharacter_young {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (w : I → Shape (n+1)) (hw : ∀ l, Antitone (w l)) (hi : Function.Injective w)
    (rep : ∀ l, Equiv.Perm (Fin (n+1)) →* Matrix (Tableau (w l)) (Tableau (w l)) ℝ)
    (hgen : ∀ l (i : Fin n), rep l (adjacentSwap i) = generator (w l) i)
    (hdim : Fintype.card (Equiv.Perm (Fin (n+1))) = ∑ l, Fintype.card (Tableau (w l))^2) :
    HasRegularCharacter rep := by
  refine hasRegularCharacter_of_joint_surjective rep ?_ hdim
  have htop := young_generators_generate_product w hw hi (jointAlgebraMap rep).range (fun i => by
    simpa only [hgen] using joint_element_mem_range rep (adjacentSwap i))
  intro M
  have hm : M ∈ (jointAlgebraMap rep).range := by rw [htop]; trivial
  exact hm

end SpanningTreeFormulas.Regular
end

section
open OMA.S_mo_506164 Matrix Polynomial
open scoped BigOperators Classical

namespace SpanningTreeFormulas
open Regular

/-- The character identity alone determines the multiplicities in the spectrum of a sum of moves. -/
theorem spectrum_of_regular_character {G Λ J : Type} [Group G] [Fintype G] [Fintype Λ] [Fintype J]
    {T : Λ → Type} [∀ l, Fintype (T l)] [∀ l, DecidableEq (T l)]
    (ρ : ∀ l, G →* Matrix (T l) (T l) ℝ) (hc : HasRegularCharacter ρ) (s : J → G) :
    (-(∑ i, (1 - rightMove (s i)))).charpoly =
      ∏ l, (-(∑ i, (1 - ρ l (s i)))).charpoly ^ Fintype.card (T l) := by
  let P := coeffMatrix ρ
  let Q := dualMatrix ρ
  have hPQ : P * Q = 1 := coeff_mul_dual ρ hc
  have hQP : Q * P = 1 := dual_mul_coeff ρ hc
  have card := coeffIndex_card ρ hc
  have cp (M : Matrix G G ℝ) : M.charpoly = (Q * M * P).charpoly := by
    have h := Matrix.charpoly_mul_comm_of_le (M * P) Q card.ge
    rwa [Matrix.mul_assoc M, hPQ, mul_one, card, Nat.sub_self, pow_zero, one_mul,
      ← Matrix.mul_assoc Q] at h
  let idx := fun p : Σ l, T l => T p.1
  let block := Matrix.blockDiagonal'AddMonoidHom idx idx ℝ
  have move (i : J) : Q * rightMove (s i) * P = block (fun p => ρ p.1 (s i)) :=
    (regular_fourier_decomposition ρ hc).2.2 (s i)
  have one : block 1 = 1 := blockDiagonal'_one
  let moves (i : J) (p : Σ l, T l) : Matrix (idx p) (idx p) ℝ := ρ p.1 (s i)
  let pieces : ∀ p, Matrix (idx p) (idx p) ℝ := -(∑ i : J, (1 - moves i))
  have diag : Q * (-(∑ i, (1 - rightMove (s i)))) * P = block pieces := by
    simp only [pieces, moves, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQP, move, map_neg, map_sum, map_sub, one]
  rw [cp, diag, show block pieces = blockDiagonal' pieces from rfl, charpoly_of_blockDiagonal]
  rw [Fintype.prod_sigma' (fun (l : Λ) (t : T l) => (pieces ⟨l,t⟩).charpoly)]
  apply Finset.prod_congr rfl
  intro l _
  have term (t : T l) : pieces ⟨l,t⟩ = -(∑ i, (1 - ρ l (s i))) := by
    simp only [pieces, moves, Pi.neg_apply, Finset.sum_apply, Pi.sub_apply, Pi.one_apply]
  calc
    _ = ∏ _ : T l, (-(∑ i, (1 - ρ l (s i)))).charpoly := by
      apply Finset.prod_congr rfl
      intro t _
      rw [term t]
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- The Young representations and their dimension-weighted character give the
exact permutohedron formula in the registered reduction. -/
theorem regular_graph_charpoly {n : ℕ}
    (ρ : ∀ w : Option ↥(nontrivialShapes n), Equiv.Perm (Fin (n+1)) →*
      Matrix (Tableau (regularShape w)) (Tableau (regularShape w)) ℝ)
    (hgen : ∀ w i, ρ w (adjacentSwap i) = generator (regularShape w) i)
    (hchar : HasRegularCharacter ρ) :
    (-((permutohedron n).lapMatrix ℝ)).charpoly =
      X * ∏ w ∈ nontrivialShapes n, (-(∑ i : Fin n, (1 - generator w i))).charpoly ^
        Nat.card (Tableau w) := by
  rw [permutohedron_lapMatrix]
  change (-(∑ i : Fin n, (1 - rightMove (adjacentSwap i)))).charpoly = _
  let f (a : Shape (n+1)) := (-(∑ i : Fin n, (1 - generator a i))).charpoly ^ Nat.card (Tableau a)
  trans ∏ a : Option ↥(nontrivialShapes n), f (regularShape a)
  · have spec := spectrum_of_regular_character ρ hchar adjacentSwap
    simp_rw [hgen] at spec
    simp only [f, Nat.card_eq_fintype_card]
    convert! spec
  rw [Fintype.prod_option]
  apply congrArg₂ (· * ·)
  · have card : Fintype.card (Tableau (oneRow (n+1))) = 1 := by
      simpa only [Nat.card_eq_fintype_card] using oneRowTableau_card n
    simp [f, regularShape, oneRow_generator, Matrix.charpoly_zero, card]
  · exact Finset.prod_coe_sort (nontrivialShapes n) f

end SpanningTreeFormulas
end

section
open Matrix Finset OMA.S_mo_506164
open scoped BigOperators Classical

namespace SpanningTreeFormulas.YoungDimensions

section Differential

variable {R : ℕ → Type*} [∀ r, Fintype (R r)] [∀ r, DecidableEq (R r)]
variable (U : ∀ r, Matrix (R (r+1)) (R r) ℕ) (f : ∀ r, R r → ℕ)
variable (rec : ∀ r, f (r+1) = U r *ᵥ f r)
variable (bot : (U 0).transpose * U 0 = 1)
variable (comm : ∀ r, (U (r+1)).transpose * U (r+1) = U r * (U r).transpose + 1)
include rec bot comm

private theorem down_paths (r : ℕ) : (U r).transpose *ᵥ f (r+1) = (r+1) • f r := by
  induction r with
  | zero =>
    rw [rec 0, Matrix.mulVec_mulVec, bot, Matrix.one_mulVec]
    simp
  | succ r ih =>
    conv_lhs => rw [rec (r+1), Matrix.mulVec_mulVec, comm, Matrix.add_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ← rec r]
    simp only [add_smul, one_smul]

/-- The squared number of paths from the bottom of a differential poset to a
rank sums to the factorial of that rank. -/
theorem squared_paths_factorial (h₀ : f 0 ⬝ᵥ f 0 = 1) (r : ℕ) :
    ∑ x : R r, f r x ^ 2 = r.factorial := by
  have h (r) : f r ⬝ᵥ f r = r.factorial := by
    induction r with
    | zero => simpa using h₀
    | succ r ih =>
      calc
        _ = f (r+1) ⬝ᵥ U r *ᵥ f r := by rw [← rec]
        _ = f r ⬝ᵥ (U r).transpose *ᵥ f (r+1) :=
          (Matrix.dotProduct_transpose_mulVec _ _ _).symm
        _ = _ := by
          rw [down_paths U f rec bot comm, dotProduct_smul, ih, Nat.factorial_succ, nsmul_eq_mul]
          norm_cast
  simpa only [dotProduct, pow_two] using h r

end Differential

abbrev Rank (r : ℕ) := {μ : YoungDiagram // μ.card = r}

noncomputable instance rankFintype (r : ℕ) : Fintype (Rank r) :=
  Fintype.ofEquiv _ (DiagramBridge.shapeEquiv r)

noncomputable def up (r : ℕ) : Matrix (Rank (r+1)) (Rank r) ℕ :=
  fun z x => if x.val ≤ z.val then 1 else 0

private theorem diagram_eq {x y : YoungDiagram} (hle : x ≤ y)
    (hc : y.card ≤ x.card) : x = y :=
  YoungDiagram.ext_iff.mpr (Finset.eq_of_subset_of_card_le hle hc)

private abbrev Above {r} (x y : Rank r) := {z : Rank (r+1) // x.val ≤ z.val ∧ y.val ≤ z.val}
private abbrev Below {r} (x y : Rank (r+1)) := {z : Rank r // z.val ≤ x.val ∧ z.val ≤ y.val}

private theorem upper_count {r} (x y : Rank r) :
    ((up r).transpose * up r) x y = Fintype.card (Above x y) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : Rank (r+1), if x.val ≤ z.val ∧ y.val ≤ z.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hx : x.val ≤ z.val <;> by_cases hy : y.val ≤ z.val <;> simp [up,hx,hy]
    _ = _ := by simp [Above, Fintype.card_subtype]

private theorem lower_count {r} (x y : Rank (r+1)) :
    (up r * (up r).transpose) x y = Fintype.card (Below x y) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : Rank r, if z.val ≤ x.val ∧ z.val ≤ y.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hx : z.val ≤ x.val <;> by_cases hy : z.val ≤ y.val <;> simp [up,hx,hy]
    _ = _ := by simp [Below, Fintype.card_subtype]

private theorem sup_inf_sum (x y : YoungDiagram) :
    (x ⊔ y).card + (x ⊓ y).card = x.card + y.card :=
  Finset.card_union_add_card_inter x.cells y.cells

/-- Different diagrams of the same size have as many common one-box successors
as predecessors. If either set is nonempty the successor is the union and the
predecessor is the intersection. -/
private def commonCoverEquiv {r} (x y : Rank (r+1)) (hne : x ≠ y) :
    Above x y ≃ Below x y := by
  have nole : ¬ y.val ≤ x.val := fun h => hne (Subtype.ext
    (diagram_eq h (by rw [x.property,y.property])).symm)
  have hlt : r+1 < (x.val ⊔ y.val).card := by
    by_contra! hc
    have he := diagram_eq (show x.val ≤ x.val ⊔ y.val from le_sup_left)
      (hc.trans_eq x.property.symm)
    exact nole (he ▸ le_sup_right)
  have hsum := sup_inf_sum x.val y.val
  rw [x.property,y.property] at hsum
  refine {
    toFun := fun z => ⟨⟨x.val ⊓ y.val, ?_⟩, inf_le_left, inf_le_right⟩
    invFun := fun z => ⟨⟨x.val ⊔ y.val, ?_⟩, le_sup_left, le_sup_right⟩
    left_inv := ?_
    right_inv := ?_ }
  · have hb : (x.val ⊔ y.val).card ≤ z.val.val.card :=
      Finset.card_le_card (sup_le z.property.1 z.property.2)
    rw [z.val.property] at hb
    omega
  · have hb : z.val.val.card ≤ (x.val ⊓ y.val).card :=
      Finset.card_le_card (le_inf z.property.1 z.property.2)
    rw [z.val.property] at hb
    omega
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    apply diagram_eq (sup_le z.property.1 z.property.2)
    rw [z.val.property]
    omega
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    symm
    apply diagram_eq (le_inf z.property.1 z.property.2)
    rw [z.val.property]
    omega

theorem young_comm_offdiag {r} (x y : Rank (r+1)) (hne : x ≠ y) :
    ((up (r+1)).transpose * up (r+1)) x y = (up r * (up r).transpose) x y := by
  rw [upper_count, lower_count]
  exact Fintype.card_congr (commonCoverEquiv x y hne)

private abbrev AddBox (μ : YoungDiagram) :=
  {c : ℕ × ℕ // c ∉ μ ∧ ∀ d < c, d ∈ μ}
private abbrev DelBox (μ : YoungDiagram) :=
  {c : ℕ × ℕ // c ∈ μ ∧ ∀ d ∈ μ, c ≤ d → d = c}

private def addDiagram (μ : YoungDiagram) (c : AddBox μ) : YoungDiagram where
  cells := insert c.val μ.cells
  isLowerSet := by
    intro a b h ha
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      rcases eq_or_lt_of_le h with hb|hb
      · exact Finset.mem_insert.mpr (.inl hb)
      · exact Finset.mem_insert.mpr (.inr (c.property.2 b hb))
    · exact Finset.mem_insert.mpr (.inr (μ.isLowerSet h ha))

private def delDiagram (μ : YoungDiagram) (c : DelBox μ) : YoungDiagram where
  cells := μ.cells.erase c.val
  isLowerSet := by
    intro a b h ha
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_erase.mpr ⟨fun hb => hne (c.property.2 _ hmem (hb ▸ h)),
      μ.isLowerSet h hmem⟩

private def goUp {r} (x : Rank r) (c : AddBox x.val) : Above x x :=
  ⟨⟨addDiagram x.val c, (Finset.card_insert_of_notMem c.property.1).trans
    (congrArg (· + 1) x.property)⟩, Finset.subset_insert _ _, Finset.subset_insert _ _⟩

private def goDown {r} (x : Rank (r+1)) (c : DelBox x.val) : Below x x :=
  ⟨⟨delDiagram x.val c, by
    change (x.val.cells.erase c.val).card = r
    have h := Finset.card_erase_add_one c.property.1
    have hx : x.val.cells.card = r+1 := x.property
    omega⟩, Finset.erase_subset _ _, Finset.erase_subset _ _⟩

private noncomputable def addEquiv {r} (x : Rank r) : AddBox x.val ≃ Above x x :=
  Equiv.ofBijective (goUp x) ⟨by
    intro c d he
    have hin : c.val ∈ (goUp x d).val.val.cells := he ▸ Finset.mem_insert_self _ _
    exact Subtype.ext ((Finset.mem_insert.mp hin).resolve_right c.property.1), by
    intro z
    obtain ⟨a, ha, he⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨z.property.1, (congrArg (·+1) x.property).trans z.val.property.symm⟩
    have haz : a ∈ z.val.val := by change a ∈ z.val.val.cells; rw [← he]; simp
    let c : AddBox x.val := ⟨a, ha, fun b hb => by
      have hm : b ∈ z.val.val.cells := z.val.val.isLowerSet hb.le haz
      rw [← he] at hm
      exact (Finset.mem_insert.mp hm).resolve_left hb.ne⟩
    exact ⟨c, Subtype.ext (Subtype.ext (YoungDiagram.ext_iff.mpr he))⟩⟩

private noncomputable def delEquiv {r} (x : Rank (r+1)) : DelBox x.val ≃ Below x x :=
  Equiv.ofBijective (goDown x) ⟨by
    intro c d he
    apply Subtype.ext
    by_contra h
    have hm : d.val ∈ (goDown x c).val.val.cells :=
      Finset.mem_erase.mpr ⟨Ne.symm h,d.property.1⟩
    rw [he] at hm
    exact Finset.notMem_erase _ _ hm, by
    intro z
    obtain ⟨a, ha, he⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨z.property.1, (congrArg (·+1) z.val.property).trans x.property.symm⟩
    have haz : a ∈ x.val := by change a ∈ x.val.cells; rw [← he]; simp
    let c : DelBox x.val := ⟨a,haz, fun d hd had => by
      change d ∈ x.val.cells at hd
      rw [← he] at hd
      exact (Finset.mem_insert.mp hd).resolve_right (fun hm => ha (z.val.val.isLowerSet had hm))⟩
    refine ⟨c, Subtype.ext (Subtype.ext (YoungDiagram.ext_iff.mpr ?_))⟩
    change x.val.cells.erase a = z.val.val.cells
    rw [← he, Finset.erase_insert ha]⟩

private abbrev DropRow (μ : YoungDiagram) := {i : ℕ // μ.rowLen (i+1) < μ.rowLen i}

private def delAt (μ : YoungDiagram) (i : DropRow μ) : DelBox μ := by
  let c := (i.val, μ.rowLen i.val-1)
  have hi := i.property
  have hmem : c ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  refine ⟨c, hmem, ?_⟩
  rintro ⟨a,b⟩ hd hle
  have hab := YoungDiagram.mem_iff_lt_rowLen.mp hd
  obtain ⟨hr,hc⟩ := Prod.mk_le_mk.mp hle
  change i.val ≤ a at hr
  change μ.rowLen i.val-1 ≤ b at hc
  have he : a = i.val := by
    by_contra h
    have hh := μ.rowLen_anti (i.val+1) a (by omega)
    omega
  subst a
  exact Prod.ext rfl (by change b = μ.rowLen i.val-1; omega)

private theorem del_row_spec {μ} (c : DelBox μ) :
    c.val.2 + 1 = μ.rowLen c.val.1 ∧ μ.rowLen (c.val.1+1) ≤ c.val.2 := by
  have hc := YoungDiagram.mem_iff_lt_rowLen.mp c.property.1
  change c.val.2 < μ.rowLen c.val.1 at hc
  have hright : ¬c.val.2 + 1 < μ.rowLen c.val.1 := by
    intro h
    have he := c.property.2 (c.val.1,c.val.2+1) (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      (Prod.mk_le_mk.mpr ⟨le_rfl,Nat.le_succ _⟩)
    have hi := congrArg Prod.snd he
    change c.val.2 + 1 = c.val.2 at hi
    omega
  have hbelow : ¬c.val.2 < μ.rowLen (c.val.1+1) := by
    intro h
    have he := c.property.2 (c.val.1+1,c.val.2) (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩)
    have hi := congrArg Prod.fst he
    change c.val.1 + 1 = c.val.1 at hi
    omega
  omega

private def dropDelEquiv (μ : YoungDiagram) : DropRow μ ≃ DelBox μ where
  toFun := delAt μ
  invFun c := ⟨c.val.1, by obtain ⟨ha,hb⟩ := del_row_spec c; omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change μ.rowLen c.val.1 - 1 = c.val.2
      have h := (del_row_spec c).1
      omega

private theorem add_row_spec {μ} (c : AddBox μ) :
    c.val.2 = μ.rowLen c.val.1 ∧ ∀ i, c.val.1 = i+1 → c.val.2 < μ.rowLen i := by
  have hn : ¬ c.val.2 < μ.rowLen c.val.1 := fun h => c.property.1 (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hd : ¬ μ.rowLen c.val.1 < c.val.2 := by
    intro h
    have hm := c.property.2 (c.val.1,μ.rowLen c.val.1) (Prod.lt_iff.mpr (.inr ⟨le_rfl,h⟩))
    exact (YoungDiagram.mem_iff_lt_rowLen.mp hm).false
  refine ⟨by omega, fun i hi => ?_⟩
  apply YoungDiagram.mem_iff_lt_rowLen.mp
  apply c.property.2
  exact Prod.lt_iff.mpr (.inl ⟨by change i < c.val.1; omega, le_rfl⟩)

private def addAt (μ : YoungDiagram) (r : ℕ)
    (hr : ∀ i, r = i+1 → μ.rowLen r < μ.rowLen i) : AddBox μ :=
  ⟨(r, μ.rowLen r), fun h => (YoungDiagram.mem_iff_lt_rowLen.mp h).false, by
    rintro ⟨a,b⟩ hab
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    rcases Prod.lt_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · change a < r at ha
      change b ≤ μ.rowLen r at hb
      exact hb.trans_lt ((hr (r-1) (by omega)).trans_le (μ.rowLen_anti a (r-1) (by omega)))
    · exact hb.trans_le (μ.rowLen_anti _ _ ha)⟩

private def optionAddEquiv (μ : YoungDiagram) : Option (DropRow μ) ≃ AddBox μ where
  toFun
    | none => addAt μ 0 (by omega)
    | some i => addAt μ (i.val+1) (by
        intro j h
        have he : i.val = j := Nat.succ.inj h
        rw [← he]
        exact i.property)
  invFun c := if h : c.val.1 = 0 then none else
    some ⟨c.val.1-1, by
      obtain ⟨hc,hr⟩ := add_row_spec c
      have hi : c.val.1 = c.val.1-1+1 := by omega
      simpa only [← hi, hc] using hr (c.val.1-1) hi⟩
  left_inv
    | none => by simp [addAt]
    | some i => by simp [addAt]
  right_inv c := by
    obtain ⟨hc,_⟩ := add_row_spec c
    by_cases hr : c.val.1 = 0
    · simp only [dif_pos hr]
      exact Subtype.ext (Prod.ext hr.symm (by change μ.rowLen 0 = c.val.2; rw [← hr,hc]))
    · simp only [dif_neg hr]
      have hi : c.val.1-1+1 = c.val.1 := by omega
      exact Subtype.ext (Prod.ext hi (by change μ.rowLen (c.val.1-1+1) = c.val.2; rw [hi,hc]))

private noncomputable def diagonalEquiv {r} (x : Rank (r+1)) : Above x x ≃ Option (Below x x) :=
  (addEquiv x).symm.trans ((optionAddEquiv x.val).symm.trans
    (Equiv.optionCongr ((dropDelEquiv x.val).trans (delEquiv x))))

theorem young_comm (r : ℕ) : (up (r+1)).transpose * up (r+1) = up r * (up r).transpose + 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    rw [Matrix.add_apply, Matrix.one_apply_eq, upper_count, lower_count]
    simpa only [Fintype.card_option] using Fintype.card_congr (diagonalEquiv x)
  · rw [Matrix.add_apply, Matrix.one_apply_ne h, add_zero]
    exact young_comm_offdiag x y h

abbrev Numbering {r} (x : Rank r) :=
  {f : ↥x.val.cells → Fin r // Function.Injective f ∧ StrictMono f}

private theorem numbering_bijective {r} {x : Rank r} (f : Numbering x) : Function.Bijective f.val :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.property.1, by simpa only [Fintype.card_coe, Fintype.card_fin] using x.property⟩

private def includeCell {r} {x : Rank (r+1)} (c : DelBox x.val)
    (a : ↥(goDown x c).val.val.cells) : ↥x.val.cells :=
  ⟨a.val,(Finset.mem_erase.mp a.property).2⟩

private def removedCell {r} {x : Rank (r+1)} (c : DelBox x.val) (a : ↥x.val.cells)
    (h : a.val ≠ c.val) : ↥(goDown x c).val.val.cells :=
  ⟨a.val, Finset.mem_erase.mpr ⟨h,a.property⟩⟩

private noncomputable def extendFun {r} {x : Rank (r+1)} (c : DelBox x.val)
    (f : Numbering (goDown x c).val) (a : ↥x.val.cells) : Fin (r+1) :=
  if h : a.val = c.val then Fin.last r else (f.val (removedCell c a h)).castSucc

private noncomputable def extendNumbering {r} (x : Rank (r+1))
    (p : Σ c : DelBox x.val, Numbering (goDown x c).val) : Numbering x :=
  ⟨extendFun p.1 p.2, by
    constructor
    · intro a b he
      by_cases ha : a.val = p.1.val <;> by_cases hb : b.val = p.1.val
      · exact Subtype.ext (ha.trans hb.symm)
      · simp only [extendFun, dif_pos ha, dif_neg hb] at he
        exact False.elim (Fin.castSucc_ne_last _ he.symm)
      · simp [extendFun,ha,hb] at he
      · simp only [extendFun, dif_neg ha, dif_neg hb, Fin.castSucc_inj] at he
        exact Subtype.ext (congrArg (fun z : ↥(goDown x p.1).val.val.cells => z.val) (p.2.property.1 he))
    · intro a b hab
      have ha : a.val ≠ p.1.val := by
        intro h
        have hz := p.1.property.2 b.val b.property (show p.1.val ≤ b.val from h ▸ hab.le)
        exact hab.ne (Subtype.ext (h.trans hz.symm))
      by_cases hb : b.val = p.1.val
      · simp [extendFun,ha,hb]
      · simp only [extendFun, dif_neg ha, dif_neg hb, Fin.castSucc_lt_castSucc_iff]
        exact p.2.property.2 (show removedCell p.1 a ha < removedCell p.1 b hb from hab)⟩

private theorem extend_bijective {r} (x : Rank (r+1)) : Function.Bijective (extendNumbering x) := by
  constructor
  · rintro ⟨c,f⟩ ⟨d,g⟩ h
    have eqval (a : ↥x.val.cells) : extendFun c f a = extendFun d g a :=
      congrFun (congrArg Subtype.val h) a
    have hc : c = d := by
      apply Subtype.ext
      by_contra hne
      have he := eqval ⟨c.val,c.property.1⟩
      simp only [extendFun, dif_neg hne] at he
      exact Fin.castSucc_ne_last _ he.symm
    subst d
    apply congrArg (Sigma.mk c)
    apply Subtype.ext
    funext a
    have ha : (includeCell c a).val ≠ c.val := (Finset.mem_erase.mp a.property).1
    have he := eqval (includeCell c a)
    have hback : removedCell c (includeCell c a) ha = a := Subtype.ext rfl
    simpa only [extendFun, dif_neg ha, Fin.castSucc_inj, hback] using he
  · intro f
    obtain ⟨a,ha⟩ := (numbering_bijective f).surjective (Fin.last r)
    let c : DelBox x.val := ⟨a.val,a.property, fun d hd hle => by
      by_contra hn
      have hlt : a < (⟨d,hd⟩ : ↥x.val.cells) := lt_of_le_of_ne hle (fun he => hn (congrArg Subtype.val he).symm)
      have h := f.property.2 hlt
      rw [ha] at h
      exact (not_lt_of_ge (Fin.le_last _)) h⟩
    have hsmall (b : ↥(goDown x c).val.val.cells) : (f.val (includeCell c b)).val < r := by
      have hh : f.val (includeCell c b) ≠ Fin.last r := by
        intro he
        have hb := f.property.1 (he.trans ha.symm)
        exact (Finset.mem_erase.mp b.property).1 (congrArg Subtype.val hb)
      have hv := (f.val (includeCell c b)).isLt
      have hn : (f.val (includeCell c b)).val ≠ r := fun hz => hh (Fin.ext hz)
      omega
    let g : Numbering (goDown x c).val := ⟨fun b => ⟨(f.val (includeCell c b)).val,hsmall b⟩, by
      constructor
      · intro b d he
        have hv := congrArg (fun z : Fin r => z.val) he
        have hab : f.val (includeCell c b) = f.val (includeCell c d) := Fin.ext hv
        exact Subtype.ext (congrArg (fun z : ↥x.val.cells => z.val) (f.property.1 hab))
      · intro b d h
        exact f.property.2 (show includeCell c b < includeCell c d from h)⟩
    refine ⟨⟨c,g⟩, Subtype.ext (funext fun b => ?_)⟩
    change extendFun c g b = f.val b
    by_cases he : b.val = c.val
    · have hb : b = a := Subtype.ext he
      subst b
      rw [extendFun, dif_pos (show a.val = c.val from rfl), ha]
    · rw [extendFun, dif_neg he]
      exact Fin.ext rfl

noncomputable def pathCount (r : ℕ) (x : Rank r) : ℕ := Fintype.card (Numbering x)

theorem pathCount_rec (r : ℕ) : pathCount (r+1) = up r *ᵥ pathCount r := by
  classical
  funext x
  let : Fintype (DelBox x.val) := Fintype.ofEquiv _ (delEquiv x).symm
  calc
    _ = ∑ c : DelBox x.val, pathCount r (goDown x c).val := by
      have he := Fintype.card_congr (Equiv.ofBijective _ (extend_bijective x))
      simpa only [pathCount, Fintype.card_sigma] using he.symm
    _ = ∑ z : Below x x, pathCount r z.val := by
      exact (delEquiv x).sum_comp (fun z => pathCount r z.val)
    _ = _ := by
      change (∑ z : {z : Rank r // z.val ≤ x.val ∧ z.val ≤ x.val}, pathCount r z.val) =
        ∑ z : Rank r, (if z.val ≤ x.val then 1 else 0) * pathCount r z
      calc
        _ = ∑ z ∈ univ.filter (fun z : Rank r => z.val ≤ x.val ∧ z.val ≤ x.val),
            pathCount r z := by
          simpa only [Finset.subtype_univ] using
            (Finset.sum_subtype_eq_sum_filter (s := univ) (f := pathCount r)
              (p := fun z : Rank r => z.val ≤ x.val ∧ z.val ≤ x.val))
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : z.val ≤ x.val <;> simp [hz]

private theorem zero_cells (x : Rank 0) : x.val.cells = ∅ := Finset.card_eq_zero.mp x.property

private instance zeroUnique : Unique (Rank 0) where
  default := ⟨⊥,rfl⟩
  uniq x := Subtype.ext (YoungDiagram.ext_iff.mpr (zero_cells x))

private theorem young_bottom : (up 0).transpose * up 0 = 1 := by
  ext x y
  have heq : y = x := Subsingleton.elim _ _
  subst y
  rw [Matrix.one_apply_eq, upper_count]
  have hlen (i) : x.val.rowLen i = 0 := by simp [YoungDiagram.rowLen_eq_card, YoungDiagram.row, zero_cells]
  let : IsEmpty (DropRow x.val) := ⟨fun i => by have := i.property; simp [hlen] at this⟩
  have he := Fintype.card_congr ((optionAddEquiv x.val).trans (addEquiv x))
  simpa using he.symm

private theorem pathCount_zero (x : Rank 0) : pathCount 0 x = 1 := by
  let : IsEmpty (↥x.val.cells) := ⟨fun c => by have h := c.property; simp [zero_cells] at h⟩
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨isEmptyElim, fun a => isEmptyElim a, fun {a} => isEmptyElim a⟩,
    fun f => Subtype.ext (funext fun a => isEmptyElim a)⟩

theorem shape_path_factorial (r : ℕ) :
    ∑ x : Rank r, pathCount r x^2 = r.factorial :=
  squared_paths_factorial up pathCount pathCount_rec young_bottom young_comm
    (by simp [dotProduct,pathCount_zero]) r

private theorem coord_strict {μ} (T : DiagramBridge.CoordinateTableau μ) : StrictMono T.labels := by
  rintro ⟨⟨r,i⟩,ha⟩ ⟨⟨s,j⟩,hb⟩ h
  change (r,i) < (s,j) at h
  obtain ⟨hr,hc⟩ := h.le
  change r ≤ s at hr
  change i ≤ j at hc
  have hmid : (s,i) ∈ μ := μ.up_left_mem le_rfl hc hb
  rcases eq_or_lt_of_le hr with he | he
  · subst s
    have hij : i < j := lt_of_le_of_ne hc (by rintro rfl; exact h.ne rfl)
    exact T.row_strict hij hb
  rcases eq_or_lt_of_le hc with hf | hf
  · subst j
    exact T.col_strict he hb
  · exact (T.col_strict he hmid).trans (T.row_strict hf hb)

private noncomputable def numberingEquiv {r} (x : Rank r) :
    Numbering x ≃ DiagramBridge.CoordinateTableau x.val where
  toFun f := {
    labels := (Equiv.ofBijective f.val (numbering_bijective f)).trans (finCongr x.property.symm)
    row_strict := fun hj _ => f.property.2 (Prod.lt_iff.mpr (.inr ⟨le_rfl,hj⟩))
    col_strict := fun hi _ => f.property.2 (Prod.lt_iff.mpr (.inl ⟨hi,le_rfl⟩)) }
  invFun T := ⟨fun a => finCongr x.property (T.labels a),
    (finCongr x.property).injective.comp T.labels.injective,
    fun _ _ h => coord_strict T h⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    rfl
  right_inv T := by
    have ext_labels (A B : DiagramBridge.CoordinateTableau x.val) (he : A.labels = B.labels) : A = B := by
      cases A with
      | mk e hr hc =>
        cases B with
        | mk q hr' hc' =>
          change e = q at he
          cases he
          rfl
    apply ext_labels
    exact Equiv.ext (fun a => rfl)

/-- Row insertion is unnecessary for the dimension identity: each diagram's
cover recursion is the recursion of standard tableaux in the registered problem. -/
theorem young_squares_factorial (n : ℕ) :
    (∑ w : {w : Shape n // Antitone w ∧ ∑ i, (w i).val = n},
      Fintype.card (Tableau w.val)^2) = n.factorial := by
  let e := DiagramBridge.shapeEquiv n
  calc
    _ = ∑ w, pathCount n (e w)^2 := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      let ht := DiagramBridge.tableauEquiv w.val w.property.1 (e w).property
      exact Fintype.card_congr (ht.trans (numberingEquiv (e w)).symm)
    _ = ∑ x : Rank n, pathCount n x^2 := e.sum_comp (fun x => pathCount n x^2)
    _ = n.factorial := shape_path_factorial n

end SpanningTreeFormulas.YoungDimensions
end

section
open OMA.S_mo_506164
open scoped Classical BigOperators

namespace SpanningTreeFormulas

/-- The dimension count and the adjacent-transposition presentation suffice for the
registered permutohedron spectrum; all the Young-matrix identifications are internal. -/
theorem permutohedron_spectrum_of_presentation_and_count
    (presentation : ∀ n : ℕ, ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n+1))),
      ∀ i, cs.simple i = adjacentSwap i)
    (dimension : ∀ n : ℕ, Fintype.card (Equiv.Perm (Fin (n+1))) =
      ∑ a : Option ↥(nontrivialShapes n), Fintype.card (Tableau (regularShape a)) ^ 2) :
    OMA.R_mo_506164_R1.H2 := by
  intro n
  obtain ⟨cs,hs⟩ := presentation n
  let ρ (a : Option ↥(nontrivialShapes n)) := youngRepresentation (regularShape_antitone a) cs
  have hg (a) (i : Fin n) : ρ a (adjacentSwap i) = generator (regularShape a) i :=
    youngRepresentation_swap (regularShape_antitone a) cs hs i
  exact regular_graph_charpoly ρ hg (Regular.hasRegularCharacter_young regularShape
    regularShape_antitone (regularShape_injective n) ρ hg (dimension n))

/-- Once the adjacent-transposition presentation is supplied, the counting and spectral
steps are unconditional. The dimension formula comes from the Young lattice. -/
theorem permutohedron_spectrum_of_adjacent_presentation
    (presentation : ∀ n : ℕ, ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n+1))),
      ∀ i, cs.simple i = adjacentSwap i) : OMA.R_mo_506164_R1.H2 := by
  apply permutohedron_spectrum_of_presentation_and_count presentation
  intro n
  let e := regularShapeEquiv n
  let size (w : {w : Shape (n+1) // Antitone w ∧ ∑ i, (w i).val = n+1}) :=
    Fintype.card (Tableau w.val)^2
  calc
    _ = (n+1).factorial := by simp [Fintype.card_perm]
    _ = ∑ w, size w := (YoungDimensions.young_squares_factorial (n+1)).symm
    _ = ∑ a, size (e a) := (e.sum_comp size).symm
    _ = _ := rfl

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped Classical

namespace SpanningTreeFormulas

/-- The type A Coxeter system on the permutations of the labels used in the
registered graphs and tableaux. -/
noncomputable def adjacentSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n+1))) :=
  TauCeti.permCoxeterSystem (n+1)

theorem adjacentSystem_simple {n : ℕ} (i : Fin n) :
    (adjacentSystem n).simple i = adjacentSwap i := by
  change (TauCeti.permCoxeterSystem (n+1)).simple i = Equiv.swap i.castSucc i.succ
  rw [TauCeti.permCoxeterSystem_simple]
  exact TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ i

/-- Young's orthogonal action on standard tableaux, a homomorphism on the
actual permutation group of the problem. -/
noncomputable def youngPermRepresentation {n : ℕ} {w : Shape (n+1)} (hw : Antitone w) :
    Equiv.Perm (Fin (n+1)) →* Matrix (Tableau w) (Tableau w) ℝ :=
  youngRepresentation hw (adjacentSystem n)

@[simp] theorem youngPermRepresentation_swap {n : ℕ} {w : Shape (n+1)}
    (hw : Antitone w) (i : Fin n) :
    youngPermRepresentation hw (adjacentSwap i) = generator w i :=
  youngRepresentation_swap hw (adjacentSystem n) adjacentSystem_simple i

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped Classical BigOperators

namespace SpanningTreeFormulas

theorem complete_permutohedron_spectrum : OMA.R_mo_506164_R1.H2 :=
  permutohedron_spectrum_of_adjacent_presentation fun n => ⟨adjacentSystem n, adjacentSystem_simple⟩

end SpanningTreeFormulas
end

theorem OMA.solution : OMA.R_mo_506164_R1.H2 :=
  SpanningTreeFormulas.complete_permutohedron_spectrum
