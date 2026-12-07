import OMAStatements.S_mo_300822
import Mathlib

/-!
# Eigenspaces and covering relations of twisted involutions

Affirmative, classification-free proof of `OMA.S_mo_300822.main` (MathOverflow 300822, posed by
Allen Knutson): for every finite reduced crystallographic root pairing `P : RootPairing ι ℂ M N`
with base `b` and involutive automorphism `θ : P.Aut` stabilizing `b.support`, and every covering
relation `v ⋖ w` in the subposet of `θ`-twisted involutions `{w ∈ W : θ w θ⁻¹ = w⁻¹}` under the
strong Bruhat order, the quotient `E_-(w) / (E_-(w) ∩ E_-(v))` of `(-1)`-eigenspaces of `w θ` and
`v θ` on `M = 𝔱*` has complex dimension `1`.

## Proof outline
1. Split `M = P.rootSpan ℂ ⊕ Z` (`Z = ⨅ i, ker (P.coroot' i)`) where `W` acts trivially on `Z`
   and `θ(Z) = Z`, and complexify the real span `V` of the simple roots `b.support` to reduce the
   quotient dimension over `ℂ` to `finrank_ℝ E_-^ℝ(w) - finrank_ℝ (E_-^ℝ(w) ⊓ E_-^ℝ(v))` on `V`.
2. Establish the strong exchange condition, deletion condition, strong Bruhat lifting, and twisted
   involution cover descent: whenever `i ∈ D_L(w) ∩ D_L(v)` and `s_i w ≠ w s_{θ(i)}`, the cover
   `v ⋖ w` descends to a cover `(s_i ∘ v) ⋖ s_i w s_{θ(i)}` of strictly smaller Coxeter length.
3. Average an inner product on `V` over the finite Weyl group `W` and `{1, θ}` to construct a
   `θ`-fixed strictly dominant vector `ρ ∈ V`. Strict decrease of `B(w ρ, ρ)` along strong Bruhat
   steps together with Cauchy-Schwarz forces `E_-^ℝ(w) ⊄ E_-^ℝ(v)` for `v < w`, giving codimension
   at least `1`.
4. Show via minimal parabolic coset representatives `W_J \ W` (`J = D_L(w)`) and pairing with `ρ`
   that if `D_L(w) ⊆ D_L(v)` and `v < w`, not all `i ∈ D_L(w)` can satisfy `s_i w = w s_{θ(i)}`.
5. Conclude by strong induction on `ℓ(w)`: if `∃ i ∈ D_L(w) \ D_L(v)`, then `v = s_i ∘ w` and
   either `E_-^ℝ(w) = E_-^ℝ(v) ⊕ ℝ α_i` or `E_-^ℝ(w) = s_i(E_-^ℝ(v))`; otherwise pick `i ∈ D_L(w)`
   with `s_i w ≠ w s_{θ(i)}`, apply the induction hypothesis to `(s_i ∘ v) ⋖ s_i w s_{θ(i)}`, and
   transport back by the orthogonal reflection `s_i`.
-/

noncomputable section

namespace MO300822

open Set Function Submodule RootPairing OMA.S_mo_300822

section Setup

variable {ι M N : Type*} [Finite ι]
  [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]

/-! ### Section 1: Reflections, conjugation, central torus, and finiteness of the Weyl group -/

abbrev sRefl (k : ι) : P.weylGroup := weylGroup.ofIdx P k

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma aut_conj_reflection (g : P.Aut) (k : ι) :
    g * Equiv.reflection P k * g⁻¹ = Equiv.reflection P (g.indexEquiv k) := by
  apply Equiv.weightHom_injective P
  ext x
  change g • (P.reflection k (g⁻¹ • x)) = P.reflection (g.indexEquiv k) x
  rw [P.reflection_apply, P.reflection_apply, smul_sub,
    show g • (g⁻¹ • x) = x from by rw [← mul_smul, mul_inv_cancel, one_smul],
    smul_comm, ← Equiv.root_indexEquiv_eq_smul]
  congr 2
  have htr := Hom.weight_coweight_transpose_apply P P (P.coroot k) g⁻¹.toHom
  have h1 : P.toLinearMap (g⁻¹ • x) (P.coroot k) =
      P.toLinearMap x (g⁻¹.coweightMap (P.coroot k)) := LinearMap.congr_fun htr x
  have hcor : g⁻¹.coweightMap (P.coroot k) = P.coroot (g.indexEquiv k) :=
    Hom.coroot_coweightMap_apply P P k g⁻¹.toHom
  rw [hcor] at h1
  exact h1

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma sRefl_mul_self (k : ι) : sRefl P k * sRefl P k = 1 := by
  apply Subtype.ext
  change Equiv.reflection P k * Equiv.reflection P k = 1
  simpa [Equiv.reflection_inv] using mul_inv_cancel (Equiv.reflection P k)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma sRefl_inv (k : ι) : (sRefl P k)⁻¹ = sRefl P k :=
  inv_eq_of_mul_eq_one_right (sRefl_mul_self P k)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma sRefl_conj (w : P.weylGroup) (k : ι) :
    w * sRefl P k * w⁻¹ = sRefl P (w.1.indexEquiv k) :=
  Subtype.ext (aut_conj_reflection P w.1 k)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma sRefl_reflectionPerm (j i : ι) :
    sRefl P (P.reflectionPerm j i) = sRefl P j * sRefl P i * sRefl P j := by
  have h := sRefl_conj P (sRefl P j) i
  rw [sRefl_inv] at h
  exact h.symm

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma sRefl_neg (i : ι) : sRefl P (P.reflectionPerm i i) = sRefl P i := by
  rw [sRefl_reflectionPerm, sRefl_mul_self, one_mul]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma aut_conj_mem_weylGroup (g : P.Aut) {u : P.Aut} (hu : u ∈ P.weylGroup) :
    g * u * g⁻¹ ∈ P.weylGroup := by
  refine weylGroup.induction P ?_ ?_ ?_ hu
  · intro i
    rw [aut_conj_reflection]
    exact P.reflection_mem_weylGroup _
  · simp
  · intro x y _ _ hx hy
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact P.weylGroup.mul_mem hx hy

def conjAut (g : P.Aut) (w : P.weylGroup) : P.weylGroup :=
  ⟨g * w.1 * g⁻¹, aut_conj_mem_weylGroup P g w.2⟩

def centerSub : Submodule ℂ M := ⨅ i : ι, LinearMap.ker (P.coroot' i)

omit [Module.Finite ℂ M] [P.IsReduced] in
lemma isCompl_rootSpan_centerSub : IsCompl (P.rootSpan ℂ) (centerSub P) := by
  cases nonempty_fintype ι
  have heq : centerSub P = LinearMap.ker P.RootForm := by
    rw [P.ker_rootForm_eq_dualAnnihilator, P.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot']
    rfl
  rw [heq]
  exact P.isCompl_rootSpan_ker_rootForm

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma weylGroup_fixes_center (w : P.weylGroup) {z : M} (hz : z ∈ centerSub P) :
    w.1 • z = z := by
  refine weylGroup.induction P ?_ ?_ ?_ w.2
  · intro i
    change P.reflection i z = z
    have hzi : P.coroot' i z = 0 := (Submodule.mem_iInf _).mp hz i
    rw [P.reflection_apply, hzi, zero_smul, sub_zero]
  · exact one_smul _ z
  · intro x y _ _ hx hy
    rw [mul_smul, hy, hx]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma aut_maps_center (g : P.Aut) {z : M} (hz : z ∈ centerSub P) :
    g • z ∈ centerSub P := by
  rw [centerSub, Submodule.mem_iInf]
  intro i
  rw [LinearMap.mem_ker]
  have htr := Hom.weight_coweight_transpose_apply P P (P.coroot i) g.toHom
  have h1 := LinearMap.congr_fun htr z
  have hcor := Hom.coroot_coweightMap_apply P P i g.toHom
  have hz' : P.coroot' (g.indexEquiv.symm i) z = 0 :=
    (Submodule.mem_iInf _).mp hz (g.indexEquiv.symm i)
  change P.toLinearMap (g.weightMap z) (P.coroot i) = 0
  have h1' : P.toLinearMap (g.weightMap z) (P.coroot i) =
      P.toLinearMap z (g.coweightMap (P.coroot i)) := h1
  rw [h1', hcor]
  exact hz'

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma aut_maps_rootSpan (g : P.Aut) {x : M} (hx : x ∈ P.rootSpan ℂ) :
    g • x ∈ P.rootSpan ℂ := by
  refine Submodule.span_induction ?_ (by rw [smul_zero]; exact zero_mem _) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    rw [← Equiv.root_indexEquiv_eq_smul]
    exact Submodule.subset_span (mem_range_self _)
  · intro a b _ _ ha hb; rw [smul_add]; exact add_mem ha hb
  · intro c a _ ha; rw [smul_comm]; exact smul_mem _ c ha

omit [Module.Finite ℂ M] [P.IsReduced] in
lemma weylGroup_indexEquiv_injective :
    Injective (fun w : P.weylGroup => w.1.indexEquiv) := by
  suffices h1 : ∀ w : P.weylGroup, w.1.indexEquiv = Equiv.refl ι → w = 1 by
    intro u v huv
    have : (u⁻¹ * v).1.indexEquiv = Equiv.refl ι := by
      ext i
      have huv' : u.1.indexEquiv = v.1.indexEquiv := huv
      change u.1.indexEquiv.symm (v.1.indexEquiv i) = i
      rw [← huv']; exact u.1.indexEquiv.symm_apply_apply i
    exact inv_mul_eq_one.mp (h1 (u⁻¹ * v) this)
  intro w hw
  apply Subtype.ext
  apply Equiv.weightHom_injective P
  ext x
  have hsup : P.rootSpan ℂ ⊔ centerSub P = ⊤ := (isCompl_rootSpan_centerSub P).sup_eq_top
  obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : x ∈ _)
  have hr_fix : w.1 • r = r := by
    refine Submodule.span_induction ?_ (smul_zero w.1) ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      rw [← Equiv.root_indexEquiv_eq_smul, hw]; rfl
    · intro a b _ _ ha hb; rw [smul_add, ha, hb]
    · intro c a _ ha; rw [smul_comm, ha]
  change w.1 • (r + z) = r + z
  rw [smul_add, hr_fix, weylGroup_fixes_center P w hz]

omit [Module.Finite ℂ M] [P.IsReduced] in
lemma finite_weylGroup : Finite P.weylGroup :=
  Finite.of_injective _ (weylGroup_indexEquiv_injective P)

/-! ### Section 2: Coxeter length, exchange condition, and strong Bruhat lifting -/

variable (b : P.Base)

def IsSimpleWord (l : List ι) : Prop := ∀ i ∈ l, i ∈ b.support

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma simpleWordProd_nil : simpleWordProd P ([] : List ι) = 1 := rfl

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma simpleWordProd_cons (i : ι) (l : List ι) :
    simpleWordProd P (i :: l) = sRefl P i * simpleWordProd P l := by
  simp [simpleWordProd]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma simpleWordProd_append (l₁ l₂ : List ι) :
    simpleWordProd P (l₁ ++ l₂) = simpleWordProd P l₁ * simpleWordProd P l₂ := by
  simp [simpleWordProd]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma simpleWordProd_reverse (l : List ι) :
    simpleWordProd P l.reverse = (simpleWordProd P l)⁻¹ := by
  induction l with
  | nil => simp [simpleWordProd]
  | cons i l ih =>
    simp only [simpleWordProd, List.map_reverse] at ih ⊢
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih, List.prod_cons,
      List.prod_nil, mul_one, List.prod_cons, mul_inv_rev, sRefl_inv]

omit [Module.Finite ℂ M] in
lemma exists_simpleWord (w : P.weylGroup) :
    ∃ l : List ι, IsSimpleWord P b l ∧ simpleWordProd P l = w := by
  have hrefl : ∀ k : ι, ∃ l : List ι, IsSimpleWord P b l ∧ simpleWordProd P l = sRefl P k := by
    intro k
    refine b.induction_reflect (p := fun r =>
      ∃ l : List ι, IsSimpleWord P b l ∧ simpleWordProd P l = sRefl P r) k ?_ ?_ ?_
    · rintro i ⟨l, hl, hprod⟩
      exact ⟨l, hl, by rwa [sRefl_neg]⟩
    · intro i hi
      exact ⟨[i], fun j hj => by rw [List.mem_singleton.mp hj]; exact hi,
        by simp [simpleWordProd]⟩
    · rintro i j ⟨l, hl, hprod⟩ hj
      refine ⟨[j] ++ l ++ [j], ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (rfl | hrl) | rfl
        · exact hj
        · exact hl r hrl
        · exact hj
      · rw [simpleWordProd_append, simpleWordProd_append, hprod, sRefl_reflectionPerm]
        simp [simpleWordProd, mul_assoc]
  suffices h : ∀ (u : P.Aut) (hu : u ∈ P.weylGroup),
      ∃ l : List ι, IsSimpleWord P b l ∧ simpleWordProd P l = ⟨u, hu⟩ from h w.1 w.2
  intro u hu
  refine weylGroup.induction P ?_ ?_ ?_ hu
  · intro i; exact hrefl i
  · exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  · rintro x y _ _ ⟨lx, hlx, hpx⟩ ⟨ly, hly, hpy⟩
    refine ⟨lx ++ ly, fun i hi => ?_, ?_⟩
    · rcases List.mem_append.mp hi with h | h
      · exact hlx i h
      · exact hly i h
    · rw [simpleWordProd_append, hpx, hpy]; rfl

omit [Module.Finite ℂ M] in
lemma exists_reducedWord (w : P.weylGroup) :
    ∃ l : List ι, IsSimpleWord P b l ∧ simpleWordProd P l = w ∧
      l.length = coxeterLength P b w := by
  have hne : {n : ℕ | ∃ l : List ι, (∀ i ∈ l, i ∈ b.support) ∧
      simpleWordProd P l = w ∧ l.length = n}.Nonempty := by
    obtain ⟨l, hl, hp⟩ := exists_simpleWord P b w
    exact ⟨l.length, l, hl, hp, rfl⟩
  exact Nat.sInf_mem hne

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma coxeterLength_le_of_word {w : P.weylGroup} {l : List ι}
    (hl : IsSimpleWord P b l) (hp : simpleWordProd P l = w) :
    coxeterLength P b w ≤ l.length :=
  Nat.sInf_le ⟨l, hl, hp, rfl⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma coxeterLength_one : coxeterLength P b 1 = 0 :=
  Nat.eq_zero_of_le_zero (coxeterLength_le_of_word P b
    (fun _ h => False.elim (List.not_mem_nil h)) rfl)

omit [Module.Finite ℂ M] in
lemma eq_one_of_coxeterLength_eq_zero {w : P.weylGroup} (h : coxeterLength P b w = 0) :
    w = 1 := by
  obtain ⟨l, _, hp, hlen⟩ := exists_reducedWord P b w
  rw [h] at hlen
  rw [← hp, List.eq_nil_of_length_eq_zero hlen]; rfl

omit [Module.Finite ℂ M] in
lemma coxeterLength_mul_le (u v : P.weylGroup) :
    coxeterLength P b (u * v) ≤ coxeterLength P b u + coxeterLength P b v := by
  obtain ⟨lu, hlu, hpu, hlenu⟩ := exists_reducedWord P b u
  obtain ⟨lv, hlv, hpv, hlenv⟩ := exists_reducedWord P b v
  rw [← hlenu, ← hlenv, ← List.length_append]
  refine coxeterLength_le_of_word P b (fun i hi => ?_) ?_
  · rcases List.mem_append.mp hi with h | h
    · exact hlu i h
    · exact hlv i h
  · rw [simpleWordProd_append, hpu, hpv]

omit [Module.Finite ℂ M] in
lemma coxeterLength_inv (w : P.weylGroup) :
    coxeterLength P b w⁻¹ = coxeterLength P b w := by
  have hle : ∀ u : P.weylGroup, coxeterLength P b u⁻¹ ≤ coxeterLength P b u := fun u => by
    obtain ⟨l, hl, hp, hlen⟩ := exists_reducedWord P b u
    rw [← hlen, ← List.length_reverse]
    exact coxeterLength_le_of_word P b (fun i hi => hl i (List.mem_reverse.mp hi))
      (by rw [simpleWordProd_reverse, hp])
  exact le_antisymm (hle w) (by simpa using hle w⁻¹)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma coxeterLength_sRefl_le_one {i : ι} (hi : i ∈ b.support) :
    coxeterLength P b (sRefl P i) ≤ 1 := by
  exact coxeterLength_le_of_word P b (w := sRefl P i) (l := [i])
    (fun j hj => by rw [List.mem_singleton.mp hj]; exact hi) (by simp [simpleWordProd])

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isPos_neg_iff (k : ι) :
    b.IsPos (P.reflectionPerm k k) ↔ ¬ b.IsPos k := by
  let _ := P.indexNeg
  exact RootPairing.Base.IsPos.neg_iff_not b k

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isPos_reflectionPerm_neg (g : P.Aut) (k : ι) :
    g.indexEquiv (P.reflectionPerm k k) = P.reflectionPerm (g.indexEquiv k) (g.indexEquiv k) := by
  apply P.root.injective
  rw [Equiv.root_indexEquiv_eq_smul, root_reflectionPerm, reflection_apply_self, smul_neg,
    ← Equiv.root_indexEquiv_eq_smul, root_reflectionPerm, reflection_apply_self]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
lemma reflection_det_neg_one (k : ι) :
    LinearMap.det (P.reflection k).toLinearMap = -1 := by
  let f : M →ₗ[ℂ] ℂ := P.coroot' k
  have hfk : f (P.root k) = 2 := P.root_coroot_two k
  let bK := Module.finBasis ℂ (LinearMap.ker f)
  let n := Module.finrank ℂ (LinearMap.ker f)
  let v : Fin (n + 1) → M := Fin.cases (P.root k) (fun r => (bK r).1)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    have h0 : g 0 = 0 := by
      have hf := congr_arg f hsum
      rw [map_sum, map_zero, Fin.sum_univ_succ] at hf
      have htail : ∑ r : Fin n, f (g r.succ • v r.succ) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hr : f (bK r).1 = 0 := (bK r).2
          simp [v, hr]
      rw [htail, add_zero] at hf
      change f (g 0 • P.root k) = 0 at hf
      rw [map_smul, hfk, smul_eq_mul] at hf
      exact (mul_eq_zero.mp hf).resolve_right (by norm_num)
    have hsum' : ∑ r : Fin n, g r.succ • bK r = 0 := by
      rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at hsum
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hsum
    have hsucc := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun r => g r.succ) hsum'
    intro r; refine Fin.cases h0 hsucc r
  have hsp : Submodule.span ℂ (range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    set c : ℂ := f x / 2
    have hker : x - c • P.root k ∈ LinearMap.ker f := by
      change f (x - c • P.root k) = 0
      dsimp only [c]; rw [map_sub, map_smul, hfk, smul_eq_mul]; ring
    have hexp := bK.sum_repr ⟨x - c • P.root k, hker⟩
    have hx_eq : x = c • v 0 + ∑ r : Fin n, bK.repr ⟨x - c • P.root k, hker⟩ r • v r.succ := by
      have hval : ∑ r : Fin n, bK.repr ⟨x - c • P.root k, hker⟩ r • (bK r).1 =
          x - c • P.root k := by
        have := congr_arg Subtype.val hexp
        rwa [AddSubmonoidClass.coe_finsetSum] at this
      change x = c • P.root k + ∑ r : Fin n, bK.repr ⟨x - c • P.root k, hker⟩ r • (bK r).1
      rw [hval, add_sub_cancel]
    rw [hx_eq]
    exact add_mem (Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.succ, rfl⟩))
  let bas := Module.Basis.mk hli hsp.ge
  let d : Fin (n + 1) → ℂ := Fin.cases (-1) (fun _ => 1)
  have hmat : LinearMap.toMatrix bas bas (P.reflection k).toLinearMap = Matrix.diagonal d := by
    ext r j
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases ?_ (fun j' => ?_) j
    · have hv0 : P.reflection k (bas 0) = (-1 : ℂ) • bas 0 := by
        simp only [bas, Module.Basis.mk_apply, v, Fin.cases_zero, reflection_apply_self,
          neg_one_smul]
      change (bas.repr (P.reflection k (bas 0))) r = Matrix.diagonal d r 0
      rw [hv0, map_smul, bas.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hr : r = 0
      · subst hr; simp [d]
      · have h0r : (0 : Fin (n + 1)) ≠ r := Ne.symm hr
        simp [hr, h0r]
    · have hvj : P.reflection k (bas j'.succ) = bas j'.succ := by
        have hfj : f (bK j').1 = 0 := (bK j').2
        simp only [bas, Module.Basis.mk_apply, v, Fin.cases_succ]
        rw [P.reflection_apply, hfj, zero_smul, sub_zero]
      change (bas.repr (P.reflection k (bas j'.succ))) r = Matrix.diagonal d r j'.succ
      rw [hvj, bas.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hr : r = j'.succ
      · subst hr; simp [d]
      · have hjr : j'.succ ≠ r := Ne.symm hr
        simp [hr, hjr]
  rw [← LinearMap.det_toMatrix bas, hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [d]

lemma weylGroup_det (w : P.weylGroup) :
    LinearMap.det (Equiv.weightHom P w.1).toLinearMap = (-1 : ℂ) ^ coxeterLength P b w := by
  suffices h : ∀ l : List ι,
      LinearMap.det (Equiv.weightHom P (simpleWordProd P l).1).toLinearMap =
        (-1 : ℂ) ^ l.length by
    obtain ⟨l, _, hp, hlen⟩ := exists_reducedWord P b w
    rw [← hlen, ← hp]; exact h l
  intro l
  induction l with
  | nil => simp [simpleWordProd]
  | cons i l ih =>
    rw [simpleWordProd_cons, List.length_cons, pow_succ']
    have hmul : (Equiv.weightHom P (sRefl P i * simpleWordProd P l).1).toLinearMap =
        (P.reflection i).toLinearMap ∘ₗ
          (Equiv.weightHom P (simpleWordProd P l).1).toLinearMap := rfl
    rw [hmul, LinearMap.det_comp, reflection_det_neg_one P i, ih, mul_comm]

lemma coxeterLength_sRefl_mul_ne (k : ι) (w : P.weylGroup) :
    coxeterLength P b (sRefl P k * w) ≠ coxeterLength P b w := by
  intro heq
  have hd1 := weylGroup_det P b (sRefl P k * w)
  have hd2 := weylGroup_det P b w
  have hmul : (Equiv.weightHom P (sRefl P k * w).1).toLinearMap =
      (P.reflection k).toLinearMap ∘ₗ (Equiv.weightHom P w.1).toLinearMap := rfl
  rw [hmul, LinearMap.det_comp, reflection_det_neg_one P k, hd2, heq] at hd1
  have hnz : (-1 : ℂ) ^ coxeterLength P b w ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (-1 : ℂ) * (-1 : ℂ) ^ coxeterLength P b w =
      (1 : ℂ) * (-1 : ℂ) ^ coxeterLength P b w := by rw [one_mul, hd1]
  have : (-1 : ℂ) = 1 := mul_right_cancel₀ hnz h1
  norm_num at this

omit [Module.Finite ℂ M] in
lemma strong_exchange {l : List ι} (hl : IsSimpleWord P b l) {k : ι}
    (hk : b.IsPos k) (hneg : ¬ b.IsPos ((simpleWordProd P l)⁻¹.1.indexEquiv k)) :
    ∃ l₁ l₂ : List ι, ∃ i : ι, l = l₁ ++ i :: l₂ ∧
      k = (simpleWordProd P l₁).1.indexEquiv i ∧
      sRefl P k * simpleWordProd P l = simpleWordProd P (l₁ ++ l₂) := by
  induction l generalizing k with
  | nil => exact False.elim (hneg hk)
  | cons j l ih =>
    have hj : j ∈ b.support := hl j List.mem_cons_self
    have hl' : IsSimpleWord P b l := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    by_cases hkj : k = j
    · subst hkj
      refine ⟨[], l, k, rfl, rfl, ?_⟩
      rw [List.nil_append, simpleWordProd_cons, ← mul_assoc, sRefl_mul_self, one_mul]
    · have hk' : b.IsPos (P.reflectionPerm j k) := hk.reflectionPerm hj hkj
      have hneg' : ¬ b.IsPos ((simpleWordProd P l)⁻¹.1.indexEquiv (P.reflectionPerm j k)) := by
        rw [simpleWordProd_cons, mul_inv_rev, sRefl_inv] at hneg
        exact hneg
      obtain ⟨l₁, l₂, i, rfl, hki, hprod⟩ := ih hl' hk' hneg'
      refine ⟨j :: l₁, l₂, i, rfl, ?_, ?_⟩
      · rw [simpleWordProd_cons]
        change k = P.reflectionPerm j ((simpleWordProd P l₁).1.indexEquiv i)
        rw [← hki, P.reflectionPerm_involutive j k]
      · have hsk : sRefl P k = sRefl P j * sRefl P (P.reflectionPerm j k) * sRefl P j := by
          have := sRefl_reflectionPerm P j (P.reflectionPerm j k)
          rwa [P.reflectionPerm_involutive j k] at this
        rw [List.cons_append, simpleWordProd_cons, simpleWordProd_cons, hsk]
        calc sRefl P j * sRefl P (P.reflectionPerm j k) * sRefl P j *
              (sRefl P j * simpleWordProd P (l₁ ++ i :: l₂))
            = sRefl P j * (sRefl P (P.reflectionPerm j k) *
                simpleWordProd P (l₁ ++ i :: l₂)) := by
              simp only [mul_assoc]
              rw [← mul_assoc (sRefl P j) (sRefl P j), sRefl_mul_self, one_mul]
          _ = sRefl P j * simpleWordProd P (l₁ ++ l₂) := by rw [hprod]

omit [Module.Finite ℂ M] in
lemma coxeterLength_sRefl_mul_lt_of_not_isPos {w : P.weylGroup} {k : ι}
    (hk : b.IsPos k) (hneg : ¬ b.IsPos ((w⁻¹).1.indexEquiv k)) :
    coxeterLength P b (sRefl P k * w) < coxeterLength P b w := by
  obtain ⟨l, hl, hpw, hlen⟩ := exists_reducedWord P b w
  rw [← hpw] at hneg ⊢
  obtain ⟨l₁, l₂, i, rfl, _, hprod⟩ := strong_exchange P b hl hk hneg
  rw [hprod, hpw, ← hlen]
  have hsub : IsSimpleWord P b (l₁ ++ l₂) := fun r hr => by
    apply hl r
    simp only [List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  refine (coxeterLength_le_of_word P b hsub rfl).trans_lt ?_
  simp

omit [Module.Finite ℂ M] in
lemma isPos_inv_of_coxeterLength_lt {w : P.weylGroup} {k : ι}
    (hk : b.IsPos k) (hlt : coxeterLength P b w < coxeterLength P b (sRefl P k * w)) :
    b.IsPos ((w⁻¹).1.indexEquiv k) := by
  by_contra hneg
  exact not_lt_of_gt hlt (coxeterLength_sRefl_mul_lt_of_not_isPos P b hk hneg)

def IsLeftDescent (w : P.weylGroup) (i : ι) : Prop :=
  coxeterLength P b (sRefl P i * w) < coxeterLength P b w

def IsRightDescent (w : P.weylGroup) (i : ι) : Prop :=
  coxeterLength P b (w * sRefl P i) < coxeterLength P b w

omit [Module.Finite ℂ M] in
lemma isLeftDescent_iff_not_isPos {w : P.weylGroup} {i : ι} (hi : i ∈ b.support) :
    IsLeftDescent P b w i ↔ ¬ b.IsPos ((w⁻¹).1.indexEquiv i) := by
  refine ⟨fun hlt hpos => ?_,
    coxeterLength_sRefl_mul_lt_of_not_isPos P b (b.isPos_of_mem_support hi)⟩
  have hneg' : ¬ b.IsPos (((sRefl P i * w)⁻¹).1.indexEquiv i) := by
    rw [mul_inv_rev, sRefl_inv]
    change ¬ b.IsPos ((w⁻¹).1.indexEquiv (P.reflectionPerm i i))
    rwa [isPos_reflectionPerm_neg, isPos_neg_iff, not_not]
  have hlt' := coxeterLength_sRefl_mul_lt_of_not_isPos P b (b.isPos_of_mem_support hi) hneg'
  rw [← mul_assoc, sRefl_mul_self, one_mul] at hlt'
  exact lt_asymm hlt hlt'

omit [Module.Finite ℂ M] in
lemma coxeterLength_sRefl_mul_of_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hd : IsLeftDescent P b w i) :
    coxeterLength P b w = coxeterLength P b (sRefl P i * w) + 1 := by
  have hle : coxeterLength P b w ≤ coxeterLength P b (sRefl P i * w) + 1 := by
    calc coxeterLength P b w
        = coxeterLength P b (sRefl P i * (sRefl P i * w)) := by
          rw [← mul_assoc, sRefl_mul_self, one_mul]
      _ ≤ coxeterLength P b (sRefl P i) + coxeterLength P b (sRefl P i * w) :=
          coxeterLength_mul_le P b _ _
      _ ≤ 1 + coxeterLength P b (sRefl P i * w) :=
          Nat.add_le_add_right (coxeterLength_sRefl_le_one P b hi) _
      _ = coxeterLength P b (sRefl P i * w) + 1 := Nat.add_comm _ _
  have hlt : coxeterLength P b (sRefl P i * w) < coxeterLength P b w := hd
  omega

lemma coxeterLength_sRefl_mul_of_not_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hnd : ¬ IsLeftDescent P b w i) :
    coxeterLength P b (sRefl P i * w) = coxeterLength P b w + 1 := by
  have hne := coxeterLength_sRefl_mul_ne P b i w
  have hlt : coxeterLength P b w < coxeterLength P b (sRefl P i * w) :=
    lt_of_le_of_ne (not_lt.mp hnd) hne.symm
  have hd' : IsLeftDescent P b (sRefl P i * w) i := by
    change coxeterLength P b (sRefl P i * (sRefl P i * w)) < _
    rwa [← mul_assoc, sRefl_mul_self, one_mul]
  have heq := coxeterLength_sRefl_mul_of_descent P b hi hd'
  rwa [← mul_assoc, sRefl_mul_self, one_mul] at heq

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma not_isLeftDescent_sRefl_mul {w : P.weylGroup} {i : ι} (hd : IsLeftDescent P b w i) :
    ¬ IsLeftDescent P b (sRefl P i * w) i := by
  intro h
  change coxeterLength P b (sRefl P i * (sRefl P i * w)) < _ at h
  rw [← mul_assoc, sRefl_mul_self, one_mul] at h
  exact lt_asymm hd h

lemma isLeftDescent_sRefl_mul {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hnd : ¬ IsLeftDescent P b w i) :
    IsLeftDescent P b (sRefl P i * w) i := by
  change coxeterLength P b (sRefl P i * (sRefl P i * w)) < _
  rw [← mul_assoc, sRefl_mul_self, one_mul, coxeterLength_sRefl_mul_of_not_descent P b hi hnd]
  exact Nat.lt_succ_self _

omit [Module.Finite ℂ M] in
lemma isRightDescent_iff_left_inv (w : P.weylGroup) (i : ι) :
    IsRightDescent P b w i ↔ IsLeftDescent P b w⁻¹ i := by
  unfold IsRightDescent IsLeftDescent
  rw [← coxeterLength_inv P b (w * sRefl P i), mul_inv_rev, sRefl_inv, coxeterLength_inv P b w]

omit [Module.Finite ℂ M] in
lemma isRightDescent_iff_not_isPos {w : P.weylGroup} {i : ι} (hi : i ∈ b.support) :
    IsRightDescent P b w i ↔ ¬ b.IsPos (w.1.indexEquiv i) := by
  rw [isRightDescent_iff_left_inv, isLeftDescent_iff_not_isPos P b hi, inv_inv]

omit [Module.Finite ℂ M] in
lemma coxeterLength_mul_sRefl_of_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hd : IsRightDescent P b w i) :
    coxeterLength P b w = coxeterLength P b (w * sRefl P i) + 1 := by
  have := coxeterLength_sRefl_mul_of_descent P b hi ((isRightDescent_iff_left_inv P b w i).mp hd)
  rwa [coxeterLength_inv, ← sRefl_inv P i, ← mul_inv_rev, coxeterLength_inv] at this

lemma coxeterLength_mul_sRefl_of_not_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hnd : ¬ IsRightDescent P b w i) :
    coxeterLength P b (w * sRefl P i) = coxeterLength P b w + 1 := by
  have := coxeterLength_sRefl_mul_of_not_descent P b hi
    (fun h => hnd ((isRightDescent_iff_left_inv P b w i).mpr h))
  rwa [coxeterLength_inv, ← sRefl_inv P i, ← mul_inv_rev, coxeterLength_inv] at this

omit [Module.Finite ℂ M] in
lemma exists_leftDescent_of_ne_one {w : P.weylGroup} (hw : w ≠ 1) :
    ∃ i ∈ b.support, IsLeftDescent P b w i := by
  obtain ⟨l, hl, hp, hlen⟩ := exists_reducedWord P b w
  cases l with
  | nil => exact False.elim (hw hp.symm)
  | cons i l' =>
    have hi : i ∈ b.support := hl i List.mem_cons_self
    have hl' : IsSimpleWord P b l' := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    refine ⟨i, hi, ?_⟩
    have hprod : sRefl P i * w = simpleWordProd P l' := by
      rw [← hp, simpleWordProd_cons, ← mul_assoc, sRefl_mul_self, one_mul]
    rw [IsLeftDescent, hprod, ← hlen, List.length_cons]
    exact (coxeterLength_le_of_word P b hl' rfl).trans_lt (Nat.lt_succ_self _)

omit [Module.Finite ℂ M] in
lemma exists_rightDescent_of_ne_one {w : P.weylGroup} (hw : w ≠ 1) :
    ∃ i ∈ b.support, IsRightDescent P b w i := by
  obtain ⟨i, hi, hd⟩ := exists_leftDescent_of_ne_one P b (inv_ne_one.mpr hw)
  exact ⟨i, hi, (isRightDescent_iff_left_inv P b w i).mpr hd⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatStep_pos {u u' : P.weylGroup} (h : BruhatStep P b u u') :
    ∃ k : ι, b.IsPos k ∧ u' = sRefl P k * u ∧ coxeterLength P b u < coxeterLength P b u' := by
  obtain ⟨k, heq, hlt⟩ := h
  by_cases hk : b.IsPos k
  · exact ⟨k, hk, heq, hlt⟩
  · exact ⟨P.reflectionPerm k k, (isPos_neg_iff P b k).mpr hk, by rwa [sRefl_neg], hlt⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLE_refl (w : P.weylGroup) : BruhatLE P b w w := Relation.ReflTransGen.refl

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLE_trans {u v w : P.weylGroup} (h1 : BruhatLE P b u v) (h2 : BruhatLE P b v w) :
    BruhatLE P b u w := Relation.ReflTransGen.trans h1 h2

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLE_of_step {u v : P.weylGroup} (h : BruhatStep P b u v) : BruhatLE P b u v :=
  Relation.ReflTransGen.single h

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma coxeterLength_lt_of_bruhatLT {v w : P.weylGroup} (h : BruhatLT P b v w) :
    coxeterLength P b v < coxeterLength P b w := by
  rcases h with ⟨hle, hne⟩
  induction hle with
  | refl => exact False.elim (hne rfl)
  | @tail a c _ hstep ih =>
    rcases hstep with ⟨_, _, hlt⟩
    by_cases hva : v = a
    · subst hva; exact hlt
    · exact (ih hva).trans hlt

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLE_antisymm {v w : P.weylGroup} (h1 : BruhatLE P b v w) (h2 : BruhatLE P b w v) :
    v = w := by
  by_contra hne
  exact lt_asymm (coxeterLength_lt_of_bruhatLT P b ⟨h1, hne⟩)
    (coxeterLength_lt_of_bruhatLT P b ⟨h2, Ne.symm hne⟩)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLT_of_le_of_length_lt {v w : P.weylGroup} (h : BruhatLE P b v w)
    (hl : coxeterLength P b v < coxeterLength P b w) : BruhatLT P b v w :=
  ⟨h, fun heq => lt_irrefl _ (heq ▸ hl)⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLT_trans {u v w : P.weylGroup} (h1 : BruhatLT P b u v) (h2 : BruhatLT P b v w) :
    BruhatLT P b u w :=
  bruhatLT_of_le_of_length_lt P b (bruhatLE_trans P b h1.1 h2.1)
    ((coxeterLength_lt_of_bruhatLT P b h1).trans (coxeterLength_lt_of_bruhatLT P b h2))

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma bruhatLT_sRefl_mul_of_descent {w : P.weylGroup} {i : ι} (hd : IsLeftDescent P b w i) :
    BruhatLT P b (sRefl P i * w) w :=
  bruhatLT_of_le_of_length_lt P b
    (bruhatLE_of_step P b ⟨i, by rw [← mul_assoc, sRefl_mul_self, one_mul], hd⟩) hd

lemma bruhatLT_sRefl_mul_of_not_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hnd : ¬ IsLeftDescent P b w i) :
    BruhatLT P b w (sRefl P i * w) := by
  have hlt : coxeterLength P b w < coxeterLength P b (sRefl P i * w) := by
    rw [coxeterLength_sRefl_mul_of_not_descent P b hi hnd]; exact Nat.lt_succ_self _
  exact bruhatLT_of_le_of_length_lt P b (bruhatLE_of_step P b ⟨i, rfl, hlt⟩) hlt

omit [Module.Finite ℂ M] in
lemma bruhatLE_inv {v w : P.weylGroup} (h : BruhatLE P b v w) : BruhatLE P b v⁻¹ w⁻¹ := by
  induction h with
  | refl => exact bruhatLE_refl P b _
  | @tail a c _ hstep ih =>
    rcases hstep with ⟨k, rfl, hlt⟩
    refine bruhatLE_trans P b ih (bruhatLE_of_step P b ⟨(a⁻¹).1.indexEquiv k, ?_, ?_⟩)
    · change (sRefl P k * a)⁻¹ = sRefl P ((a⁻¹).1.indexEquiv k) * a⁻¹
      rw [← sRefl_conj P a⁻¹ k, inv_inv, mul_inv_rev, sRefl_inv, mul_assoc,
        mul_inv_cancel, mul_one]
    · rwa [coxeterLength_inv, coxeterLength_inv]

omit [Module.Finite ℂ M] in
lemma bruhatLT_mul_sRefl_of_descent {w : P.weylGroup} {i : ι} (hd : IsRightDescent P b w i) :
    BruhatLT P b (w * sRefl P i) w := by
  have h1 := bruhatLT_sRefl_mul_of_descent P b ((isRightDescent_iff_left_inv P b w i).mp hd)
  refine bruhatLT_of_le_of_length_lt P b ?_ hd
  simpa [mul_inv_rev, sRefl_inv] using bruhatLE_inv P b h1.1

lemma bruhatLT_mul_sRefl_of_not_descent {w : P.weylGroup} {i : ι} (hi : i ∈ b.support)
    (hnd : ¬ IsRightDescent P b w i) :
    BruhatLT P b w (w * sRefl P i) := by
  have h1 := bruhatLT_sRefl_mul_of_not_descent P b hi
    (fun h => hnd ((isRightDescent_iff_left_inv P b w i).mpr h))
  have hlt : coxeterLength P b w < coxeterLength P b (w * sRefl P i) := by
    rw [coxeterLength_mul_sRefl_of_not_descent P b hi hnd]; exact Nat.lt_succ_self _
  refine bruhatLT_of_le_of_length_lt P b ?_ hlt
  simpa [mul_inv_rev, sRefl_inv] using bruhatLE_inv P b h1.1

lemma bruhatStep_lift_left {a a' : P.weylGroup} (hstep : BruhatStep P b a a')
    {i : ι} (hi : i ∈ b.support) (ha : ¬ IsLeftDescent P b a i) :
    (¬ IsLeftDescent P b a' i → BruhatLE P b (sRefl P i * a) (sRefl P i * a')) ∧
    (IsLeftDescent P b a' i → BruhatLE P b (sRefl P i * a) a') := by
  obtain ⟨k, hk, heq, hlt⟩ := bruhatStep_pos P b hstep
  have hsi_a : coxeterLength P b (sRefl P i * a) = coxeterLength P b a + 1 :=
    coxeterLength_sRefl_mul_of_not_descent P b hi ha
  have hconj : sRefl P i * a' = sRefl P (P.reflectionPerm i k) * (sRefl P i * a) := by
    rw [heq, sRefl_reflectionPerm]
    simp only [mul_assoc]
    rw [← mul_assoc (sRefl P i) (sRefl P i), sRefl_mul_self, one_mul]
  refine ⟨fun ha' => ?_, fun ha' => ?_⟩
  · refine bruhatLE_of_step P b ⟨P.reflectionPerm i k, hconj, ?_⟩
    rw [hsi_a, coxeterLength_sRefl_mul_of_not_descent P b hi ha']
    exact Nat.add_lt_add_right hlt 1
  · have hsi_a' : coxeterLength P b a' = coxeterLength P b (sRefl P i * a') + 1 :=
      coxeterLength_sRefl_mul_of_descent P b hi ha'
    by_cases h1 : coxeterLength P b a' = coxeterLength P b a + 1
    · obtain ⟨lw, hlw, hpw, hlenw⟩ := exists_reducedWord P b (sRefl P i * a')
      have hfull : IsSimpleWord P b (i :: lw) := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | h
        · exact hi
        · exact hlw r h
      have hprod_full : simpleWordProd P (i :: lw) = a' := by
        rw [simpleWordProd_cons, hpw, ← mul_assoc, sRefl_mul_self, one_mul]
      have hpos_ak : b.IsPos ((a⁻¹).1.indexEquiv k) :=
        isPos_inv_of_coxeterLength_lt P b hk (heq ▸ hlt)
      have hneg_a'k : ¬ b.IsPos ((a'⁻¹).1.indexEquiv k) := by
        rw [heq, mul_inv_rev, sRefl_inv]
        change ¬ b.IsPos ((a⁻¹).1.indexEquiv (P.reflectionPerm k k))
        rwa [isPos_reflectionPerm_neg, isPos_neg_iff, not_not]
      rw [← hprod_full] at hneg_a'k
      obtain ⟨l₁, l₂, j, hsplit, hkj, hdel⟩ := strong_exchange P b hfull hk hneg_a'k
      rw [hprod_full, heq, ← mul_assoc, sRefl_mul_self, one_mul] at hdel
      cases l₁ with
      | nil =>
        have hki : k = i := by
          have hij : i = j := (List.cons.inj hsplit).1
          rw [hkj, ← hij]; rfl
        rw [heq, hki]; exact bruhatLE_refl P b _
      | cons r l₁' =>
        have hri : i = r := (List.cons.inj hsplit).1
        have htail : lw = l₁' ++ j :: l₂ := (List.cons.inj hsplit).2
        rw [List.cons_append, simpleWordProd_cons, ← hri] at hdel
        have hsi_eq : sRefl P i * a = simpleWordProd P (l₁' ++ l₂) := by
          rw [hdel, ← mul_assoc, sRefl_mul_self, one_mul]
        have hsub : IsSimpleWord P b (l₁' ++ l₂) := fun q hq => by
          apply hlw q; rw [htail]
          simp only [List.mem_append, List.mem_cons] at hq ⊢
          rcases hq with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hle' := coxeterLength_le_of_word P b hsub hsi_eq.symm
        have hlen' : (l₁' ++ l₂).length + 1 = lw.length := by rw [htail]; simp; omega
        omega
    · have hle' : coxeterLength P b (sRefl P i * a) ≤ coxeterLength P b (sRefl P i * a') := by
        omega
      have hne' : coxeterLength P b (sRefl P i * a) ≠ coxeterLength P b (sRefl P i * a') := by
        rw [hconj]; exact (coxeterLength_sRefl_mul_ne P b _ _).symm
      exact bruhatLE_trans P b
        (bruhatLE_of_step P b ⟨P.reflectionPerm i k, hconj, lt_of_le_of_ne hle' hne'⟩)
        (bruhatLT_sRefl_mul_of_descent P b ha').1

lemma bruhat_mul_left_le {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hw : IsLeftDescent P b w i) :
    BruhatLE P b (sRefl P i * v) w := by
  induction hvw using Relation.ReflTransGen.head_induction_on with
  | refl => exact (bruhatLT_sRefl_mul_of_descent P b hw).1
  | @head a c hstep hcw ih =>
    by_cases ha : IsLeftDescent P b a i
    · exact bruhatLE_trans P b (bruhatLT_sRefl_mul_of_descent P b ha).1
        (bruhatLE_trans P b (bruhatLE_of_step P b hstep) hcw)
    · have hlift := bruhatStep_lift_left P b hstep hi ha
      by_cases hc : IsLeftDescent P b c i
      · exact bruhatLE_trans P b (hlift.2 hc) hcw
      · exact bruhatLE_trans P b (hlift.1 hc) ih

omit [Module.Finite ℂ M] in
lemma subword_of_bruhatLE {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {lw : List ι} (hlw : IsSimpleWord P b lw) (hpw : simpleWordProd P lw = w) :
    ∃ lv : List ι, lv.Sublist lw ∧ simpleWordProd P lv = v := by
  induction hvw generalizing lw with
  | refl => exact ⟨lw, List.Sublist.refl lw, hpw⟩
  | @tail a c _ hstep ih =>
    obtain ⟨k, hk, heq, hlt⟩ := bruhatStep_pos P b hstep
    have hneg : ¬ b.IsPos ((c⁻¹).1.indexEquiv k) := by
      have hpos := isPos_inv_of_coxeterLength_lt P b hk (heq ▸ hlt)
      rw [heq, mul_inv_rev, sRefl_inv]
      change ¬ b.IsPos ((a⁻¹).1.indexEquiv (P.reflectionPerm k k))
      rwa [isPos_reflectionPerm_neg, isPos_neg_iff, not_not]
    rw [← hpw] at hneg
    obtain ⟨l₁, l₂, j, rfl, _, hdel⟩ := strong_exchange P b hlw hk hneg
    have hpa : simpleWordProd P (l₁ ++ l₂) = a := by
      rw [← hdel, hpw, heq, ← mul_assoc, sRefl_mul_self, one_mul]
    have hsub1 : (l₁ ++ l₂).Sublist (l₁ ++ j :: l₂) :=
      (List.Sublist.refl l₁).append (List.sublist_cons_self j l₂)
    have hlw' : IsSimpleWord P b (l₁ ++ l₂) := fun r hr => hlw r (hsub1.subset hr)
    obtain ⟨lv, hsub2, hpv⟩ := ih hlw' hpa
    exact ⟨lv, hsub2.trans hsub1, hpv⟩

lemma bruhatLE_of_reduced_subword {lv lw : List ι} (hsub : lv.Sublist lw)
    (hlw : IsSimpleWord P b lw)
    (hred : lw.length = coxeterLength P b (simpleWordProd P lw)) :
    BruhatLE P b (simpleWordProd P lv) (simpleWordProd P lw) := by
  induction hsub with
  | slnil => exact bruhatLE_refl P b _
  | @cons l₁ l₂ i _ ih =>
    have hi : i ∈ b.support := hlw i List.mem_cons_self
    have hlw' : IsSimpleWord P b l₂ := fun r hr => hlw r (List.mem_cons_of_mem _ hr)
    have hred' : l₂.length = coxeterLength P b (simpleWordProd P l₂) := by
      have h1 := coxeterLength_le_of_word P b hlw' rfl
      have h2 : coxeterLength P b (simpleWordProd P (i :: l₂)) ≤
          coxeterLength P b (simpleWordProd P l₂) + 1 := by
        rw [simpleWordProd_cons]
        have := coxeterLength_sRefl_le_one P b hi
        have := coxeterLength_mul_le P b (sRefl P i) (simpleWordProd P l₂)
        omega
      rw [List.length_cons] at hred; omega
    have hnd : ¬ IsLeftDescent P b (simpleWordProd P l₂) i := by
      intro hd
      have := coxeterLength_sRefl_mul_of_descent P b hi hd
      rw [← simpleWordProd_cons, ← hred, List.length_cons, ← hred'] at this
      omega
    exact bruhatLE_trans P b (ih hlw' hred')
      (by rw [simpleWordProd_cons]; exact (bruhatLT_sRefl_mul_of_not_descent P b hi hnd).1)
  | @cons_cons l₁ l₂ i _ ih =>
    have hi : i ∈ b.support := hlw i List.mem_cons_self
    have hlw' : IsSimpleWord P b l₂ := fun r hr => hlw r (List.mem_cons_of_mem _ hr)
    have hred' : l₂.length = coxeterLength P b (simpleWordProd P l₂) := by
      have h1 := coxeterLength_le_of_word P b hlw' rfl
      have h2 : coxeterLength P b (simpleWordProd P (i :: l₂)) ≤
          coxeterLength P b (simpleWordProd P l₂) + 1 := by
        rw [simpleWordProd_cons]
        have := coxeterLength_sRefl_le_one P b hi
        have := coxeterLength_mul_le P b (sRefl P i) (simpleWordProd P l₂)
        omega
      rw [List.length_cons] at hred; omega
    have hnd : ¬ IsLeftDescent P b (simpleWordProd P l₂) i := by
      intro hd
      have := coxeterLength_sRefl_mul_of_descent P b hi hd
      rw [← simpleWordProd_cons, ← hred, List.length_cons, ← hred'] at this
      omega
    have hw_desc : IsLeftDescent P b (simpleWordProd P (i :: l₂)) i := by
      rw [simpleWordProd_cons]; exact isLeftDescent_sRefl_mul P b hi hnd
    have hv'w : BruhatLE P b (simpleWordProd P l₁) (simpleWordProd P (i :: l₂)) :=
      bruhatLE_trans P b (ih hlw' hred')
        (by rw [simpleWordProd_cons]; exact (bruhatLT_sRefl_mul_of_not_descent P b hi hnd).1)
    simpa [simpleWordProd_cons] using bruhat_mul_left_le P b hv'w hi hw_desc

lemma deletion_of_not_reduced {l : List ι} (hl : IsSimpleWord P b l)
    (hlt : coxeterLength P b (simpleWordProd P l) < l.length) :
    ∃ l' : List ι, l'.Sublist l ∧ l'.length + 2 = l.length ∧
      simpleWordProd P l' = simpleWordProd P l := by
  induction l with
  | nil => simp at hlt
  | cons i l ih =>
    have hi : i ∈ b.support := hl i List.mem_cons_self
    have hl' : IsSimpleWord P b l := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    by_cases hred' : coxeterLength P b (simpleWordProd P l) < l.length
    · obtain ⟨l', hsub, hlen, hp⟩ := ih hl' hred'
      exact ⟨i :: l', hsub.cons_cons i, by simp [hlen], by simp [simpleWordProd_cons, hp]⟩
    · have heq' : coxeterLength P b (simpleWordProd P l) = l.length :=
        le_antisymm (coxeterLength_le_of_word P b hl' rfl) (not_lt.mp hred')
      have hd : IsLeftDescent P b (simpleWordProd P l) i := by
        rw [simpleWordProd_cons, List.length_cons] at hlt
        by_contra hnd
        rw [coxeterLength_sRefl_mul_of_not_descent P b hi hnd, heq'] at hlt
        exact lt_irrefl _ hlt
      have hneg := (isLeftDescent_iff_not_isPos P b hi).mp hd
      obtain ⟨l₁, l₂, j, rfl, _, hdel⟩ :=
        strong_exchange P b hl' (b.isPos_of_mem_support hi) hneg
      refine ⟨l₁ ++ l₂,
        ((List.Sublist.refl l₁).append (List.sublist_cons_self j l₂)).cons i,
        by simp; omega, ?_⟩
      rw [simpleWordProd_cons, hdel]

lemma bruhat_le_mul_left {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hw : IsLeftDescent P b w i) (hv : ¬ IsLeftDescent P b v i) :
    BruhatLE P b v (sRefl P i * w) := by
  obtain ⟨lw', hlw', hpw', hlenw'⟩ := exists_reducedWord P b (sRefl P i * w)
  have hlw : IsSimpleWord P b (i :: lw') := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | h
    · exact hi
    · exact hlw' r h
  have hpw : simpleWordProd P (i :: lw') = w := by
    rw [simpleWordProd_cons, hpw', ← mul_assoc, sRefl_mul_self, one_mul]
  let S : Set ℕ := {n | ∃ lv : List ι, lv.Sublist (i :: lw') ∧
    simpleWordProd P lv = v ∧ lv.length = n}
  have hS : S.Nonempty := by
    obtain ⟨lv, hsub, hpv⟩ := subword_of_bruhatLE P b hvw hlw hpw
    exact ⟨lv.length, lv, hsub, hpv, rfl⟩
  obtain ⟨lv, hsub, hpv, hlenv⟩ := Nat.sInf_mem hS
  have hlv_sw : IsSimpleWord P b lv := fun r hr => hlw r (hsub.subset hr)
  have hlv_red : coxeterLength P b v = lv.length := by
    refine le_antisymm (coxeterLength_le_of_word P b hlv_sw hpv) ?_
    by_contra hlt
    rw [not_le, ← hpv] at hlt
    obtain ⟨lv', hsub', hlen', hp'⟩ := deletion_of_not_reduced P b hlv_sw hlt
    have hle : sInf S ≤ lv'.length := ⟨lv', hsub'.trans hsub, hp'.trans hpv, rfl⟩
      |> Nat.sInf_le
    omega
  have hsub' : lv.Sublist lw' := by
    cases hsub with
    | cons _ h => exact h
    | @cons_cons l₁ _ _ h =>
      exfalso; apply hv
      have hl₁_sw : IsSimpleWord P b l₁ := fun r hr => hlw' r (h.subset hr)
      have hprod : sRefl P i * v = simpleWordProd P l₁ := by
        rw [← hpv, simpleWordProd_cons, ← mul_assoc, sRefl_mul_self, one_mul]
      rw [IsLeftDescent, hprod, hlv_red, List.length_cons]
      exact (coxeterLength_le_of_word P b hl₁_sw rfl).trans_lt (Nat.lt_succ_self _)
  rw [← hpv, ← hpw']
  exact bruhatLE_of_reduced_subword P b hsub' hlw' (by rwa [hpw'])

lemma bruhat_mul_left_mono {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hv : IsLeftDescent P b v i) (hw : IsLeftDescent P b w i) :
    BruhatLE P b (sRefl P i * v) (sRefl P i * w) :=
  bruhat_le_mul_left P b (bruhatLE_trans P b (bruhatLT_sRefl_mul_of_descent P b hv).1 hvw)
    hi hw (not_isLeftDescent_sRefl_mul P b hv)

lemma bruhat_mul_right_le {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hw : IsRightDescent P b w i) :
    BruhatLE P b (v * sRefl P i) w := by
  have h := bruhat_mul_left_le P b (bruhatLE_inv P b hvw) hi
    ((isRightDescent_iff_left_inv P b w i).mp hw)
  simpa [mul_inv_rev, sRefl_inv] using bruhatLE_inv P b h

lemma bruhat_le_mul_right {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hw : IsRightDescent P b w i) (hv : ¬ IsRightDescent P b v i) :
    BruhatLE P b v (w * sRefl P i) := by
  have h := bruhat_le_mul_left P b (bruhatLE_inv P b hvw) hi
    ((isRightDescent_iff_left_inv P b w i).mp hw)
    (fun h' => hv ((isRightDescent_iff_left_inv P b v i).mpr h'))
  simpa [mul_inv_rev, sRefl_inv] using bruhatLE_inv P b h

lemma bruhat_mul_right_mono {v w : P.weylGroup} (hvw : BruhatLE P b v w)
    {i : ι} (hi : i ∈ b.support) (hv : IsRightDescent P b v i) (hw : IsRightDescent P b w i) :
    BruhatLE P b (v * sRefl P i) (w * sRefl P i) := by
  have h := bruhat_mul_left_mono P b (bruhatLE_inv P b hvw) hi
    ((isRightDescent_iff_left_inv P b v i).mp hv)
    ((isRightDescent_iff_left_inv P b w i).mp hw)
  simpa [mul_inv_rev, sRefl_inv] using bruhatLE_inv P b h

/-! ### Section 3: Twisted involutions and twisted Bruhat cover descent -/

section Twisted

variable (θ : P.Aut)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma theta_inv_eq (hθ : θ * θ = 1) : θ⁻¹ = θ :=
  inv_eq_of_mul_eq_one_right hθ

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma theta_indexEquiv_invol (hθ : θ * θ = 1) (k : ι) :
    θ.indexEquiv (θ.indexEquiv k) = k := by
  have : (θ * θ).indexEquiv k = (1 : P.Aut).indexEquiv k := by rw [hθ]
  exact this

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma conjAut_sRefl (k : ι) :
    conjAut P θ (sRefl P k) = sRefl P (θ.indexEquiv k) :=
  Subtype.ext (aut_conj_reflection P θ k)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma conjAut_mul (u v : P.weylGroup) :
    conjAut P θ (u * v) = conjAut P θ u * conjAut P θ v := by
  apply Subtype.ext; change θ * (u.1 * v.1) * θ⁻¹ = (θ * u.1 * θ⁻¹) * (θ * v.1 * θ⁻¹); group

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma conjAut_invol (hθ : θ * θ = 1) (w : P.weylGroup) :
    conjAut P θ (conjAut P θ w) = w := by
  apply Subtype.ext
  change θ * (θ * w.1 * θ⁻¹) * θ⁻¹ = w.1
  rw [theta_inv_eq P θ hθ]
  calc θ * (θ * w.1 * θ) * θ = (θ * θ) * w.1 * (θ * θ) := by group
    _ = w.1 := by rw [hθ, one_mul, mul_one]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isTwisted_iff (w : P.weylGroup) :
    IsTwistedInvolution P θ w ↔ conjAut P θ w = w⁻¹ :=
  ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isTwisted_mul_theta_sq (hθ : θ * θ = 1) {w : P.weylGroup}
    (hw : IsTwistedInvolution P θ w) :
    (w.1 * θ) * (w.1 * θ) = 1 := by
  have h1 : θ * w.1 * θ = w.1⁻¹ := by
    have h2 : θ * w.1 * θ⁻¹ = w.1⁻¹ := hw
    rwa [theta_inv_eq P θ hθ] at h2
  calc (w.1 * θ) * (w.1 * θ) = w.1 * (θ * w.1 * θ) := by group
    _ = w.1 * w.1⁻¹ := by rw [h1]
    _ = 1 := mul_inv_cancel w.1

omit [Module.Finite ℂ M] in
lemma twisted_rightDescent_iff (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w) {i : ι} (hi : i ∈ b.support) :
    IsRightDescent P b w (θ.indexEquiv i) ↔ IsLeftDescent P b w i := by
  have _ := hi
  have hlen : ∀ u : P.weylGroup, coxeterLength P b (conjAut P θ u) = coxeterLength P b u := by
    have hle : ∀ u : P.weylGroup, coxeterLength P b (conjAut P θ u) ≤ coxeterLength P b u := by
      intro u
      obtain ⟨l, hl, hp, hlen⟩ := exists_reducedWord P b u
      rw [← hlen, ← List.length_map θ.indexEquiv]
      refine coxeterLength_le_of_word P b ?_ ?_
      · intro r hr
        rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
        exact hθb j (hl j hj)
      · rw [← hp]; clear hp hlen u
        induction l with
        | nil => apply Subtype.ext; change 1 = θ * 1 * θ⁻¹; group
        | cons j l ih =>
          have hlj : IsSimpleWord P b l := fun r hr => hl r (List.mem_cons_of_mem _ hr)
          rw [List.map_cons, simpleWordProd_cons, simpleWordProd_cons, conjAut_mul,
            conjAut_sRefl, ih hlj]
    intro u
    exact le_antisymm (hle u) (by simpa [conjAut_invol P θ hθ] using hle (conjAut P θ u))
  unfold IsRightDescent IsLeftDescent
  have h1 : conjAut P θ (sRefl P i * w) = (w * sRefl P (θ.indexEquiv i))⁻¹ := by
    rw [conjAut_mul, conjAut_sRefl, (isTwisted_iff P θ w).mp hw, mul_inv_rev, sRefl_inv]
  rw [← hlen (sRefl P i * w), h1, coxeterLength_inv]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isTwisted_sRefl_conj (hθ : θ * θ = 1) {w : P.weylGroup}
    (hw : IsTwistedInvolution P θ w) (i : ι) :
    IsTwistedInvolution P θ (sRefl P i * w * sRefl P (θ.indexEquiv i)) := by
  rw [isTwisted_iff, conjAut_mul, conjAut_mul, conjAut_sRefl, conjAut_sRefl,
    theta_indexEquiv_invol P θ hθ, (isTwisted_iff P θ w).mp hw]
  simp [mul_inv_rev, sRefl_inv, mul_assoc]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma isTwisted_sRefl_mul_iff {w : P.weylGroup}
    (hw : IsTwistedInvolution P θ w) (i : ι) :
    IsTwistedInvolution P θ (sRefl P i * w) ↔
      sRefl P i * w = w * sRefl P (θ.indexEquiv i) := by
  rw [isTwisted_iff, conjAut_mul, conjAut_sRefl, (isTwisted_iff P θ w).mp hw]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_inv_rev, sRefl_inv]⟩
  have h' := congr_arg Inv.inv h
  simpa [mul_inv_rev, sRefl_inv] using h'.symm

lemma sRefl_conj_descent_props (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w)
    {i : ι} (hi : i ∈ b.support) (hd : IsLeftDescent P b w i)
    (hne : sRefl P i * w ≠ w * sRefl P (θ.indexEquiv i)) :
    IsRightDescent P b (sRefl P i * w) (θ.indexEquiv i) ∧
    coxeterLength P b w =
      coxeterLength P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) + 2 ∧
    BruhatLT P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) w ∧
    ¬ IsLeftDescent P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) i := by
  have hσi : θ.indexEquiv i ∈ b.support := hθb i hi
  have hrd_w : IsRightDescent P b w (θ.indexEquiv i) :=
    (twisted_rightDescent_iff P b θ hθ hθb hw hi).mpr hd
  have hl1 := coxeterLength_sRefl_mul_of_descent P b hi hd
  have hrd : IsRightDescent P b (sRefl P i * w) (θ.indexEquiv i) := by
    by_contra hnrd
    have hle := bruhat_mul_right_le P b (bruhatLT_sRefl_mul_of_descent P b hd).1 hσi hrd_w
    have hlen_eq : coxeterLength P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) =
        coxeterLength P b w := by
      rw [coxeterLength_mul_sRefl_of_not_descent P b hσi hnrd, hl1]
    have heq : sRefl P i * w * sRefl P (θ.indexEquiv i) = w := by
      by_contra hne'
      have := coxeterLength_lt_of_bruhatLT P b ⟨hle, hne'⟩
      omega
    apply hne
    calc sRefl P i * w
        = (sRefl P i * w * sRefl P (θ.indexEquiv i)) * sRefl P (θ.indexEquiv i) := by
          rw [mul_assoc, sRefl_mul_self, mul_one]
      _ = w * sRefl P (θ.indexEquiv i) := by rw [heq]
  have hl2 := coxeterLength_mul_sRefl_of_descent P b hσi hrd
  have htot : coxeterLength P b w =
      coxeterLength P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) + 2 := by omega
  have hlt : BruhatLT P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) w :=
    bruhatLT_trans P b (bruhatLT_mul_sRefl_of_descent P b hrd)
      (bruhatLT_sRefl_mul_of_descent P b hd)
  have hnd : ¬ IsLeftDescent P b (sRefl P i * w * sRefl P (θ.indexEquiv i)) i := by
    intro hd'
    have hmul : sRefl P i * (sRefl P i * w * sRefl P (θ.indexEquiv i)) =
        w * sRefl P (θ.indexEquiv i) := by
      simp only [← mul_assoc, sRefl_mul_self, one_mul]
    have hl3 := coxeterLength_mul_sRefl_of_descent P b hσi hrd_w
    unfold IsLeftDescent at hd'; rw [hmul] at hd'; omega
  exact ⟨hrd, htot, hlt, hnd⟩

lemma sRefl_conj_ascent_props (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {u : P.weylGroup} (hu : IsTwistedInvolution P θ u)
    {i : ι} (hi : i ∈ b.support) (hnd : ¬ IsLeftDescent P b u i)
    (hne : sRefl P i * u ≠ u * sRefl P (θ.indexEquiv i)) :
    ¬ IsRightDescent P b (sRefl P i * u) (θ.indexEquiv i) ∧
    coxeterLength P b (sRefl P i * u * sRefl P (θ.indexEquiv i)) =
      coxeterLength P b u + 2 ∧
    BruhatLT P b u (sRefl P i * u * sRefl P (θ.indexEquiv i)) ∧
    IsLeftDescent P b (sRefl P i * u * sRefl P (θ.indexEquiv i)) i := by
  have hσi : θ.indexEquiv i ∈ b.support := hθb i hi
  have hnrd_u : ¬ IsRightDescent P b u (θ.indexEquiv i) :=
    fun h => hnd ((twisted_rightDescent_iff P b θ hθ hθb hu hi).mp h)
  have hl1 := coxeterLength_sRefl_mul_of_not_descent P b hi hnd
  have hnrd : ¬ IsRightDescent P b (sRefl P i * u) (θ.indexEquiv i) := by
    intro hrd
    have hle := bruhat_le_mul_right P b (bruhatLT_sRefl_mul_of_not_descent P b hi hnd).1
      hσi hrd hnrd_u
    have hl2 := coxeterLength_mul_sRefl_of_descent P b hσi hrd
    have heq : u = sRefl P i * u * sRefl P (θ.indexEquiv i) := by
      by_contra hne'
      have := coxeterLength_lt_of_bruhatLT P b ⟨hle, hne'⟩
      omega
    apply hne
    calc sRefl P i * u
        = (sRefl P i * u * sRefl P (θ.indexEquiv i)) * sRefl P (θ.indexEquiv i) := by
          rw [mul_assoc, sRefl_mul_self, mul_one]
      _ = u * sRefl P (θ.indexEquiv i) := by rw [← heq]
  have hl2 := coxeterLength_mul_sRefl_of_not_descent P b hσi hnrd
  have htot : coxeterLength P b (sRefl P i * u * sRefl P (θ.indexEquiv i)) =
      coxeterLength P b u + 2 := by omega
  have hlt : BruhatLT P b u (sRefl P i * u * sRefl P (θ.indexEquiv i)) :=
    bruhatLT_trans P b (bruhatLT_sRefl_mul_of_not_descent P b hi hnd)
      (bruhatLT_mul_sRefl_of_not_descent P b hσi hnrd)
  have hd' : IsLeftDescent P b (sRefl P i * u * sRefl P (θ.indexEquiv i)) i := by
    unfold IsLeftDescent
    have hmul : sRefl P i * (sRefl P i * u * sRefl P (θ.indexEquiv i)) =
        u * sRefl P (θ.indexEquiv i) := by
      simp only [← mul_assoc, sRefl_mul_self, one_mul]
    have hl3 := coxeterLength_mul_sRefl_of_not_descent P b hσi hnrd_u
    rw [hmul]; omega
  exact ⟨hnrd, htot, hlt, hd'⟩

def twistedStep (w : P.weylGroup) (i : ι) : P.weylGroup :=
  open Classical in
  if sRefl P i * w = w * sRefl P (θ.indexEquiv i) then sRefl P i * w
  else sRefl P i * w * sRefl P (θ.indexEquiv i)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma twistedStep_isTwisted (hθ : θ * θ = 1) {w : P.weylGroup}
    (hw : IsTwistedInvolution P θ w) (i : ι) :
    IsTwistedInvolution P θ (twistedStep P θ w i) := by
  classical
  unfold twistedStep
  split_ifs with h
  · exact (isTwisted_sRefl_mul_iff P θ hw i).mpr h
  · exact isTwisted_sRefl_conj P θ hθ hw i

lemma twistedStep_down_props (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w)
    {i : ι} (hi : i ∈ b.support) (hd : IsLeftDescent P b w i) :
    BruhatLT P b (twistedStep P θ w i) w ∧
    ¬ IsLeftDescent P b (twistedStep P θ w i) i := by
  classical
  unfold twistedStep
  split_ifs with h
  · exact ⟨bruhatLT_sRefl_mul_of_descent P b hd, not_isLeftDescent_sRefl_mul P b hd⟩
  · have hp := sRefl_conj_descent_props P b θ hθ hθb hw hi hd h
    exact ⟨hp.2.2.1, hp.2.2.2⟩

lemma twisted_lift_down (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {v w : P.weylGroup} (hv : IsTwistedInvolution P θ v) (hw : IsTwistedInvolution P θ w)
    (hvw : BruhatLE P b v w) {i : ι} (hi : i ∈ b.support)
    (hdw : IsLeftDescent P b w i) (hndv : ¬ IsLeftDescent P b v i) :
    BruhatLE P b v (twistedStep P θ w i) := by
  classical
  have hle1 : BruhatLE P b v (sRefl P i * w) := bruhat_le_mul_left P b hvw hi hdw hndv
  unfold twistedStep
  split_ifs with h
  · exact hle1
  · have hp := sRefl_conj_descent_props P b θ hθ hθb hw hi hdw h
    have hnrd_v : ¬ IsRightDescent P b v (θ.indexEquiv i) :=
      fun hr => hndv ((twisted_rightDescent_iff P b θ hθ hθb hv hi).mp hr)
    exact bruhat_le_mul_right P b hle1 (hθb i hi) hp.1 hnrd_v

lemma twisted_cover_descent (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {v w : P.weylGroup} (hcov : IsTwistedInvolutionCover P b θ v w)
    {i : ι} (hi : i ∈ b.support) (hdv : IsLeftDescent P b v i) (hdw : IsLeftDescent P b w i)
    (hnew : sRefl P i * w ≠ w * sRefl P (θ.indexEquiv i)) :
    IsTwistedInvolutionCover P b θ (twistedStep P θ v i)
      (sRefl P i * w * sRefl P (θ.indexEquiv i)) := by
  classical
  rcases hcov with ⟨hv, hw, hvw, hno⟩
  have hσi : θ.indexEquiv i ∈ b.support := hθb i hi
  set v' := twistedStep P θ v i
  set w' := sRefl P i * w * sRefl P (θ.indexEquiv i)
  have hpw := sRefl_conj_descent_props P b θ hθ hθb hw hi hdw hnew
  have hv'_tw : IsTwistedInvolution P θ v' := twistedStep_isTwisted P θ hθ hv i
  have hw'_tw : IsTwistedInvolution P θ w' := isTwisted_sRefl_conj P θ hθ hw i
  have hv'_props := twistedStep_down_props P b θ hθ hθb hv hi hdv
  have hv'_def : v' = if sRefl P i * v = v * sRefl P (θ.indexEquiv i)
      then sRefl P i * v else sRefl P i * v * sRefl P (θ.indexEquiv i) := by
    simp [v', twistedStep]
  have hv'w'_le : BruhatLE P b v' w' := by
    have hle1 : BruhatLE P b (sRefl P i * v) (sRefl P i * w) :=
      bruhat_mul_left_mono P b hvw.1 hi hdv hdw
    rw [hv'_def]
    split_ifs with heqv
    · have hnrd : ¬ IsRightDescent P b (sRefl P i * v) (θ.indexEquiv i) := by
        intro hrd
        have hmul : sRefl P i * v * sRefl P (θ.indexEquiv i) = v := by
          rw [heqv, mul_assoc, sRefl_mul_self, mul_one]
        unfold IsRightDescent at hrd; rw [hmul] at hrd
        exact lt_asymm hdv hrd
      exact bruhat_le_mul_right P b hle1 hσi hpw.1 hnrd
    · have hpv := sRefl_conj_descent_props P b θ hθ hθb hv hi hdv heqv
      exact bruhat_mul_right_mono P b hle1 hσi hpv.1 hpw.1
  have hv'w'_ne : v' ≠ w' := by
    intro heq
    rw [hv'_def] at heq
    split_ifs at heq with heqv
    · have hweq : w = sRefl P i * v := by
        calc w = sRefl P i * w' * sRefl P (θ.indexEquiv i) := by
              dsimp only [w']
              simp only [← mul_assoc, sRefl_mul_self, one_mul]
              rw [mul_assoc, sRefl_mul_self, mul_one]
          _ = sRefl P i * (sRefl P i * v) * sRefl P (θ.indexEquiv i) := by rw [heq]
          _ = v * sRefl P (θ.indexEquiv i) := by rw [← mul_assoc, sRefl_mul_self, one_mul]
          _ = sRefl P i * v := heqv.symm
      rw [hweq] at hvw
      exact lt_asymm (coxeterLength_lt_of_bruhatLT P b hvw) hdv
    · apply hvw.2
      have h1 := congr_arg (fun z => sRefl P i * z * sRefl P (θ.indexEquiv i)) heq
      simpa [w', ← mul_assoc, mul_assoc, sRefl_mul_self] using h1
  refine ⟨hv'_tw, hw'_tw, ⟨hv'w'_le, hv'w'_ne⟩, ?_⟩
  rintro ⟨u0, hu0_tw, hvu0, hu0w⟩
  let S : Set ℕ := {n | ∃ u : P.weylGroup, IsTwistedInvolution P θ u ∧
    BruhatLT P b v' u ∧ BruhatLT P b u w' ∧ coxeterLength P b u = n}
  obtain ⟨u, hu_tw, hv'u, huw', hulen⟩ := Nat.sInf_mem (show S.Nonempty from
    ⟨coxeterLength P b u0, u0, hu0_tw, hvu0, hu0w, rfl⟩)
  by_cases hdu : IsLeftDescent P b u i
  · set u_dn := twistedStep P θ u i
    have hudn_tw := twistedStep_isTwisted P θ hθ hu_tw i
    have hudn_lt := (twistedStep_down_props P b θ hθ hθb hu_tw hi hdu).1
    have hv'udn := twisted_lift_down P b θ hθ hθb hv'_tw hu_tw hv'u.1 hi hdu hv'_props.2
    have hudn_eq : u_dn = v' := by
      by_contra hne'
      have hlt_len := coxeterLength_lt_of_bruhatLT P b hudn_lt
      have hmem : coxeterLength P b u_dn ∈ S :=
        ⟨u_dn, hudn_tw, ⟨hv'udn, Ne.symm hne'⟩, bruhatLT_trans P b hudn_lt huw', rfl⟩
      have hleS : sInf S ≤ coxeterLength P b u_dn := Nat.sInf_le hmem
      exact not_lt_of_ge (hulen ▸ hleS) hlt_len
    have hudn_def : u_dn = if sRefl P i * u = u * sRefl P (θ.indexEquiv i)
        then sRefl P i * u else sRefl P i * u * sRefl P (θ.indexEquiv i) := by
      simp [u_dn, twistedStep]
    have hu_eq_v : u = v := by
      rw [hudn_def, hv'_def] at hudn_eq
      split_ifs at hudn_eq with hequ heqv heqv
      · have := congr_arg (sRefl P i * ·) hudn_eq
        simpa [← mul_assoc, sRefl_mul_self] using this
      · exfalso; apply heqv
        have hu_val : u = v * sRefl P (θ.indexEquiv i) := by
          have := congr_arg (sRefl P i * ·) hudn_eq
          simpa [← mul_assoc, sRefl_mul_self] using this
        have h1 : sRefl P i * (v * sRefl P (θ.indexEquiv i)) =
            v * sRefl P (θ.indexEquiv i) * sRefl P (θ.indexEquiv i) := by
          rw [← hu_val]; exact hequ
        rw [mul_assoc v, sRefl_mul_self, mul_one] at h1
        have h2 := congr_arg (· * sRefl P (θ.indexEquiv i)) h1
        simpa [mul_assoc, sRefl_mul_self] using h2
      · exfalso
        have hu_val : u = sRefl P i * v := by
          calc u = sRefl P i * (sRefl P i * u * sRefl P (θ.indexEquiv i)) *
                sRefl P (θ.indexEquiv i) := by
                simp only [← mul_assoc, sRefl_mul_self, one_mul]
                rw [mul_assoc, sRefl_mul_self, mul_one]
            _ = sRefl P i * (sRefl P i * v) * sRefl P (θ.indexEquiv i) := by rw [hudn_eq]
            _ = v * sRefl P (θ.indexEquiv i) := by rw [← mul_assoc, sRefl_mul_self, one_mul]
            _ = sRefl P i * v := heqv.symm
        have hv'_val : v' = sRefl P i * v := hv'_def.trans (if_pos heqv)
        exact hv'u.2 (hv'_val.trans hu_val.symm)
      · have h1 := congr_arg (fun z => sRefl P i * z * sRefl P (θ.indexEquiv i)) hudn_eq
        simpa [← mul_assoc, mul_assoc, sRefl_mul_self] using h1
    rw [hu_eq_v] at huw'
    exact hno ⟨w', hw'_tw, huw', hpw.2.2.1⟩
  · set u' := twistedStep P θ u i
    have hu'_def : u' = if sRefl P i * u = u * sRefl P (θ.indexEquiv i)
        then sRefl P i * u else sRefl P i * u * sRefl P (θ.indexEquiv i) := by
      simp [u', twistedStep]
    have hu'_tw : IsTwistedInvolution P θ u' := twistedStep_isTwisted P θ hθ hu_tw i
    have hu'_uw : BruhatLT P b u' w := by
      have hrd_w : IsRightDescent P b w (θ.indexEquiv i) :=
        (twisted_rightDescent_iff P b θ hθ hθb hw hi).mpr hdw
      have hsi_u_w : BruhatLE P b (sRefl P i * u) w :=
        bruhat_mul_left_le P b (bruhatLT_trans P b huw' hpw.2.2.1).1 hi hdw
      rw [hu'_def]
      split_ifs with hequ
      · refine ⟨hsi_u_w, fun heq => hnew ?_⟩
        rw [← heq, ← mul_assoc, sRefl_mul_self, one_mul, hequ, mul_assoc, sRefl_mul_self, mul_one]
      · have hdw_r : IsLeftDescent P b (w * sRefl P (θ.indexEquiv i)) i := by
          unfold IsLeftDescent
          have hmul : sRefl P i * (w * sRefl P (θ.indexEquiv i)) = w' := by
            dsimp only [w']; rw [mul_assoc]
          have hlr := coxeterLength_mul_sRefl_of_descent P b hσi hrd_w
          have hlw' : coxeterLength P b w = coxeterLength P b w' + 2 := hpw.2.1
          rw [hmul]; omega
        have hw'_lt : BruhatLT P b w' (w * sRefl P (θ.indexEquiv i)) := by
          have : w' = sRefl P i * (w * sRefl P (θ.indexEquiv i)) := by
            dsimp only [w']; rw [mul_assoc]
          rw [this]; exact bruhatLT_sRefl_mul_of_descent P b hdw_r
        have h1 : BruhatLE P b (sRefl P i * u) (w * sRefl P (θ.indexEquiv i)) :=
          bruhat_mul_left_le P b (bruhatLT_trans P b huw' hw'_lt).1 hi hdw_r
        have h2 : BruhatLE P b (sRefl P i * u * sRefl P (θ.indexEquiv i)) w :=
          bruhat_mul_right_le P b
            (bruhatLE_trans P b h1 (bruhatLT_mul_sRefl_of_descent P b hrd_w).1) hσi hrd_w
        refine ⟨h2, fun heq => huw'.2 ?_⟩
        dsimp only [w']; rw [← heq]
        simp only [← mul_assoc, sRefl_mul_self, one_mul]
        rw [mul_assoc, sRefl_mul_self, mul_one]
    have hvu' : BruhatLT P b v u' := by
      have hu'_lt_and_d : BruhatLT P b u u' ∧ IsLeftDescent P b u' i := by
        rw [hu'_def]
        split_ifs with hequ
        · exact ⟨bruhatLT_sRefl_mul_of_not_descent P b hi hdu,
            isLeftDescent_sRefl_mul P b hi hdu⟩
        · have hpu := sRefl_conj_ascent_props P b θ hθ hθb hu_tw hi hdu hequ
          exact ⟨hpu.2.2.1, hpu.2.2.2⟩
      by_cases heqv : sRefl P i * v = v * sRefl P (θ.indexEquiv i)
      · have hv'_eq : v' = sRefl P i * v := hv'_def.trans (if_pos heqv)
        have hle : BruhatLE P b v u' := by
          have := bruhat_mul_left_le P b
            (bruhatLT_trans P b (hv'_eq ▸ hv'u) hu'_lt_and_d.1).1 hi hu'_lt_and_d.2
          simpa [← mul_assoc, sRefl_mul_self] using this
        refine ⟨hle, fun heq => ?_⟩
        by_cases hequ : sRefl P i * u = u * sRefl P (θ.indexEquiv i)
        · have hu'_eq : u' = sRefl P i * u := hu'_def.trans (if_pos hequ)
          apply hv'u.2
          rw [hv'_eq, heq, hu'_eq, ← mul_assoc, sRefl_mul_self, one_mul]
        · have hu'_eq : u' = sRefl P i * u * sRefl P (θ.indexEquiv i) :=
            hu'_def.trans (if_neg hequ)
          apply hequ
          have h1 : sRefl P i * u' = u' * sRefl P (θ.indexEquiv i) := by rwa [← heq]
          rw [hu'_eq] at h1
          simp only [← mul_assoc, sRefl_mul_self, one_mul] at h1
          rw [mul_assoc (sRefl P i * u), sRefl_mul_self, mul_one] at h1
          exact h1.symm
      · have hv'_eq : v' = sRefl P i * v * sRefl P (θ.indexEquiv i) :=
          hv'_def.trans (if_neg heqv)
        have hrd_u' : IsRightDescent P b u' (θ.indexEquiv i) :=
          (twisted_rightDescent_iff P b θ hθ hθb hu'_tw hi).mpr hu'_lt_and_d.2
        have hle : BruhatLE P b v u' := by
          by_cases hequ : sRefl P i * u = u * sRefl P (θ.indexEquiv i)
          · have h1 := bruhat_mul_left_le P b
              (bruhatLT_trans P b (hv'_eq ▸ hv'u) hu'_lt_and_d.1).1 hi hu'_lt_and_d.2
            have h1' : BruhatLE P b (v * sRefl P (θ.indexEquiv i)) u' := by
              simpa [← mul_assoc, sRefl_mul_self] using h1
            have h2 := bruhat_mul_right_le P b h1' hσi hrd_u'
            simpa [mul_assoc, sRefl_mul_self] using h2
          · have hu'_eq : u' = sRefl P i * u * sRefl P (θ.indexEquiv i) :=
              hu'_def.trans (if_neg hequ)
            have hpu := sRefl_conj_ascent_props P b θ hθ hθb hu_tw hi hdu hequ
            have h1 := bruhat_mul_left_le P b
              (bruhatLT_trans P b (hv'_eq ▸ hv'u)
                (bruhatLT_sRefl_mul_of_not_descent P b hi hdu)).1
              hi (isLeftDescent_sRefl_mul P b hi hdu)
            have h1' : BruhatLE P b (v * sRefl P (θ.indexEquiv i)) (sRefl P i * u) := by
              simpa [← mul_assoc, sRefl_mul_self] using h1
            have hstep_r : BruhatLE P b (sRefl P i * u) u' := by
              rw [hu'_eq]; exact (bruhatLT_mul_sRefl_of_not_descent P b hσi hpu.1).1
            have h2 := bruhat_mul_right_le P b (bruhatLE_trans P b h1' hstep_r) hσi hrd_u'
            simpa [mul_assoc, sRefl_mul_self] using h2
        refine ⟨hle, fun heq => ?_⟩
        by_cases hequ : sRefl P i * u = u * sRefl P (θ.indexEquiv i)
        · have hu'_eq : u' = sRefl P i * u := hu'_def.trans (if_pos hequ)
          apply heqv
          rw [heq, hu'_eq, ← mul_assoc, sRefl_mul_self, one_mul,
            hequ, mul_assoc, sRefl_mul_self, mul_one]
        · have hu'_eq : u' = sRefl P i * u * sRefl P (θ.indexEquiv i) :=
            hu'_def.trans (if_neg hequ)
          apply hv'u.2
          rw [hv'_eq, heq, hu'_eq]
          simp only [← mul_assoc, sRefl_mul_self, one_mul]
          rw [mul_assoc, sRefl_mul_self, mul_one]
    exact hno ⟨u', hu'_tw, hvu', hu'_uw⟩

/-! ### Section 4: Real root space `V`, `(W, θ)`-invariant form, and Lemmas A & B -/

def realRootSpan : Submodule ℝ M :=
  Submodule.span ℝ (P.root '' (b.support : Set ι))

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma root_mem_addSubmonoid_iff (k : ι) :
    (∃ c : ι → ℕ, P.root k = ∑ j ∈ b.support, (c j : ℂ) • P.root j) ∨
    (∃ c : ι → ℕ, -P.root k = ∑ j ∈ b.support, (c j : ℂ) • P.root j) := by
  have hcl : ∀ x : M, x ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)) →
      ∃ c : ι → ℕ, x = ∑ j ∈ b.support, (c j : ℂ) • P.root j := by
    intro x hx
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      classical
      exact ⟨fun j => if j = i then 1 else 0, by
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq' b.support i, if_pos (show i ∈ b.support from hi)]⟩
    · exact ⟨fun _ => 0, by simp⟩
    · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
      refine ⟨fun j => cy j + cz j, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [add_smul]
  rcases b.root_mem_or_neg_mem k with h | h
  · exact Or.inl (hcl _ h)
  · exact Or.inr (hcl _ h)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma pos_root_nat_sum {k : ι} (hk : b.IsPos k) :
    ∃ c : ι → ℕ, (∃ j ∈ b.support, 0 < c j) ∧
      P.root k = ∑ j ∈ b.support, (c j : ℝ) • P.root j := by
  have hcast : ∀ c : ι → ℕ, (∑ j ∈ b.support, (c j : ℂ) • P.root j) =
      ∑ j ∈ b.support, (c j : ℝ) • P.root j := fun c =>
    Finset.sum_congr rfl fun j _ => by
      change ((c j : ℝ) : ℂ) • P.root j = (c j : ℝ) • P.root j
      exact Complex.coe_smul (c j : ℝ) (P.root j)
  rcases root_mem_addSubmonoid_iff P b k with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨c, ?_, hc.trans (hcast c)⟩
    by_contra hall
    push Not at hall
    have h0 : P.root k = 0 := by
      rw [hc]
      exact Finset.sum_eq_zero fun j hj => by simp [Nat.eq_zero_of_le_zero (hall j hj)]
    exact P.ne_zero k h0
  · exfalso
    have hsum : P.root k = ∑ j ∈ b.support, (-(c j : ℤ)) • P.root j := by
      have : P.root k = -∑ j ∈ b.support, (c j : ℂ) • P.root j := by rw [← hc, neg_neg]
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_smul, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast]
    have hh := b.height_eq_sum hsum
    have hle : b.height k ≤ 0 := by
      rw [hh]; exact Finset.sum_nonpos fun j _ => by omega
    have hpos := b.isPos_iff.mp hk
    omega

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma root_mem_realRootSpan (k : ι) : P.root k ∈ realRootSpan P b := by
  have hpos : ∀ r : ι, b.IsPos r → P.root r ∈ realRootSpan P b := fun r hr => by
    obtain ⟨c, _, hc⟩ := pos_root_nat_sum P b hr
    rw [hc]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  by_cases hk : b.IsPos k
  · exact hpos k hk
  · have hm := hpos _ ((isPos_neg_iff P b k).mpr hk)
    rw [root_reflectionPerm, reflection_apply_self] at hm
    exact neg_mem_iff.mp hm

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma linearIndepOn_real_support : LinearIndepOn ℝ P.root (b.support : Set ι) :=
  b.linearIndepOn_root.restrict_scalars' ℝ

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma weylGroup_maps_realRootSpan (w : P.weylGroup) {x : M} (hx : x ∈ realRootSpan P b) :
    w.1 • x ∈ realRootSpan P b := by
  refine Submodule.span_induction ?_ (by rw [smul_zero]; exact zero_mem _) ?_ ?_ hx
  · rintro _ ⟨i, _, rfl⟩
    rw [← Equiv.root_indexEquiv_eq_smul]
    exact root_mem_realRootSpan P b _
  · intro a c _ _ ha hc; rw [smul_add]; exact add_mem ha hc
  · intro r a _ ha
    change w.1 • ((r : ℂ) • a) ∈ _
    rw [smul_comm]; exact Submodule.smul_mem _ r ha

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma theta_maps_realRootSpan (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {x : M} (hx : x ∈ realRootSpan P b) :
    θ • x ∈ realRootSpan P b := by
  refine Submodule.span_induction ?_ (by rw [smul_zero]; exact zero_mem _) ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    rw [← Equiv.root_indexEquiv_eq_smul]
    exact Submodule.subset_span ⟨θ.indexEquiv i, hθb i hi, rfl⟩
  · intro a c _ _ ha hc; rw [smul_add]; exact add_mem ha hc
  · intro r a _ ha
    change θ • ((r : ℂ) • a) ∈ _
    rw [smul_comm]; exact Submodule.smul_mem _ r ha

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma realRootSpan_disjoint_I {x y : M}
    (hx : x ∈ realRootSpan P b) (hy : y ∈ realRootSpan P b)
    (heq : x + Complex.I • y = 0) : x = 0 ∧ y = 0 := by
  have hrep : ∀ z, z ∈ realRootSpan P b →
      ∃ a : ι → ℝ, z = ∑ i ∈ b.support, a i • P.root i := fun z hz => by
    refine Submodule.span_induction ?_ ⟨fun _ => 0, by simp⟩ ?_ ?_ hz
    · rintro _ ⟨i, hi, rfl⟩
      classical
      exact ⟨fun j => if j = i then (1 : ℝ) else 0, by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq' b.support i, if_pos (show i ∈ b.support from hi)]⟩
    · rintro u v _ _ ⟨au, rfl⟩ ⟨av, rfl⟩
      exact ⟨fun j => au j + av j, by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (add_smul (au j) (av j) (P.root j)).symm⟩
    · rintro r u _ ⟨au, rfl⟩
      exact ⟨fun j => r * au j, by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_smul r (au j) (P.root j)).symm⟩
  obtain ⟨ax, rfl⟩ := hrep x hx
  obtain ⟨ay, rfl⟩ := hrep y hy
  have hcomb : ∑ i ∈ b.support, ((ax i : ℂ) + Complex.I * (ay i : ℂ)) • P.root i = 0 := by
    rw [← heq, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hli := linearIndepOn_iff'.mp b.linearIndepOn_root b.support
    (fun i => (ax i : ℂ) + Complex.I * (ay i : ℂ)) (fun _ h => h) hcomb
  have hax : ∀ i ∈ b.support, ax i = 0 := fun i hi => by
    have := congr_arg Complex.re (hli i hi); simpa using this
  have hay : ∀ i ∈ b.support, ay i = 0 := fun i hi => by
    have := congr_arg Complex.im (hli i hi); simpa using this
  exact ⟨Finset.sum_eq_zero fun i hi => by simp [hax i hi],
         Finset.sum_eq_zero fun i hi => by simp [hay i hi]⟩

def weylActV (w : P.weylGroup) : realRootSpan P b →ₗ[ℝ] realRootSpan P b where
  toFun x := ⟨w.1 • x.1, weylGroup_maps_realRootSpan P b w x.2⟩
  map_add' x y := Subtype.ext (smul_add w.1 x.1 y.1)
  map_smul' r x := Subtype.ext (by
    change w.1 • ((r : ℂ) • x.1) = (r : ℂ) • (w.1 • x.1); exact smul_comm _ _ _)

def sReflEquivV (k : ι) : realRootSpan P b ≃ₗ[ℝ] realRootSpan P b :=
  LinearEquiv.ofInvolutive (weylActV P b (sRefl P k)) fun x => Subtype.ext (by
    change (sRefl P k).1 • ((sRefl P k).1 • x.1) = x.1
    rw [← mul_smul, show (sRefl P k).1 * (sRefl P k).1 = (sRefl P k * sRefl P k).1 from rfl,
      sRefl_mul_self]; exact one_smul _ _)

def thetaActV (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support) :
    realRootSpan P b →ₗ[ℝ] realRootSpan P b where
  toFun x := ⟨θ • x.1, theta_maps_realRootSpan P b θ hθb x.2⟩
  map_add' x y := Subtype.ext (smul_add θ x.1 y.1)
  map_smul' r x := Subtype.ext (by
    change θ • ((r : ℂ) • x.1) = (r : ℂ) • (θ • x.1); exact smul_comm _ _ _)

def twistedOpV (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (w : P.weylGroup) : realRootSpan P b →ₗ[ℝ] realRootSpan P b :=
  (weylActV P b w).comp (thetaActV P b θ hθb)

def realMinusEig (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (w : P.weylGroup) : Submodule ℝ (realRootSpan P b) :=
  LinearMap.ker (twistedOpV P b θ hθb w + LinearMap.id)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma mem_realMinusEig_iff (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (w : P.weylGroup) (x : realRootSpan P b) :
    x ∈ realMinusEig P b θ hθb w ↔ (w.1 * θ) • x.1 = -x.1 := by
  rw [realMinusEig, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Subtype.ext_iff]
  change w.1 • (θ • x.1) + x.1 = 0 ↔ (w.1 * θ) • x.1 = -x.1
  rw [mul_smul, add_eq_zero_iff_eq_neg]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma finiteDimensional_realRootSpan : Module.Finite ℝ (realRootSpan P b) :=
  Module.Finite.span_of_finite ℝ (b.support.finite_toSet.image P.root)

structure InvFormData (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support) where
  B : realRootSpan P b →ₗ[ℝ] realRootSpan P b →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  nonneg : ∀ x, 0 ≤ B x x
  weyl_inv : ∀ (w : P.weylGroup) x y, B (weylActV P b w x) (weylActV P b w y) = B x y
  theta_inv : ∀ x y, B (thetaActV P b θ hθb x) (thetaActV P b θ hθb y) = B x y

omit [Module.Finite ℂ M] [P.IsReduced] in
lemma exists_invFormData (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support) :
    Nonempty (InvFormData P b θ hθb) := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  have : Finite P.weylGroup := finite_weylGroup P
  have : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let bas := Module.finBasis ℝ (realRootSpan P b)
  let B0 : realRootSpan P b →ₗ[ℝ] realRootSpan P b →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        { toFun := fun y => ∑ r, bas.repr x r * bas.repr y r
          map_add' := fun y₁ y₂ => by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c x => LinearMap.ext fun y => by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hB0_symm : ∀ x y, B0 x y = B0 y x := fun x y => by
    change ∑ r, bas.repr x r * bas.repr y r = ∑ r, bas.repr y r * bas.repr x r
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hB0_nn : ∀ x, 0 ≤ B0 x x := fun x => by
    change 0 ≤ ∑ r, bas.repr x r * bas.repr x r
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hB0_pos : ∀ x, x ≠ 0 → 0 < B0 x x := fun x hx => by
    have hne : ∃ r, bas.repr x r ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; apply bas.repr.injective; ext r; simp [hall r]
    obtain ⟨r, hr⟩ := hne
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
  let Θ := thetaActV P b θ hθb
  let B : realRootSpan P b →ₗ[ℝ] realRootSpan P b →ₗ[ℝ] ℝ :=
    ∑ u : P.weylGroup,
      (B0.compl₁₂ (weylActV P b u) (weylActV P b u) +
       B0.compl₁₂ ((weylActV P b u).comp Θ) ((weylActV P b u).comp Θ))
  have hB_apply : ∀ x y, B x y = ∑ u : P.weylGroup,
      (B0 (weylActV P b u x) (weylActV P b u y) +
       B0 (weylActV P b u (Θ x)) (weylActV P b u (Θ y))) := fun x y => by
    simp [B]
  refine ⟨⟨B, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y; simp only [hB_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [hB0_symm, hB0_symm (weylActV P b u (Θ x))]
  · intro x hx; rw [hB_apply]
    refine Finset.sum_pos' (fun _ _ => add_nonneg (hB0_nn _) (hB0_nn _))
      ⟨1, Finset.mem_univ 1, ?_⟩
    have h1 : weylActV P b 1 x = x := Subtype.ext (one_smul _ _)
    rw [h1]; exact add_pos_of_pos_of_nonneg (hB0_pos x hx) (hB0_nn _)
  · intro x; rw [hB_apply]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (hB0_nn _) (hB0_nn _)
  · intro w x y; simp only [hB_apply, Finset.sum_add_distrib]
    have hmul : ∀ (u : P.weylGroup) (z : realRootSpan P b),
        weylActV P b u (weylActV P b w z) = weylActV P b (u * w) z := fun u z =>
      Subtype.ext (mul_smul u.1 w.1 z.1).symm
    have hmulθ : ∀ (u : P.weylGroup) (z : realRootSpan P b),
        weylActV P b u (Θ (weylActV P b w z)) =
          weylActV P b (u * conjAut P θ w) (Θ z) := fun u z => by
      apply Subtype.ext
      change u.1 • (θ • (w.1 • z.1)) = (u.1 * (θ * w.1 * θ⁻¹)) • (θ • z.1)
      simp only [mul_smul, inv_smul_smul]
    congr 1
    · simp only [hmul]
      exact Equiv.sum_comp (Equiv.mulRight w)
        (fun u => B0 (weylActV P b u x) (weylActV P b u y))
    · simp only [hmulθ]
      exact Equiv.sum_comp (Equiv.mulRight (conjAut P θ w))
        (fun u => B0 (weylActV P b u (Θ x)) (weylActV P b u (Θ y)))
  · intro x y; simp only [hB_apply]
    have hΘΘ : ∀ z, Θ (Θ z) = z := fun z => Subtype.ext (by
      change θ • (θ • z.1) = z.1; rw [← mul_smul, hθ, one_smul])
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hΘΘ, hΘΘ, add_comm]

def rootV (k : ι) : realRootSpan P b := ⟨P.root k, root_mem_realRootSpan P b k⟩

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma rootV_ne_zero (k : ι) : rootV P b k ≠ 0 :=
  fun h => P.ne_zero k (congr_arg Subtype.val h)

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma InvFormData.cauchy_schwarz {hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support}
    (D : InvFormData P b θ hθb) (x y : realRootSpan P b) :
    (D.B x y) ^ 2 ≤ D.B x x * D.B y y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hyy : 0 < D.B y y := D.pos y hy
    set t : ℝ := D.B x y / D.B y y
    have h0 : 0 ≤ D.B (x - t • y) (x - t • y) := D.nonneg _
    have hexp : D.B (x - t • y) (x - t • y) =
        D.B x x - 2 * t * D.B x y + t ^ 2 * D.B y y := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, D.symm y x]
      ring
    rw [hexp] at h0
    have hmul : 0 ≤ (D.B x x - 2 * t * D.B x y + t ^ 2 * D.B y y) * D.B y y :=
      mul_nonneg h0 hyy.le
    have hsimp : (D.B x x - 2 * t * D.B x y + t ^ 2 * D.B y y) * D.B y y =
        D.B x x * D.B y y - (D.B x y) ^ 2 := by
      dsimp only [t]; field_simp [hyy.ne']; ring
    linarith

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma InvFormData.sRefl_apply {hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support}
    (D : InvFormData P b θ hθb) (k : ι) (x : realRootSpan P b) :
    weylActV P b (sRefl P k) x =
      x - (2 * D.B x (rootV P b k) / D.B (rootV P b k) (rootV P b k)) • rootV P b k := by
  have hkk : 0 < D.B (rootV P b k) (rootV P b k) := D.pos _ (rootV_ne_zero P b k)
  have hreal : ∃ c : ℝ, weylActV P b (sRefl P k) x = x - c • rootV P b k := by
    have h1 : (weylActV P b (sRefl P k) x - x).1 = -(P.coroot' k x.1) • P.root k := by
      change P.reflection k x.1 - x.1 = _
      rw [P.reflection_apply]; module
    have hmem : (weylActV P b (sRefl P k) x - x).1 ∈ realRootSpan P b :=
      (weylActV P b (sRefl P k) x - x).2
    set z : ℂ := P.coroot' k x.1
    refine ⟨z.re, ?_⟩
    have him : z.im = 0 := by
      have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by rw [mul_comm]; exact (Complex.re_add_im z).symm
      have heq : ((weylActV P b (sRefl P k) x - x).1 + z.re • P.root k) +
          Complex.I • (z.im • P.root k) = 0 := by
        have h1' : (weylActV P b (sRefl P k) x - x).1 = -(z • P.root k) := by
          rw [← neg_smul]; exact h1
        rw [h1']
        have hzs : z • P.root k = z.re • P.root k + Complex.I • (z.im • P.root k) := by
          conv_lhs => rw [hz]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [hzs]; abel
      have hdisj := realRootSpan_disjoint_I P b
        (add_mem hmem (Submodule.smul_mem _ z.re (root_mem_realRootSpan P b k)))
        (Submodule.smul_mem _ z.im (root_mem_realRootSpan P b k)) heq
      rcases smul_eq_zero.mp hdisj.2 with h0 | h0
      · exact h0
      · exact False.elim (P.ne_zero k h0)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    apply Subtype.ext
    change P.reflection k x.1 = x.1 - z.re • P.root k
    have hzr : P.coroot' k x.1 = ((z.re : ℝ) : ℂ) := hz_eq
    have hsm : P.coroot' k x.1 • P.root k = z.re • P.root k := by
      rw [hzr]; exact Complex.coe_smul z.re (P.root k)
    change P.reflection k x.1 = x.1 - z.re • P.root k
    rw [P.reflection_apply, hsm]
  obtain ⟨c, hc⟩ := hreal
  have hself : weylActV P b (sRefl P k) (rootV P b k) = -rootV P b k :=
    Subtype.ext (reflection_apply_self P k)
  have hpair : D.B (weylActV P b (sRefl P k) x) (rootV P b k) = -D.B x (rootV P b k) := by
    have := D.weyl_inv (sRefl P k) x (rootV P b k)
    rw [hself, map_neg] at this; linarith
  rw [hc, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hpair
  have hc_eq : c = 2 * D.B x (rootV P b k) / D.B (rootV P b k) (rootV P b k) := by
    rw [eq_div_iff hkk.ne']; linarith
  rw [hc, hc_eq]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma InvFormData.twistedOp_symm {hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support}
    (D : InvFormData P b θ hθb) (hθ : θ * θ = 1)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w) (x y : realRootSpan P b) :
    D.B (twistedOpV P b θ hθb w x) y = D.B x (twistedOpV P b θ hθb w y) := by
  have hsq : ∀ z, twistedOpV P b θ hθb w (twistedOpV P b θ hθb w z) = z := fun z =>
    Subtype.ext (by
      have := isTwisted_mul_theta_sq P θ hθ hw
      change w.1 • (θ • (w.1 • (θ • z.1))) = z.1
      calc w.1 • (θ • (w.1 • (θ • z.1)))
          = ((w.1 * θ) * (w.1 * θ)) • z.1 := by rw [mul_smul, mul_smul, mul_smul]
        _ = z.1 := by rw [this, one_smul])
  have hinv := (D.weyl_inv w (thetaActV P b θ hθb x)
    (thetaActV P b θ hθb (twistedOpV P b θ hθb w y))).trans
    (D.theta_inv x (twistedOpV P b θ hθb w y))
  change D.B (twistedOpV P b θ hθb w x) (twistedOpV P b θ hθb w (twistedOpV P b θ hθb w y)) = _
    at hinv
  rwa [hsq] at hinv

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma InvFormData.exists_theta_fixed_dominant
    {hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support}
    (D : InvFormData P b θ hθb) (hθ : θ * θ = 1) :
    ∃ ρ : realRootSpan P b, thetaActV P b θ hθb ρ = ρ ∧
      ∀ k : ι, b.IsPos k → 0 < D.B ρ (rootV P b k) := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  let evalMap : realRootSpan P b →ₗ[ℝ] (b.support → ℝ) :=
    { toFun := fun x i => D.B x (rootV P b i.1)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
  have hinj : Injective evalMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hperp : ∀ m, ∀ hm : m ∈ realRootSpan P b, D.B x ⟨m, hm⟩ = 0 := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨i, hi, rfl⟩
        exact congr_fun hx ⟨i, hi⟩
      · exact map_zero (D.B x)
      · intro a c ha hc iha ihc
        have : (⟨a + c, add_mem ha hc⟩ : realRootSpan P b) = ⟨a, ha⟩ + ⟨c, hc⟩ := rfl
        rw [this, map_add, iha, ihc, add_zero]
      · intro r a ha iha
        have : (⟨r • a, Submodule.smul_mem _ r ha⟩ : realRootSpan P b) = r • ⟨a, ha⟩ := rfl
        rw [this, map_smul, iha, smul_eq_mul, mul_zero]
    by_contra hne
    exact (D.pos x hne).ne' (hperp x.1 x.2)
  have hfr_eq : Module.finrank ℝ (realRootSpan P b) = Module.finrank ℝ (b.support → ℝ) := by
    classical
    have hli : LinearIndependent ℝ (fun i : b.support => rootV P b i.1) := by
      rw [linearIndependent_iff']
      intro s g hsum i his
      have hsum' : ∑ j ∈ s, g j • P.root j.1 = 0 := by
        have h1 := congr_arg Subtype.val hsum
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1
      let g' : ι → ℝ := fun r =>
        if hr : r ∈ b.support then if ⟨r, hr⟩ ∈ s then g ⟨r, hr⟩ else 0 else 0
      have hsum'' : ∑ r ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, g' r • P.root r = 0 := by
        rw [Finset.sum_map]
        refine (Finset.sum_congr rfl fun j hj => ?_).trans hsum'
        simp [g', j.2, hj]
      have hsub : (↑(s.map ⟨Subtype.val, Subtype.val_injective⟩) : Set ι) ⊆ b.support := by
        intro r hr
        rcases Finset.mem_map.mp hr with ⟨j, _, rfl⟩; exact j.2
      have h0 := linearIndepOn_iff'.mp (linearIndepOn_real_support P b) _ g' hsub hsum'' i.1
        (Finset.mem_map.mpr ⟨i, his, rfl⟩)
      simpa [g', i.2, his] using h0
    have hsp : Submodule.span ℝ (range fun i : b.support => rootV P b i.1) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      refine Submodule.span_induction (p := fun m hm =>
        (⟨m, hm⟩ : realRootSpan P b) ∈
          Submodule.span ℝ (range fun i : b.support => rootV P b i.1)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, hi, rfl⟩
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · exact zero_mem _
      · intro a c ha hc iha ihc; exact add_mem iha ihc
      · intro r a ha iha; exact Submodule.smul_mem _ r iha
    let bas := Module.Basis.mk hli hsp.ge
    rw [Module.finrank_eq_card_basis bas, Module.finrank_pi]
  have hsurj : Surjective evalMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hinj
  obtain ⟨ρ₀, hρ₀⟩ := hsurj (fun _ => (1 : ℝ))
  have hsq : thetaActV P b θ hθb (thetaActV P b θ hθb ρ₀) = ρ₀ := Subtype.ext (by
    change θ • (θ • ρ₀.1) = ρ₀.1; rw [← mul_smul, hθ, one_smul])
  let ρ := ρ₀ + thetaActV P b θ hθb ρ₀
  have hρ_fix : thetaActV P b θ hθb ρ = ρ := by
    dsimp only [ρ]; rw [map_add, hsq, add_comm]
  have hρ_simple : ∀ i, i ∈ b.support → D.B ρ (rootV P b i) = 2 := fun i hi => by
    have h1 : D.B ρ₀ (rootV P b i) = 1 := congr_fun hρ₀ ⟨i, hi⟩
    have h2 : D.B (thetaActV P b θ hθb ρ₀) (rootV P b i) = 1 := by
      have hth : thetaActV P b θ hθb (rootV P b i) = rootV P b (θ.indexEquiv i) :=
        Subtype.ext (Equiv.root_indexEquiv_eq_smul (P := P) i θ).symm
      rw [← D.theta_inv, hsq, hth]
      exact congr_fun hρ₀ ⟨θ.indexEquiv i, hθb i hi⟩
    dsimp only [ρ]; rw [map_add, LinearMap.add_apply, h1, h2]; norm_num
  refine ⟨ρ, hρ_fix, fun k hk => ?_⟩
  obtain ⟨c, ⟨j₀, hj₀, hcj₀⟩, hc⟩ := pos_root_nat_sum P b hk
  have hsum : rootV P b k = ∑ j ∈ b.support, (c j : ℝ) • rootV P b j := by
    apply Subtype.ext
    change P.root k = (∑ j ∈ b.support, (c j : ℝ) • rootV P b j).1
    rw [hc, AddSubmonoidClass.coe_finsetSum]; rfl
  rw [hsum, map_sum]
  refine Finset.sum_pos' (fun j hj => ?_) ⟨j₀, hj₀, ?_⟩
  · rw [map_smul, smul_eq_mul, hρ_simple j hj]; positivity
  · rw [map_smul, smul_eq_mul, hρ_simple j₀ hj₀]; positivity

omit [Module.Finite ℂ M] in
lemma not_realMinusEig_le (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {v w : P.weylGroup} (hv : IsTwistedInvolution P θ v) (hw : IsTwistedInvolution P θ w)
    (hvw : BruhatLT P b v w) :
    ¬ (realMinusEig P b θ hθb w ≤ realMinusEig P b θ hθb v) := by
  obtain ⟨D⟩ := exists_invFormData P b θ hθ hθb
  obtain ⟨ρ, hρ_fix, hρ_pos⟩ := D.exists_theta_fixed_dominant P b θ hθ
  have hstep_dec : ∀ {u u' : P.weylGroup}, BruhatStep P b u u' →
      D.B (weylActV P b u' ρ) ρ < D.B (weylActV P b u ρ) ρ := by
    intro u u' hst
    obtain ⟨k, hk, rfl, hlt⟩ := bruhatStep_pos P b hst
    have hpos_uk : b.IsPos ((u⁻¹).1.indexEquiv k) :=
      isPos_inv_of_coxeterLength_lt P b hk hlt
    have h1 : 0 < D.B ρ (rootV P b k) := hρ_pos k hk
    have h2 : 0 < D.B (weylActV P b u ρ) (rootV P b k) := by
      have heq : weylActV P b u⁻¹ (rootV P b k) = rootV P b ((u⁻¹).1.indexEquiv k) :=
        Subtype.ext (Equiv.root_indexEquiv_eq_smul (P := P) k (u⁻¹).1).symm
      have hinv := D.weyl_inv u⁻¹ (weylActV P b u ρ) (rootV P b k)
      have hcan : weylActV P b u⁻¹ (weylActV P b u ρ) = ρ := Subtype.ext (by
        change (u⁻¹).1 • (u.1 • ρ.1) = ρ.1
        rw [← mul_smul, show (u⁻¹).1 * u.1 = (u⁻¹ * u).1 from rfl,
          inv_mul_cancel, show (1 : P.weylGroup).1 = (1 : P.Aut) from rfl, one_smul])
      rw [hcan, heq] at hinv
      rw [← hinv]; exact hρ_pos _ hpos_uk
    have hkk : 0 < D.B (rootV P b k) (rootV P b k) := D.pos _ (rootV_ne_zero P b k)
    have hmul : weylActV P b (sRefl P k * u) ρ =
        weylActV P b (sRefl P k) (weylActV P b u ρ) :=
      Subtype.ext (mul_smul (sRefl P k).1 u.1 ρ.1)
    rw [hmul, D.sRefl_apply P b θ k (weylActV P b u ρ), map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, D.symm (rootV P b k) ρ]
    have hpos_sub : 0 < 2 * D.B (weylActV P b u ρ) (rootV P b k) /
        D.B (rootV P b k) (rootV P b k) * D.B ρ (rootV P b k) := by positivity
    linarith
  have hstrict : D.B (weylActV P b w ρ) ρ < D.B (weylActV P b v ρ) ρ := by
    have haux : ∀ x y : P.weylGroup, BruhatLE P b x y → x ≠ y →
        D.B (weylActV P b y ρ) ρ < D.B (weylActV P b x ρ) ρ := by
      intro x y hle
      induction hle with
      | refl => intro hne; exact False.elim (hne rfl)
      | @tail a c _ hst ih =>
        intro _
        by_cases hxa : x = a
        · subst hxa; exact hstep_dec hst
        · exact (hstep_dec hst).trans (ih hxa)
    exact haux v w hvw.1 hvw.2
  intro hsub
  let Tw := twistedOpV P b θ hθb w
  let Tv := twistedOpV P b θ hθb v
  have hTw_sq : ∀ z, Tw (Tw z) = z := fun z => Subtype.ext (by
    have := isTwisted_mul_theta_sq P θ hθ hw
    change w.1 • (θ • (w.1 • (θ • z.1))) = z.1
    calc w.1 • (θ • (w.1 • (θ • z.1))) = ((w.1 * θ) * (w.1 * θ)) • z.1 := by rw [mul_smul, mul_smul, mul_smul]
      _ = z.1 := by rw [this, one_smul])
  let a : realRootSpan P b := (1 / 2 : ℝ) • (ρ + Tw ρ)
  let c : realRootSpan P b := (1 / 2 : ℝ) • (ρ - Tw ρ)
  have hdecomp : ρ = a + c := by
    dsimp only [a, c]; module
  have hTw_a : Tw a = a := by
    dsimp only [a]; rw [map_smul, map_add, hTw_sq, add_comm]
  have hTw_c : Tw c = -c := by
    dsimp only [c]; rw [map_smul, map_sub, hTw_sq, ← smul_neg, neg_sub]
  have hc_mem : c ∈ realMinusEig P b θ hθb w := by
    rw [realMinusEig, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change Tw c + c = 0; rw [hTw_c, neg_add_cancel]
  have hTv_c : Tv c = -c := by
    have := hsub hc_mem
    rw [realMinusEig, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  have hac0 : D.B a c = 0 := by
    have := D.twistedOp_symm P b θ hθ hw a c
    rw [hTw_a, hTw_c, map_neg] at this; linarith
  have hTvac0 : D.B (Tv a) c = 0 := by
    rw [D.twistedOp_symm P b θ hθ hv, hTv_c, map_neg, hac0, neg_zero]
  have hTvaa : D.B (Tv a) a ≤ D.B a a := by
    have hcs := D.cauchy_schwarz P b θ (Tv a) a
    have hiso : D.B (Tv a) (Tv a) = D.B a a :=
      (D.weyl_inv v _ _).trans (D.theta_inv a a)
    rw [hiso, ← sq] at hcs
    nlinarith [D.nonneg a, sq_nonneg (D.B (Tv a) a - D.B a a)]
  have hTw_ρ : Tw ρ = weylActV P b w ρ := by
    change weylActV P b w (thetaActV P b θ hθb ρ) = _; rw [hρ_fix]
  have hTv_ρ : Tv ρ = weylActV P b v ρ := by
    change weylActV P b v (thetaActV P b θ hθb ρ) = _; rw [hρ_fix]
  have hw_val : D.B (weylActV P b w ρ) ρ = D.B a a - D.B c c := by
    rw [← hTw_ρ, hdecomp, map_add Tw, hTw_a, hTw_c]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      D.symm c a, hac0]
    ring
  have hv_val : D.B (weylActV P b v ρ) ρ = D.B (Tv a) a - D.B c c := by
    rw [← hTv_ρ, hdecomp, map_add Tv, hTv_c]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      D.symm c a, hac0, hTvac0]
    ring
  linarith

omit [Module.Finite ℂ M] in
lemma commute_descent_apply_root (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w)
    {i : ι} (hi : i ∈ b.support) (hd : IsLeftDescent P b w i)
    (hcomm : sRefl P i * w = w * sRefl P (θ.indexEquiv i)) :
    w.1 • P.root (θ.indexEquiv i) = -P.root i := by
  have hσi : θ.indexEquiv i ∈ b.support := hθb i hi
  have hrd : IsRightDescent P b w (θ.indexEquiv i) :=
    (twisted_rightDescent_iff P b θ hθ hθb hw hi).mpr hd
  set k := w.1.indexEquiv (θ.indexEquiv i)
  have hnk : ¬ b.IsPos k := (isRightDescent_iff_not_isPos P b hσi).mp hrd
  let nk := P.reflectionPerm k k
  have hpos_nk : b.IsPos nk := (isPos_neg_iff P b k).mpr hnk
  have hsi_k : P.reflectionPerm i k = nk := by
    have h1 : (sRefl P i * w).1.indexEquiv (θ.indexEquiv i) =
        (w * sRefl P (θ.indexEquiv i)).1.indexEquiv (θ.indexEquiv i) := by rw [hcomm]
    change P.reflectionPerm i k =
      w.1.indexEquiv (P.reflectionPerm (θ.indexEquiv i) (θ.indexEquiv i)) at h1
    rwa [isPos_reflectionPerm_neg] at h1
  have hsi_nk : P.reflectionPerm i nk = k := by
    rw [← hsi_k]; exact P.reflectionPerm_involutive i k
  have hnki : nk = i := by
    by_contra hne
    have := hpos_nk.reflectionPerm hi hne
    rw [hsi_nk] at this
    exact hnk this
  calc w.1 • P.root (θ.indexEquiv i)
      = P.root k := (Equiv.root_indexEquiv_eq_smul (P := P) _ w.1).symm
    _ = -P.root nk := by
        dsimp only [nk]; rw [root_reflectionPerm, reflection_apply_self, neg_neg]
    _ = -P.root i := by rw [hnki]

lemma exists_noncommuting_descent (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {v w : P.weylGroup} (_hv : IsTwistedInvolution P θ v) (hw : IsTwistedInvolution P θ w)
    (hvw : BruhatLT P b v w)
    (hsubD : ∀ i ∈ b.support, IsLeftDescent P b w i → IsLeftDescent P b v i) :
    ∃ i ∈ b.support, IsLeftDescent P b w i ∧
      sRefl P i * w ≠ w * sRefl P (θ.indexEquiv i) := by
  by_contra hall
  push Not at hall
  let J : Set ι := {i ∈ (b.support : Set ι) | IsLeftDescent P b w i}
  have hdecomp : ∀ (n : ℕ) (y : P.weylGroup), coxeterLength P b y = n →
      ∃ (l : List ι) (x : P.weylGroup), (∀ i ∈ l, i ∈ J) ∧
        y = simpleWordProd P l * x ∧
        coxeterLength P b y = coxeterLength P b (simpleWordProd P l) + coxeterLength P b x ∧
        ∀ i ∈ J, ¬ IsLeftDescent P b x i := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy1 : y = 1 := eq_one_of_coxeterLength_eq_zero P b hy
      subst hy1
      refine ⟨[], 1, fun _ h => False.elim (List.not_mem_nil h), by simp [simpleWordProd],
        by simp [simpleWordProd, coxeterLength_one], fun i _ hd => ?_⟩
      unfold IsLeftDescent at hd; rw [coxeterLength_one] at hd; exact Nat.not_lt_zero _ hd
    | succ n ih =>
      intro y hy
      by_cases hex : ∃ i ∈ J, IsLeftDescent P b y i
      · obtain ⟨i, hiJ, hdy⟩ := hex
        have hlen' : coxeterLength P b (sRefl P i * y) = n := by
          have := coxeterLength_sRefl_mul_of_descent P b hiJ.1 hdy; omega
        obtain ⟨l, x, hlJ, hy', hadd, hmin⟩ := ih (sRefl P i * y) hlen'
        have heqy : y = simpleWordProd P (i :: l) * x := by
          rw [simpleWordProd_cons, mul_assoc, ← hy', ← mul_assoc, sRefl_mul_self, one_mul]
        refine ⟨i :: l, x, fun r hr => ?_, heqy, ?_, hmin⟩
        · rcases List.mem_cons.mp hr with rfl | h
          · exact hiJ
          · exact hlJ r h
        · have hle1 : coxeterLength P b (simpleWordProd P (i :: l)) ≤
              coxeterLength P b (simpleWordProd P l) + 1 := by
            rw [simpleWordProd_cons]
            have := coxeterLength_sRefl_le_one P b hiJ.1
            have := coxeterLength_mul_le P b (sRefl P i) (simpleWordProd P l)
            omega
          have hle2 : coxeterLength P b y ≤
              coxeterLength P b (simpleWordProd P (i :: l)) + coxeterLength P b x := by
            conv_lhs => rw [heqy]
            exact coxeterLength_mul_le P b _ _
          omega
      · push Not at hex
        exact ⟨[], y, fun _ h => False.elim (List.not_mem_nil h),
          by simp [simpleWordProd], by simp [simpleWordProd, coxeterLength_one], hex⟩
  obtain ⟨l, x, hlJ, hw_eq, hadd, hxmin⟩ := hdecomp _ w rfl
  set u := simpleWordProd P l
  have hx_one : x = 1 := by
    by_contra hx_ne
    obtain ⟨t, ht, hrd_x⟩ := exists_rightDescent_of_ne_one P b hx_ne
    have hrd_w : IsRightDescent P b w t := by
      have h1 := coxeterLength_mul_le P b u (x * sRefl P t)
      have h2 := coxeterLength_mul_sRefl_of_descent P b ht hrd_x
      have h3 : coxeterLength P b w = coxeterLength P b u + coxeterLength P b x := hadd
      have h4 : w * sRefl P t = u * (x * sRefl P t) := by rw [hw_eq, mul_assoc]
      unfold IsRightDescent; rw [h4]; omega
    set i := θ.indexEquiv t
    have hi : i ∈ b.support := hθb t ht
    have hσi : θ.indexEquiv i = t := theta_indexEquiv_invol P θ hθ t
    have hdw_i : IsLeftDescent P b w i :=
      (twisted_rightDescent_iff P b θ hθ hθb hw hi).mp (by rwa [hσi])
    have hiJ : i ∈ J := ⟨hi, hdw_i⟩
    have hw_root : w.1 • P.root t = -P.root i := by
      rw [← hσi]; exact commute_descent_apply_root P b θ hθ hθb hw hi hdw_i (hall i hi hdw_i)
    let VJ : Submodule ℝ M := Submodule.span ℝ (P.root '' J)
    have hsJ_maps : ∀ r ∈ J, ∀ z ∈ VJ, (sRefl P r).1 • z ∈ VJ := by
      intro r hr z hz
      refine Submodule.span_induction ?_ (by rw [smul_zero]; exact zero_mem _) ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        change P.reflection r (P.root j) ∈ VJ
        rw [reflection_apply_root' ℤ]
        have hjV : P.root j ∈ VJ := Submodule.subset_span ⟨j, hj, rfl⟩
        have hrV : P.root r ∈ VJ := Submodule.subset_span ⟨r, hr, rfl⟩
        exact sub_mem hjV (zsmul_mem hrV _)
      · intro a c _ _ ha hc; rw [smul_add]; exact add_mem ha hc
      · intro c a _ ha
        change (sRefl P r).1 • ((c : ℂ) • a) ∈ VJ
        rw [smul_comm]; exact Submodule.smul_mem _ c ha
    have hu_inv_maps : ∀ l' : List ι, (∀ r ∈ l', r ∈ J) →
        ∀ z ∈ VJ, (simpleWordProd P l')⁻¹.1 • z ∈ VJ := by
      intro l' hl'
      induction l' with
      | nil => intro z hz; simpa [simpleWordProd] using hz
      | cons r l' ih =>
        intro z hz
        rw [simpleWordProd_cons, mul_inv_rev, sRefl_inv]
        exact ih (fun q hq => hl' q (List.mem_cons_of_mem _ hq)) _
          (hsJ_maps r (hl' r List.mem_cons_self) z hz)
    have hxt_mem : -(x.1 • P.root t) ∈ VJ := by
      have : -(x.1 • P.root t) = (u⁻¹).1 • P.root i := by
        have h1 : u.1 • (x.1 • P.root t) = -P.root i := by
          rw [← mul_smul, show u.1 * x.1 = (u * x).1 from rfl, ← hw_eq, hw_root]
        calc -(x.1 • P.root t)
            = -((u⁻¹).1 • (u.1 • (x.1 • P.root t))) := by
              rw [← mul_smul, show (u⁻¹).1 * u.1 = (u⁻¹ * u).1 from rfl,
                inv_mul_cancel, show (1 : P.weylGroup).1 = (1 : P.Aut) from rfl, one_smul]
          _ = -((u⁻¹).1 • (-P.root i)) := by rw [h1]
          _ = (u⁻¹).1 • P.root i := by rw [smul_neg, neg_neg]
      rw [this]
      exact hu_inv_maps l hlJ _ (Submodule.subset_span ⟨i, hiJ, rfl⟩)
    have hxt_not_pos : ¬ b.IsPos (x.1.indexEquiv t) :=
      (isRightDescent_iff_not_isPos P b ht).mp hrd_x
    set γ := P.reflectionPerm (x.1.indexEquiv t) (x.1.indexEquiv t)
    have hγ_pos : b.IsPos γ := (isPos_neg_iff P b _).mpr hxt_not_pos
    have hγ_root : P.root γ = -(x.1 • P.root t) := by
      dsimp only [γ]
      rw [root_reflectionPerm, reflection_apply_self, Equiv.root_indexEquiv_eq_smul]
    obtain ⟨c, _, hc⟩ := pos_root_nat_sum P b hγ_pos
    have hVJ_rep : ∃ d : ι → ℝ, (∀ j ∈ b.support, j ∉ J → d j = 0) ∧
        P.root γ = ∑ j ∈ b.support, d j • P.root j := by
      rw [hγ_root]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hxt_mem
      · rintro _ ⟨j, hjJ, rfl⟩
        classical
        exact ⟨fun r => if r = j then (1 : ℝ) else 0,
          fun r _ hrJ => if_neg (fun heq : r = j => hrJ (heq.symm ▸ hjJ)),
          by simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq' b.support j, if_pos (show j ∈ b.support from hjJ.1)]⟩
      · exact ⟨fun _ => 0, fun _ _ _ => rfl, by simp⟩
      · rintro _ _ _ _ ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩
        exact ⟨fun r => d₁ r + d₂ r, fun r hr hrJ => by simp [hd₁ r hr hrJ, hd₂ r hr hrJ],
          by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ =>
            (add_smul (d₁ r) (d₂ r) (P.root r)).symm⟩
      · rintro s _ _ ⟨d₁, hd₁, rfl⟩
        exact ⟨fun r => s * d₁ r, fun r hr hrJ => by simp [hd₁ r hr hrJ],
          by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ =>
            (mul_smul s (d₁ r) (P.root r)).symm⟩
    obtain ⟨d, hd0, hd⟩ := hVJ_rep
    have hcd : ∀ j ∈ b.support, (c j : ℝ) = d j := by
      have hdiff : ∑ j ∈ b.support, ((c j : ℝ) - d j) • P.root j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hc, ← hd, sub_self]
      intro j hj
      exact sub_eq_zero.mp (linearIndepOn_iff'.mp (linearIndepOn_real_support P b)
        b.support (fun r => (c r : ℝ) - d r) (fun _ h => h) hdiff j hj)
    have hc0 : ∀ j ∈ b.support, j ∉ J → c j = 0 := fun j hj hjJ => by
      have : (c j : ℝ) = 0 := (hcd j hj).trans (hd0 j hj hjJ)
      exact_mod_cast this
    have happly : -P.root t = ∑ j ∈ b.support, (c j : ℝ) • P.root ((x⁻¹).1.indexEquiv j) := by
      have h1 : (x⁻¹).1 • P.root γ = -P.root t := by
        rw [hγ_root, smul_neg, ← mul_smul,
          show (x⁻¹).1 * x.1 = (x⁻¹ * x).1 from rfl, inv_mul_cancel, show (1 : P.weylGroup).1 = (1 : P.Aut) from rfl, one_smul]
      rw [← h1, hc]
      have hsmul : ∀ (s : ℝ) (z : M), (x⁻¹).1 • (s • z) = s • ((x⁻¹).1 • z) := fun s z => by
        change (x⁻¹).1 • ((s : ℂ) • z) = (s : ℂ) • ((x⁻¹).1 • z); exact smul_comm _ _ _
      have hfin : ∀ S : Finset ι, (x⁻¹).1 • (∑ j ∈ S, (c j : ℝ) • P.root j) =
          ∑ j ∈ S, (c j : ℝ) • P.root ((x⁻¹).1.indexEquiv j) := fun S => by
        classical
        refine Finset.induction_on S (smul_zero _) fun r S hr ih => ?_
        rw [Finset.sum_insert hr, Finset.sum_insert hr, smul_add, ih, hsmul,
          Equiv.root_indexEquiv_eq_smul]
      exact hfin b.support
    obtain ⟨D⟩ := exists_invFormData P b θ hθ hθb
    obtain ⟨ρ, _, hρ_pos⟩ := D.exists_theta_fixed_dominant P b θ hθ
    have hV_eq : -rootV P b t =
        ∑ j ∈ b.support, (c j : ℝ) • rootV P b ((x⁻¹).1.indexEquiv j) := by
      apply Subtype.ext
      change -P.root t = (∑ j ∈ b.support, (c j : ℝ) • rootV P b ((x⁻¹).1.indexEquiv j)).1
      rw [happly, AddSubmonoidClass.coe_finsetSum]; rfl
    have hlhs : D.B ρ (-rootV P b t) < 0 := by
      rw [map_neg]; linarith [hρ_pos t (b.isPos_of_mem_support ht)]
    have hrhs : 0 ≤ D.B ρ (∑ j ∈ b.support, (c j : ℝ) • rootV P b ((x⁻¹).1.indexEquiv j)) := by
      rw [map_sum]
      refine Finset.sum_nonneg fun j hj => ?_
      by_cases hjJ : j ∈ J
      · have hpos_j : b.IsPos ((x⁻¹).1.indexEquiv j) := by
          by_contra hneg
          exact hxmin j hjJ ((isLeftDescent_iff_not_isPos P b hj).mpr hneg)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (hρ_pos _ hpos_j).le
      · simp [hc0 j hj hjJ]
    rw [hV_eq] at hlhs
    linarith
  have hw_u : w = simpleWordProd P l := by rw [hw_eq, hx_one, mul_one]
  have hle_v : ∀ l' : List ι, (∀ r ∈ l', r ∈ J) → BruhatLE P b (simpleWordProd P l') v := by
    intro l' hl'
    induction l' with
    | nil =>
      obtain ⟨lz, hlz, hpz, hlenz⟩ := exists_reducedWord P b v
      have h1 := bruhatLE_of_reduced_subword P b (List.nil_sublist lz) hlz (by rwa [hpz])
      rwa [hpz] at h1
    | cons r l' ih =>
      have hrJ : r ∈ J := hl' r List.mem_cons_self
      rw [simpleWordProd_cons]
      exact bruhat_mul_left_le P b (ih (fun q hq => hl' q (List.mem_cons_of_mem _ hq)))
        hrJ.1 (hsubD r hrJ.1 hrJ.2)
  exact hvw.2 (bruhatLE_antisymm P b hvw.1 (hw_u ▸ hle_v l hlJ))

/-! ### Section 5: Eigenspace relations and strong induction on `V` -/

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma realMinusEig_sRefl_conj (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (w : P.weylGroup) (i : ι) :
    realMinusEig P b θ hθb w =
      (realMinusEig P b θ hθb (sRefl P i * w * sRefl P (θ.indexEquiv i))).map
        (sReflEquivV P b i).toLinearMap := by
  have hcomm_θ : (sRefl P (θ.indexEquiv i)).1 * θ = θ * (sRefl P i).1 := by
    have h1 := aut_conj_reflection P θ i
    rw [theta_inv_eq P θ hθ] at h1
    have h1' : θ * (sRefl P i).1 * θ = (sRefl P (θ.indexEquiv i)).1 := h1
    calc (sRefl P (θ.indexEquiv i)).1 * θ
        = (θ * (sRefl P i).1 * θ) * θ := by rw [h1']
      _ = θ * (sRefl P i).1 := by rw [mul_assoc, hθ, mul_one]
  have hsi2 : (sRefl P i).1 * (sRefl P i).1 = 1 :=
    congr_arg Subtype.val (sRefl_mul_self P i)
  ext x; constructor
  · intro hx
    rw [mem_realMinusEig_iff] at hx
    refine ⟨sReflEquivV P b i x, (mem_realMinusEig_iff P b θ hθb _ _).mpr ?_,
      (sReflEquivV P b i).apply_symm_apply x⟩
    change ((sRefl P i).1 * w.1 * (sRefl P (θ.indexEquiv i)).1 * θ) •
      ((sRefl P i).1 • x.1) = -((sRefl P i).1 • x.1)
    have hmul : ((sRefl P i).1 * w.1 * (sRefl P (θ.indexEquiv i)).1 * θ) * (sRefl P i).1 =
        (sRefl P i).1 * (w.1 * θ) := by
      calc ((sRefl P i).1 * w.1 * (sRefl P (θ.indexEquiv i)).1 * θ) * (sRefl P i).1
          = (sRefl P i).1 * w.1 * ((sRefl P (θ.indexEquiv i)).1 * θ) * (sRefl P i).1 := by group
        _ = (sRefl P i).1 * w.1 * θ * ((sRefl P i).1 * (sRefl P i).1) := by rw [hcomm_θ]; group
        _ = (sRefl P i).1 * (w.1 * θ) := by rw [hsi2]; group
    rw [← mul_smul, hmul, mul_smul, hx, smul_neg]
  · rintro ⟨y, hy, rfl⟩
    replace hy := (mem_realMinusEig_iff P b θ hθb _ y).mp hy
    rw [mem_realMinusEig_iff]
    change (w.1 * θ) • ((sRefl P i).1 • y.1) = -((sRefl P i).1 • y.1)
    have hmul : (sRefl P i).1 * ((sRefl P i).1 * w.1 * (sRefl P (θ.indexEquiv i)).1 * θ) =
        (w.1 * θ) * (sRefl P i).1 := by
      calc (sRefl P i).1 * ((sRefl P i).1 * w.1 * (sRefl P (θ.indexEquiv i)).1 * θ)
          = ((sRefl P i).1 * (sRefl P i).1) * w.1 *
              ((sRefl P (θ.indexEquiv i)).1 * θ) := by group
        _ = (w.1 * θ) * (sRefl P i).1 := by rw [hsi2, hcomm_θ]; group
    rw [← mul_smul, ← hmul, mul_smul]
    change (sRefl P i).1 • (((sRefl P i * w * sRefl P (θ.indexEquiv i)).1 * θ) • y.1) = _
    rw [hy, smul_neg]

omit [Module.Finite ℂ M] in
lemma realMinusEig_commute_descent (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    {w : P.weylGroup} (hw : IsTwistedInvolution P θ w)
    {i : ι} (hi : i ∈ b.support) (hd : IsLeftDescent P b w i)
    (hcomm : sRefl P i * w = w * sRefl P (θ.indexEquiv i)) :
    realMinusEig P b θ hθb (sRefl P i * w) ≤ realMinusEig P b θ hθb w ∧
    (realMinusEig P b θ hθb w).map (sReflEquivV P b i).toLinearMap =
      realMinusEig P b θ hθb w ∧
    Module.finrank ℝ (realMinusEig P b θ hθb w) =
      Module.finrank ℝ (realMinusEig P b θ hθb (sRefl P i * w)) + 1 := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  obtain ⟨D⟩ := exists_invFormData P b θ hθ hθb
  have hw'_tw : IsTwistedInvolution P θ (sRefl P i * w) :=
    (isTwisted_sRefl_mul_iff P θ hw i).mpr hcomm
  have hα_w : (w.1 * θ) • P.root i = -P.root i := by
    rw [mul_smul, ← Equiv.root_indexEquiv_eq_smul]
    exact commute_descent_apply_root P b θ hθ hθb hw hi hd hcomm
  have hα_mem : rootV P b i ∈ realMinusEig P b θ hθb w :=
    (mem_realMinusEig_iff P b θ hθb w _).mpr hα_w
  have hα_w' : twistedOpV P b θ hθb (sRefl P i * w) (rootV P b i) = rootV P b i := by
    apply Subtype.ext
    change ((sRefl P i).1 * w.1 * θ) • P.root i = P.root i
    rw [mul_assoc, mul_smul, hα_w, smul_neg]
    change -(P.reflection i (P.root i)) = P.root i
    rw [reflection_apply_self, neg_neg]
  have hperp : ∀ x ∈ realMinusEig P b θ hθb (sRefl P i * w),
      D.B x (rootV P b i) = 0 := fun x hx => by
    have hTx : twistedOpV P b θ hθb (sRefl P i * w) x = -x := by
      rw [realMinusEig, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx
      exact eq_neg_of_add_eq_zero_left hx
    have h1 := D.twistedOp_symm P b θ hθ hw'_tw x (rootV P b i)
    rw [hTx, hα_w', map_neg, LinearMap.neg_apply] at h1
    linarith
  have hsi_fix : ∀ x ∈ realMinusEig P b θ hθb (sRefl P i * w),
      weylActV P b (sRefl P i) x = x := fun x hx => by
    rw [D.sRefl_apply P b θ i x, hperp x hx]; simp
  have hle : realMinusEig P b θ hθb (sRefl P i * w) ≤ realMinusEig P b θ hθb w := by
    intro x hx
    have hfix : (sRefl P i).1 • x.1 = x.1 := congr_arg Subtype.val (hsi_fix x hx)
    rw [mem_realMinusEig_iff] at hx ⊢
    have h1 : (w.1 * θ) • x.1 = (sRefl P i).1 • (((sRefl P i * w).1 * θ) • x.1) := by
      change (w.1 * θ) • x.1 = (sRefl P i).1 • (((sRefl P i).1 * w.1 * θ) • x.1)
      rw [← mul_smul, ← mul_assoc, ← mul_assoc,
        show (sRefl P i).1 * (sRefl P i).1 = (sRefl P i * sRefl P i).1 from rfl,
        sRefl_mul_self, show (1 : P.weylGroup).1 = (1 : P.Aut) from rfl, one_mul]
    rw [h1, hx, smul_neg, hfix]
  have hsup : realMinusEig P b θ hθb (sRefl P i * w) ⊔ (ℝ ∙ rootV P b i) =
      realMinusEig P b θ hθb w := by
    refine le_antisymm (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hα_mem)) ?_
    intro x hx
    have hii : 0 < D.B (rootV P b i) (rootV P b i) := D.pos _ (rootV_ne_zero P b i)
    set c : ℝ := D.B x (rootV P b i) / D.B (rootV P b i) (rootV P b i)
    let y : realRootSpan P b := x - c • rootV P b i
    have hy_w : y ∈ realMinusEig P b θ hθb w :=
      sub_mem hx (Submodule.smul_mem _ c hα_mem)
    have hy_perp : D.B y (rootV P b i) = 0 := by
      dsimp only [y, c]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, div_mul_cancel₀ _ hii.ne', sub_self]
    have hy_fix : (sRefl P i).1 • y.1 = y.1 := by
      have h1 := D.sRefl_apply P b θ i y
      rw [hy_perp, mul_zero, zero_div, zero_smul, sub_zero] at h1
      exact congr_arg Subtype.val h1
    have hy_w' : y ∈ realMinusEig P b θ hθb (sRefl P i * w) := by
      rw [mem_realMinusEig_iff] at hy_w ⊢
      change ((sRefl P i).1 * (w.1 * θ)) • y.1 = -y.1
      rw [mul_smul, hy_w, smul_neg, hy_fix]
    have hx_eq : x = y + c • rootV P b i := by dsimp only [y]; abel
    rw [hx_eq]
    exact Submodule.mem_sup.mpr ⟨y, hy_w', c • rootV P b i,
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩
  have hinf : realMinusEig P b θ hθb (sRefl P i * w) ⊓ (ℝ ∙ rootV P b i) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
    have hp := hperp _ hx1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
    rcases mul_eq_zero.mp hp with rfl | h
    · exact zero_smul _ _
    · exact False.elim ((D.pos _ (rootV_ne_zero P b i)).ne' h)
  have hmap : (realMinusEig P b θ hθb w).map (sReflEquivV P b i).toLinearMap =
      realMinusEig P b θ hθb w := by
    have heq_conj : sRefl P i * w * sRefl P (θ.indexEquiv i) = w := by
      rw [hcomm, mul_assoc, sRefl_mul_self, mul_one]
    have h1 := realMinusEig_sRefl_conj P b θ hθ hθb w i
    rw [heq_conj] at h1
    exact h1.symm
  have hfr : Module.finrank ℝ (realMinusEig P b θ hθb w) =
      Module.finrank ℝ (realMinusEig P b θ hθb (sRefl P i * w)) + 1 := by
    set E1 : Submodule ℝ (realRootSpan P b) := realMinusEig P b θ hθb (sRefl P i * w)
    set L1 : Submodule ℝ (realRootSpan P b) := ℝ ∙ rootV P b i
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq E1 L1
    have hL1 : Module.finrank ℝ L1 = 1 := finrank_span_singleton (rootV_ne_zero P b i)
    have hbot : Module.finrank ℝ ↥(E1 ⊓ L1) = 0 := by rw [hinf]; exact finrank_bot ℝ _
    rw [hsup, hbot, add_zero, hL1] at h1
    exact h1
  exact ⟨hle, hmap, hfr⟩

omit [Module.Finite ℂ M] [P.IsReduced] in
lemma finrank_sRefl_map_le_succ (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (F : Submodule ℝ (realRootSpan P b)) (i : ι) :
    Module.finrank ℝ ↥(F.map (sReflEquivV P b i).toLinearMap) ≤
      Module.finrank ℝ ↥(F.map (sReflEquivV P b i).toLinearMap ⊓ F) + 1 := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  obtain ⟨D⟩ := exists_invFormData P b θ hθ hθb
  let φ : F →ₗ[ℝ] ℝ :=
    { toFun := fun x => D.B x.1 (rootV P b i)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
  have hker_le : (LinearMap.ker φ).map F.subtype ≤
      F.map (sReflEquivV P b i).toLinearMap ⊓ F := by
    rintro _ ⟨⟨x, hxF⟩, hxker, rfl⟩
    have h0 : D.B x (rootV P b i) = 0 := hxker
    have hfix : sReflEquivV P b i x = x := by
      change weylActV P b (sRefl P i) x = x
      rw [D.sRefl_apply P b θ i x, h0]; simp
    exact ⟨⟨x, hxF, hfix⟩, hxF⟩
  have hker_fr : Module.finrank ℝ (LinearMap.ker φ) ≤
      Module.finrank ℝ ↥(F.map (sReflEquivV P b i).toLinearMap ⊓ F) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hker_le
  have hmap_fr : Module.finrank ℝ ↥(F.map (sReflEquivV P b i).toLinearMap) =
      Module.finrank ℝ F :=
    LinearEquiv.finrank_map_eq (sReflEquivV P b i) F
  omega

theorem realMinusEig_cover_codim_one (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support) :
    ∀ (n : ℕ) (v w : P.weylGroup), coxeterLength P b w = n →
      IsTwistedInvolutionCover P b θ v w →
      Module.finrank ℝ (realMinusEig P b θ hθb w) =
        Module.finrank ℝ ↥(realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v) + 1 := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v w hwn hcov
    have hhv := hcov.1
    have hhw := hcov.2.1
    have hhvw := hcov.2.2.1
    have hhno := hcov.2.2.2
    have hge1 : Module.finrank ℝ ↥(realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v) + 1 ≤
        Module.finrank ℝ (realMinusEig P b θ hθb w) := by
      have hnle := not_realMinusEig_le P b θ hθ hθb hhv hhw hhvw
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne inf_le_left (fun heq => hnle (inf_eq_left.mp heq)))
    suffices hle1 : Module.finrank ℝ (realMinusEig P b θ hθb w) ≤
        Module.finrank ℝ ↥(realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v) + 1 by omega
    by_cases hdiff : ∃ i ∈ b.support, IsLeftDescent P b w i ∧ ¬ IsLeftDescent P b v i
    · obtain ⟨i, hi, hdw, hndv⟩ := hdiff
      set w' := twistedStep P θ w i
      have hw'_tw := twistedStep_isTwisted P θ hθ hhw i
      have hw'_lt := (twistedStep_down_props P b θ hθ hθb hhw hi hdw).1
      have hvw' := twisted_lift_down P b θ hθ hθb hhv hhw hhvw.1 hi hdw hndv
      have hv_eq : v = w' := by
        by_contra hne
        exact hhno ⟨w', hw'_tw, ⟨hvw', hne⟩, hw'_lt⟩
      classical
      have hw'_def : w' = if sRefl P i * w = w * sRefl P (θ.indexEquiv i)
          then sRefl P i * w else sRefl P i * w * sRefl P (θ.indexEquiv i) := by
        simp [w', twistedStep]
      rw [hw'_def] at hv_eq
      split_ifs at hv_eq with hcomm
      · subst hv_eq
        obtain ⟨hle, _, hfr⟩ := realMinusEig_commute_descent P b θ hθ hθb hhw hi hdw hcomm
        rw [inf_of_le_right hle, hfr]
      · subst hv_eq
        rw [realMinusEig_sRefl_conj P b θ hθ hθb w i]
        exact finrank_sRefl_map_le_succ P b θ hθ hθb _ i
    · have hsubD : ∀ i ∈ b.support, IsLeftDescent P b w i → IsLeftDescent P b v i := by
        intro i hi hdw; by_contra hndv; exact hdiff ⟨i, hi, hdw, hndv⟩
      obtain ⟨i, hi, hdw, hnew⟩ :=
        exists_noncommuting_descent P b θ hθ hθb hhv hhw hhvw hsubD
      have hdv : IsLeftDescent P b v i := hsubD i hi hdw
      set w' := sRefl P i * w * sRefl P (θ.indexEquiv i)
      set v' := twistedStep P θ v i
      have hpw := sRefl_conj_descent_props P b θ hθ hθb hhw hi hdw hnew
      have hcov' := twisted_cover_descent P b θ hθ hθb hcov hi hdv hdw hnew
      have hlt_w' : coxeterLength P b w' < n := by
        have h2 : coxeterLength P b w = coxeterLength P b w' + 2 := hpw.2.1
        omega
      have hih := ih (coxeterLength P b w') hlt_w' v' w' rfl hcov'
      have hEw : realMinusEig P b θ hθb w =
          (realMinusEig P b θ hθb w').map (sReflEquivV P b i).toLinearMap :=
        realMinusEig_sRefl_conj P b θ hθ hθb w i
      have hEv' : realMinusEig P b θ hθb v' ≤
          (realMinusEig P b θ hθb v).map (sReflEquivV P b i).toLinearMap := by
        classical
        have hv'_def : v' = if sRefl P i * v = v * sRefl P (θ.indexEquiv i)
            then sRefl P i * v else sRefl P i * v * sRefl P (θ.indexEquiv i) := by
          simp [v', twistedStep]
        rw [hv'_def]
        split_ifs with hcommv
        · obtain ⟨hle, hmap, _⟩ := realMinusEig_commute_descent P b θ hθ hθb hhv hi hdv hcommv
          rw [hmap]; exact hle
        · have hEv := realMinusEig_sRefl_conj P b θ hθ hθb v i
          intro x hx
          refine ⟨sReflEquivV P b i x, ?_, (sReflEquivV P b i).apply_symm_apply x⟩
          rw [hEv]; exact ⟨x, hx, rfl⟩
      have hinf_le : (realMinusEig P b θ hθb w' ⊓ realMinusEig P b θ hθb v').map
          (sReflEquivV P b i).toLinearMap ≤
          realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v := by
        rintro _ ⟨x, ⟨hxw', hxv'⟩, rfl⟩
        refine ⟨by rw [hEw]; exact ⟨x, hxw', rfl⟩, ?_⟩
        obtain ⟨y, hyv, hyx⟩ := hEv' hxv'
        have hxy : sReflEquivV P b i x = y := by
          rw [← hyx]; exact (sReflEquivV P b i).apply_symm_apply y
        exact hxy.symm ▸ hyv
      have hfr_w : Module.finrank ℝ (realMinusEig P b θ hθb w) =
          Module.finrank ℝ (realMinusEig P b θ hθb w') := by
        rw [hEw]; exact LinearEquiv.finrank_map_eq (sReflEquivV P b i) _
      have hfr_inf : Module.finrank ℝ ↥(realMinusEig P b θ hθb w' ⊓ realMinusEig P b θ hθb v') ≤
          Module.finrank ℝ ↥(realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v) := by
        rw [← LinearEquiv.finrank_map_eq (sReflEquivV P b i)
          (realMinusEig P b θ hθb w' ⊓ realMinusEig P b θ hθb v')]
        exact Submodule.finrank_mono hinf_le
      omega

/-! ### Section 6: Lifting from `V` over `ℝ` to `M = 𝔱*` (including center) over `ℂ` -/

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma rootSpan_eq_real_add_I {z : M} (hz : z ∈ P.rootSpan ℂ) :
    ∃ x ∈ realRootSpan P b, ∃ y ∈ realRootSpan P b, z = x + Complex.I • y := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨k, rfl⟩
    exact ⟨P.root k, root_mem_realRootSpan P b k, 0, zero_mem _, by simp⟩
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  · rintro _ _ _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    exact ⟨x₁ + x₂, add_mem hx₁ hx₂, y₁ + y₂, add_mem hy₁ hy₂, by rw [smul_add]; abel⟩
  · rintro c _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    refine ⟨c.re • x₁ - c.im • y₁,
      sub_mem (Submodule.smul_mem _ c.re hx₁) (Submodule.smul_mem _ c.im hy₁),
      c.re • y₁ + c.im • x₁,
      add_mem (Submodule.smul_mem _ c.re hy₁) (Submodule.smul_mem _ c.im hx₁), ?_⟩
    have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by rw [mul_comm]; exact (Complex.re_add_im c).symm
    have hII : Complex.I • (c.im • (Complex.I • y₁)) = -(c.im • y₁) := by
      calc Complex.I • (c.im • (Complex.I • y₁))
          = (Complex.I * (c.im : ℂ) * Complex.I) • y₁ := by
            rw [← Complex.coe_smul, mul_assoc, mul_smul, mul_smul]
        _ = (-(c.im : ℂ)) • y₁ := by
            congr 1
            calc Complex.I * (c.im : ℂ) * Complex.I
                = (Complex.I * Complex.I) * (c.im : ℂ) := by ring
              _ = -(c.im : ℂ) := by rw [Complex.I_mul_I]; ring
        _ = -(c.im • y₁) := by rw [neg_smul, Complex.coe_smul]
    calc c • (x₁ + Complex.I • y₁)
        = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • x₁ +
            ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • (Complex.I • y₁) := by
          conv_lhs => rw [hc]
          exact smul_add _ _ _
      _ = (c.re • x₁ + Complex.I • (c.im • x₁)) +
            (Complex.I • (c.re • y₁) + Complex.I • (c.im • (Complex.I • y₁))) := by
          have hrc : (c.re : ℂ) • (Complex.I • y₁) = Complex.I • (c.re • y₁) := by
            rw [← Complex.coe_smul, smul_comm]
          simp only [add_smul, mul_smul, hrc, Complex.coe_smul]
      _ = (c.re • x₁ - c.im • y₁) + Complex.I • (c.re • y₁ + c.im • x₁) := by
          rw [hII, smul_add, sub_eq_add_neg]; abel

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma finrank_complexified_realSubspace (F : Submodule ℝ (realRootSpan P b))
    (FC : Submodule ℂ M)
    (hmem : ∀ z : M, z ∈ FC ↔
      ∃ x : realRootSpan P b, x ∈ F ∧ ∃ y : realRootSpan P b, y ∈ F ∧
        z = x.1 + Complex.I • y.1) :
    Module.finrank ℂ FC = Module.finrank ℝ F := by
  have : Module.Finite ℝ (realRootSpan P b) := finiteDimensional_realRootSpan P b
  let bas := Module.finBasis ℝ F
  let vC : Fin (Module.finrank ℝ F) → FC := fun r =>
    ⟨(bas r).1.1, (hmem _).mpr ⟨(bas r).1, (bas r).2, 0, zero_mem F, by simp⟩⟩
  have hli : LinearIndependent ℂ vC := by
    rw [linearIndependent_iff']
    intro s g hsum r hrs
    have hval : ∑ j ∈ s, g j • (bas j).1.1 = 0 := by
      have := congr_arg Subtype.val hsum
      simpa [vC, AddSubmonoidClass.coe_finsetSum] using this
    have hsplit : (∑ j ∈ s, (g j).re • (bas j).1.1) +
        Complex.I • (∑ j ∈ s, (g j).im • (bas j).1.1) = 0 := by
      rw [← hval, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : g j = ((g j).re : ℂ) + Complex.I * ((g j).im : ℂ) := by
        rw [mul_comm]; exact (Complex.re_add_im (g j)).symm
      conv_rhs => rw [hj]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    obtain ⟨hre0, him0⟩ := realRootSpan_disjoint_I P b
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bas j).1.2)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bas j).1.2) hsplit
    have hF_re : ∑ j ∈ s, (g j).re • bas j = 0 := by
      apply Subtype.ext; apply Subtype.ext
      simpa [AddSubmonoidClass.coe_finsetSum] using hre0
    have hF_im : ∑ j ∈ s, (g j).im • bas j = 0 := by
      apply Subtype.ext; apply Subtype.ext
      simpa [AddSubmonoidClass.coe_finsetSum] using him0
    exact Complex.ext
      (linearIndependent_iff'.mp bas.linearIndependent s (fun j => (g j).re) hF_re r hrs)
      (linearIndependent_iff'.mp bas.linearIndependent s (fun j => (g j).im) hF_im r hrs)
  have hsp : Submodule.span ℂ (range vC) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨x, hxF, y, hyF, rfl⟩ := (hmem z).mp hz
    have hreal_in : ∀ (u : realRootSpan P b) (hu : u ∈ F),
        (⟨u.1, (hmem _).mpr ⟨u, hu, 0, zero_mem F, by simp⟩⟩ : FC) ∈
          Submodule.span ℂ (range vC) := fun u hu => by
      have hexp := bas.sum_repr ⟨u, hu⟩
      have hsum_eq : (⟨u.1, (hmem _).mpr ⟨u, hu, 0, zero_mem F, by simp⟩⟩ : FC) =
          ∑ r, ((bas.repr ⟨u, hu⟩ r : ℝ) : ℂ) • vC r := by
        apply Subtype.ext
        change u.1 = (∑ r, ((bas.repr ⟨u, hu⟩ r : ℝ) : ℂ) • vC r).1
        rw [AddSubmonoidClass.coe_finsetSum]
        have hval : u.1 = ∑ r, (bas.repr ⟨u, hu⟩ r) • (bas r).1.1 := by
          have h1 : (⟨u, hu⟩ : F) = ∑ r, (bas.repr ⟨u, hu⟩ r) • bas r := hexp.symm
          have h2 : u = ∑ r, (bas.repr ⟨u, hu⟩ r) • (bas r).1 := by
            have := congr_arg (Subtype.val : F → realRootSpan P b) h1
            rwa [AddSubmonoidClass.coe_finsetSum] at this
          have h3 := congr_arg (Subtype.val : realRootSpan P b → M) h2
          rwa [AddSubmonoidClass.coe_finsetSum] at h3
        rw [hval]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (bas.repr ⟨u, hu⟩ r) • (bas r).1.1 = ((bas.repr ⟨u, hu⟩ r : ℝ) : ℂ) • (bas r).1.1
        rw [Complex.coe_smul]
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hdecomp : (⟨x.1 + Complex.I • y.1, hz⟩ : FC) =
        ⟨x.1, (hmem _).mpr ⟨x, hxF, 0, zero_mem F, by simp⟩⟩ +
        Complex.I • ⟨y.1, (hmem _).mpr ⟨y, hyF, 0, zero_mem F, by simp⟩⟩ := rfl
    rw [hdecomp]
    exact add_mem (hreal_in x hxF) (Submodule.smul_mem _ Complex.I (hreal_in y hyF))
  let basC := Module.Basis.mk hli hsp.ge
  rw [Module.finrank_eq_card_basis basC, Fintype.card_fin]

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma mem_minusEigenspace_iff (w : P.weylGroup) (z : M) :
    z ∈ minusEigenspace P θ w ↔ (w.1 * θ) • z = -z := by
  rw [minusEigenspace, Module.End.mem_eigenspace_iff, neg_one_smul]; rfl

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma finrank_minusEig_inf_rootSpan (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (w : P.weylGroup) :
    Module.finrank ℂ ↥(minusEigenspace P θ w ⊓ P.rootSpan ℂ) =
      Module.finrank ℝ (realMinusEig P b θ hθb w) := by
  refine finrank_complexified_realSubspace P b (realMinusEig P b θ hθb w)
    (minusEigenspace P θ w ⊓ P.rootSpan ℂ) fun z => ⟨?_, ?_⟩
  · rintro ⟨hzw, hzr⟩
    replace hzw := (mem_minusEigenspace_iff P θ w z).mp hzw
    obtain ⟨x, hx, y, hy, rfl⟩ := rootSpan_eq_real_add_I P b hzr
    have hTx : (w.1 * θ) • x ∈ realRootSpan P b := by
      rw [mul_smul]
      exact weylGroup_maps_realRootSpan P b w (theta_maps_realRootSpan P b θ hθb hx)
    have hTy : (w.1 * θ) • y ∈ realRootSpan P b := by
      rw [mul_smul]
      exact weylGroup_maps_realRootSpan P b w (theta_maps_realRootSpan P b θ hθb hy)
    have hcomb : ((w.1 * θ) • x + x) + Complex.I • ((w.1 * θ) • y + y) = 0 := by
      have : (w.1 * θ) • (x + Complex.I • y) + (x + Complex.I • y) = 0 := by
        rw [hzw, neg_add_cancel]
      rw [smul_add, smul_comm (w.1 * θ) Complex.I] at this
      rw [← this, smul_add]; abel
    obtain ⟨hx0, hy0⟩ := realRootSpan_disjoint_I P b (add_mem hTx hx) (add_mem hTy hy) hcomb
    exact ⟨⟨x, hx⟩, (mem_realMinusEig_iff P b θ hθb w _).mpr (eq_neg_of_add_eq_zero_left hx0),
      ⟨y, hy⟩, (mem_realMinusEig_iff P b θ hθb w _).mpr (eq_neg_of_add_eq_zero_left hy0), rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    replace hx := (mem_realMinusEig_iff P b θ hθb w x).mp hx
    replace hy := (mem_realMinusEig_iff P b θ hθb w y).mp hy
    have hspan : ∀ u ∈ realRootSpan P b, u ∈ P.rootSpan ℂ := fun u hu =>
      Submodule.span_induction (fun _ ⟨i, _, h⟩ => h ▸ Submodule.subset_span ⟨i, rfl⟩)
        (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun r a _ ha => Complex.coe_smul r a ▸ Submodule.smul_mem _ (r : ℂ) ha) hu
    refine ⟨?_, add_mem (hspan x.1 x.2) (Submodule.smul_mem _ Complex.I (hspan y.1 y.2))⟩
    exact (mem_minusEigenspace_iff P θ w _).mpr (by
      rw [smul_add, smul_comm (w.1 * θ) Complex.I, hx, hy, smul_neg, neg_add])

omit [Finite ι] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] in
lemma finrank_minusEig_inf_pair_rootSpan (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (v w : P.weylGroup) :
    Module.finrank ℂ ↥(minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ) =
      Module.finrank ℝ ↥(realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v) := by
  refine finrank_complexified_realSubspace P b
    (realMinusEig P b θ hθb w ⊓ realMinusEig P b θ hθb v)
    (minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ) fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨hzw, hzv⟩, hzr⟩
    replace hzw := (mem_minusEigenspace_iff P θ w z).mp hzw
    replace hzv := (mem_minusEigenspace_iff P θ v z).mp hzv
    obtain ⟨x, hx, y, hy, rfl⟩ := rootSpan_eq_real_add_I P b hzr
    have hfor : ∀ u : P.weylGroup, (u.1 * θ) • (x + Complex.I • y) = -(x + Complex.I • y) →
        (⟨x, hx⟩ : realRootSpan P b) ∈ realMinusEig P b θ hθb u ∧
        (⟨y, hy⟩ : realRootSpan P b) ∈ realMinusEig P b θ hθb u := fun u hu => by
      have hTx : (u.1 * θ) • x ∈ realRootSpan P b := by
        rw [mul_smul]
        exact weylGroup_maps_realRootSpan P b u (theta_maps_realRootSpan P b θ hθb hx)
      have hTy : (u.1 * θ) • y ∈ realRootSpan P b := by
        rw [mul_smul]
        exact weylGroup_maps_realRootSpan P b u (theta_maps_realRootSpan P b θ hθb hy)
      have hcomb : ((u.1 * θ) • x + x) + Complex.I • ((u.1 * θ) • y + y) = 0 := by
        have : (u.1 * θ) • (x + Complex.I • y) + (x + Complex.I • y) = 0 := by
          rw [hu, neg_add_cancel]
        rw [smul_add, smul_comm (u.1 * θ) Complex.I] at this
        rw [← this, smul_add]; abel
      obtain ⟨hx0, hy0⟩ := realRootSpan_disjoint_I P b (add_mem hTx hx) (add_mem hTy hy) hcomb
      exact ⟨(mem_realMinusEig_iff P b θ hθb u _).mpr (eq_neg_of_add_eq_zero_left hx0),
        (mem_realMinusEig_iff P b θ hθb u _).mpr (eq_neg_of_add_eq_zero_left hy0)⟩
    obtain ⟨hxw, hyw⟩ := hfor w hzw
    obtain ⟨hxv, hyv⟩ := hfor v hzv
    exact ⟨⟨x, hx⟩, ⟨hxw, hxv⟩, ⟨y, hy⟩, ⟨hyw, hyv⟩, rfl⟩
  · rintro ⟨x, ⟨hxw, hxv⟩, y, ⟨hyw, hyv⟩, rfl⟩
    replace hxw := (mem_realMinusEig_iff P b θ hθb w x).mp hxw
    replace hxv := (mem_realMinusEig_iff P b θ hθb v x).mp hxv
    replace hyw := (mem_realMinusEig_iff P b θ hθb w y).mp hyw
    replace hyv := (mem_realMinusEig_iff P b θ hθb v y).mp hyv
    have hspan : ∀ u ∈ realRootSpan P b, u ∈ P.rootSpan ℂ := fun u hu =>
      Submodule.span_induction (fun _ ⟨i, _, h⟩ => h ▸ Submodule.subset_span ⟨i, rfl⟩)
        (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun r a _ ha => Complex.coe_smul r a ▸ Submodule.smul_mem _ (r : ℂ) ha) hu
    refine ⟨⟨?_, ?_⟩, add_mem (hspan x.1 x.2) (Submodule.smul_mem _ Complex.I (hspan y.1 y.2))⟩
    · exact (mem_minusEigenspace_iff P θ w _).mpr (by
        rw [smul_add, smul_comm (w.1 * θ) Complex.I, hxw, hyw, smul_neg, neg_add])
    · exact (mem_minusEigenspace_iff P θ v _).mpr (by
        rw [smul_add, smul_comm (v.1 * θ) Complex.I, hxv, hyv, smul_neg, neg_add])

omit [P.IsReduced] in
lemma finrank_minusEig_split (w : P.weylGroup) :
    Module.finrank ℂ (minusEigenspace P θ w) =
      Module.finrank ℂ ↥(minusEigenspace P θ w ⊓ P.rootSpan ℂ) +
        Module.finrank ℂ ↥(minusEigenspace P θ 1 ⊓ centerSub P) := by
  have hcompl := isCompl_rootSpan_centerSub P
  have hsup : (minusEigenspace P θ w ⊓ P.rootSpan ℂ) ⊔
      (minusEigenspace P θ 1 ⊓ centerSub P) = minusEigenspace P θ w := by
    refine le_antisymm (sup_le inf_le_left ?_) ?_
    · rintro z ⟨hz1, hzc⟩
      replace hz1 := (mem_minusEigenspace_iff P θ 1 z).mp hz1
      rw [mem_minusEigenspace_iff]
      rw [show (1 : P.weylGroup).1 * θ = θ from one_mul θ] at hz1
      rw [mul_smul, weylGroup_fixes_center P w (aut_maps_center P θ hzc), hz1]
    · intro z hz
      rw [mem_minusEigenspace_iff] at hz
      obtain ⟨r, hr, c, hc, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _)
      have hwc : (w.1 * θ) • c = θ • c := by
        rw [mul_smul]; exact weylGroup_fixes_center P w (aut_maps_center P θ hc)
      have heq : (w.1 * θ) • r + r = -(θ • c + c) := by
        apply eq_neg_of_add_eq_zero_left
        have : (w.1 * θ) • (r + c) + (r + c) = 0 := by rw [hz, neg_add_cancel]
        rw [smul_add, hwc] at this; rw [← this]; abel
      have hr0 : (w.1 * θ) • r + r = 0 := by
        have hmem : (w.1 * θ) • r + r ∈ P.rootSpan ℂ ⊓ centerSub P :=
          ⟨add_mem (aut_maps_rootSpan P _ hr) hr,
           heq ▸ neg_mem (add_mem (aut_maps_center P θ hc) hc)⟩
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hc0 : θ • c + c = 0 := neg_eq_zero.mp (heq.symm.trans hr0)
      refine Submodule.mem_sup.mpr ⟨r, ⟨?_, hr⟩, c, ⟨?_, hc⟩, rfl⟩
      · exact (mem_minusEigenspace_iff P θ w r).mpr (eq_neg_of_add_eq_zero_left hr0)
      · exact (mem_minusEigenspace_iff P θ 1 c).mpr (by
          rw [show (1 : P.weylGroup).1 * θ = θ from one_mul θ]
          exact eq_neg_of_add_eq_zero_left hc0)
  have hinf : (minusEigenspace P θ w ⊓ P.rootSpan ℂ) ⊓
      (minusEigenspace P θ 1 ⊓ centerSub P) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨_, hr⟩, ⟨_, hc⟩⟩
    have : z ∈ P.rootSpan ℂ ⊓ centerSub P := ⟨hr, hc⟩
    rwa [hcompl.inf_eq_bot] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (minusEigenspace P θ w ⊓ P.rootSpan ℂ) (minusEigenspace P θ 1 ⊓ centerSub P)
  rwa [hsup, hinf, finrank_bot, add_zero] at h

omit [P.IsReduced] in
lemma finrank_minusEig_pair_split (v w : P.weylGroup) :
    Module.finrank ℂ ↥(minusEigenspace P θ w ⊓ minusEigenspace P θ v) =
      Module.finrank ℂ ↥(minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ) +
        Module.finrank ℂ ↥(minusEigenspace P θ 1 ⊓ centerSub P) := by
  have hcompl := isCompl_rootSpan_centerSub P
  have hcenter_le : ∀ u : P.weylGroup,
      minusEigenspace P θ 1 ⊓ centerSub P ≤ minusEigenspace P θ u := fun u z ⟨hz1, hzc⟩ => by
    replace hz1 := (mem_minusEigenspace_iff P θ 1 z).mp hz1
    rw [mem_minusEigenspace_iff]
    rw [show (1 : P.weylGroup).1 * θ = θ from one_mul θ] at hz1
    rw [mul_smul, weylGroup_fixes_center P u (aut_maps_center P θ hzc), hz1]
  have hsup : (minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ) ⊔
      (minusEigenspace P θ 1 ⊓ centerSub P) =
      minusEigenspace P θ w ⊓ minusEigenspace P θ v := by
    refine le_antisymm (sup_le inf_le_left (le_inf (hcenter_le w) (hcenter_le v))) ?_
    rintro z ⟨hzw, hzv⟩
    obtain ⟨r, hr, c, hc, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _)
    have hsplit : ∀ u : P.weylGroup, r + c ∈ minusEigenspace P θ u →
        r ∈ minusEigenspace P θ u ∧ c ∈ minusEigenspace P θ 1 := fun u hu => by
      rw [mem_minusEigenspace_iff] at hu
      have hwc : (u.1 * θ) • c = θ • c := by
        rw [mul_smul]; exact weylGroup_fixes_center P u (aut_maps_center P θ hc)
      have heq : (u.1 * θ) • r + r = -(θ • c + c) := by
        apply eq_neg_of_add_eq_zero_left
        have : (u.1 * θ) • (r + c) + (r + c) = 0 := by rw [hu, neg_add_cancel]
        rw [smul_add, hwc] at this; rw [← this]; abel
      have hr0 : (u.1 * θ) • r + r = 0 := by
        have hmem : (u.1 * θ) • r + r ∈ P.rootSpan ℂ ⊓ centerSub P :=
          ⟨add_mem (aut_maps_rootSpan P _ hr) hr,
           heq ▸ neg_mem (add_mem (aut_maps_center P θ hc) hc)⟩
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hc0 : θ • c + c = 0 := neg_eq_zero.mp (heq.symm.trans hr0)
      exact ⟨(mem_minusEigenspace_iff P θ u r).mpr (eq_neg_of_add_eq_zero_left hr0),
        (mem_minusEigenspace_iff P θ 1 c).mpr (by
          rw [show (1 : P.weylGroup).1 * θ = θ from one_mul θ]
          exact eq_neg_of_add_eq_zero_left hc0)⟩
    obtain ⟨hrw, hcw⟩ := hsplit w hzw
    obtain ⟨hrv, _⟩ := hsplit v hzv
    exact Submodule.mem_sup.mpr ⟨r, ⟨⟨hrw, hrv⟩, hr⟩, c, ⟨hcw, hc⟩, rfl⟩
  have hinf : (minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ) ⊓
      (minusEigenspace P θ 1 ⊓ centerSub P) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨_, hr⟩, ⟨_, hc⟩⟩
    have : z ∈ P.rootSpan ℂ ⊓ centerSub P := ⟨hr, hc⟩
    rwa [hcompl.inf_eq_bot] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (minusEigenspace P θ w ⊓ minusEigenspace P θ v ⊓ P.rootSpan ℂ)
    (minusEigenspace P θ 1 ⊓ centerSub P)
  rwa [hsup, hinf, finrank_bot, add_zero] at h

theorem main_theorem (hθ : θ * θ = 1)
    (hθb : ∀ i ∈ b.support, θ.indexEquiv i ∈ b.support)
    (v w : P.weylGroup) (hcov : IsTwistedInvolutionCover P b θ v w) :
    Module.finrank ℂ
      (↥(minusEigenspace P θ w) ⧸
        (minusEigenspace P θ w ⊓ minusEigenspace P θ v).submoduleOf
          (minusEigenspace P θ w)) = 1 := by
  let Ew := minusEigenspace P θ w
  let Ewv := minusEigenspace P θ w ⊓ minusEigenspace P θ v
  let S : Submodule ℂ Ew := Ewv.submoduleOf Ew
  have hq := Submodule.finrank_quotient_add_finrank S
  have hS_map : S.map Ew.subtype = Ewv := by
    ext z; exact ⟨by rintro ⟨⟨_, _⟩, hz, rfl⟩; exact hz,
      fun hz => ⟨⟨z, hz.1⟩, hz, rfl⟩⟩
  have hS_fr : Module.finrank ℂ S = Module.finrank ℂ Ewv := by
    rw [← hS_map]; exact (Submodule.finrank_map_subtype_eq Ew S).symm
  have hreal := realMinusEig_cover_codim_one P b θ hθ hθb _ v w rfl hcov
  have hw_fr := finrank_minusEig_split P θ w
  have hwv_fr := finrank_minusEig_pair_split P θ v w
  rw [finrank_minusEig_inf_rootSpan P b θ hθb w] at hw_fr
  rw [finrank_minusEig_inf_pair_rootSpan P b θ hθb v w] at hwv_fr
  change Module.finrank ℂ (Ew ⧸ S) = 1
  change Module.finrank ℂ Ew = _ at hw_fr
  change Module.finrank ℂ Ewv = _ at hwv_fr
  omega

end Twisted

end Setup

end MO300822

/-- Solution to MathOverflow 300822. -/
theorem OMA.solution : type_of% @OMA.S_mo_300822.main :=
  fun P _ _ b θ hθ hθb v w hcov => MO300822.main_theorem P b θ hθ hθb v w hcov

end
