import OMAStatements.S_mo_425139

namespace OMA.P_mo_425139

open scoped TensorProduct
open OMA.S_mo_425139

universe u

section SpectralBasics

variable {K : Type u} [Field K]

lemma pow_succ_apply_left {V : Type u} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (r : ℕ) (x : V) : (f ^ (r + 1)) x = f ((f ^ r) x) := by
  rw [pow_succ']
  rfl

lemma pow_succ_apply_right {V : Type u} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (r : ℕ) (x : V) : (f ^ (r + 1)) x = (f ^ r) (f x) := by
  rw [pow_succ]
  rfl

lemma k_j (C : ExactCouple K) (x : C.D) : C.k (C.j x) = 0 :=
  LinearMap.mem_ker.mp (C.exact_jk.symm ▸ LinearMap.mem_range_self C.j x)

lemma j_i (C : ExactCouple K) (x : C.D) : C.j (C.i x) = 0 :=
  LinearMap.mem_ker.mp (C.exact_ij.symm ▸ LinearMap.mem_range_self C.i x)

lemma i_k (C : ExactCouple K) (e : C.E) : C.i (C.k e) = 0 :=
  LinearMap.mem_ker.mp (C.exact_ki.symm ▸ LinearMap.mem_range_self C.k e)

lemma range_j_le_pageZ (C : ExactCouple K) (r : ℕ) :
    LinearMap.range C.j ≤ pageZ C r := by
  rintro _ ⟨x, rfl⟩
  exact ⟨0, by rw [map_zero, k_j]⟩

lemma pageB_le_range_j (C : ExactCouple K) (r : ℕ) :
    pageB C r ≤ LinearMap.range C.j := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

lemma pageB_le_pageZ (C : ExactCouple K) (r : ℕ) :
    pageB C r ≤ pageZ C r :=
  (pageB_le_range_j C r).trans (range_j_le_pageZ C r)

lemma pageZ_zero (C : ExactCouple K) : pageZ C 0 = ⊤ := by
  ext e
  simp only [pageZ, Submodule.mem_comap, Submodule.mem_top, iff_true, pow_zero]
  exact ⟨C.k e, rfl⟩

lemma pageB_zero (C : ExactCouple K) : pageB C 0 = ⊥ := by
  ext e
  simp only [pageB, Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_bot, pow_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x = 0 at hx
    rw [hx, map_zero]
  · rintro rfl
    exact ⟨0, rfl, map_zero C.j⟩

lemma pageZ_succ_le (C : ExactCouple K) (r : ℕ) :
    pageZ C (r + 1) ≤ pageZ C r := by
  rintro e ⟨x, hx⟩
  exact ⟨C.i x, by rw [← pow_succ_apply_right, hx]⟩

lemma pageZ_antitone (C : ExactCouple K) {r s : ℕ} (h : r ≤ s) :
    pageZ C s ≤ pageZ C r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (pageZ_succ_le C _).trans ih

lemma pageB_le_succ (C : ExactCouple K) (r : ℕ) :
    pageB C r ≤ pageB C (r + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  show (C.i ^ (r + 1)) x = 0
  rw [pow_succ_apply_left, LinearMap.mem_ker.mp hx, map_zero]

lemma pageB_monotone (C : ExactCouple K) {r s : ℕ} (h : r ≤ s) :
    pageB C r ≤ pageB C s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (pageB_le_succ C _)

def pageMk (C : ExactCouple K) (r : ℕ) (e : pageZ C r) : pageE C r :=
  Submodule.Quotient.mk e

lemma pageMk_congr (C : ExactCouple K) (r : ℕ) {e₁ e₂ : pageZ C r} (h : e₁.1 = e₂.1) :
    pageMk C r e₁ = pageMk C r e₂ := by
  cases e₁; cases e₂; cases h; rfl

lemma pageMk_add (C : ExactCouple K) (r : ℕ) (e₁ e₂ : pageZ C r) :
    pageMk C r (e₁ + e₂) = pageMk C r e₁ + pageMk C r e₂ :=
  ((pageB C r).comap (pageZ C r).subtype).mkQ.map_add e₁ e₂

lemma pageMk_sub (C : ExactCouple K) (r : ℕ) (e₁ e₂ : pageZ C r) :
    pageMk C r (e₁ - e₂) = pageMk C r e₁ - pageMk C r e₂ :=
  ((pageB C r).comap (pageZ C r).subtype).mkQ.map_sub e₁ e₂

lemma pageMk_smul (C : ExactCouple K) (r : ℕ) (c : K) (e : pageZ C r) :
    pageMk C r (c • e) = c • pageMk C r e :=
  Submodule.Quotient.mk_smul _ c e

lemma pageMk_eq_zero_iff (C : ExactCouple K) (r : ℕ) (e : pageZ C r) :
    pageMk C r e = 0 ↔ e.1 ∈ pageB C r := by
  exact Submodule.Quotient.mk_eq_zero _

lemma pageMk_eq_iff (C : ExactCouple K) (r : ℕ) (e₁ e₂ : pageZ C r) :
    pageMk C r e₁ = pageMk C r e₂ ↔ e₁.1 - e₂.1 ∈ pageB C r := by
  rw [← sub_eq_zero, ← pageMk_sub, pageMk_eq_zero_iff]
  rfl

def mkJ (C : ExactCouple K) (r : ℕ) (x : C.D) : pageE C r :=
  pageMk C r ⟨C.j x, range_j_le_pageZ C r ⟨x, rfl⟩⟩

lemma mkJ_eq_of_pow_eq (C : ExactCouple K) (r : ℕ) {x₁ x₂ : C.D}
    (h : (C.i ^ r) x₁ = (C.i ^ r) x₂) : mkJ C r x₁ = mkJ C r x₂ := by
  rw [mkJ, mkJ, pageMk_eq_iff]
  refine ⟨x₁ - x₂, ?_, map_sub C.j x₁ x₂⟩
  show (C.i ^ r) (x₁ - x₂) = 0
  rw [map_sub, h, sub_self]

noncomputable def pageDiffLift (C : ExactCouple K) (r : ℕ) :
    pageZ C r →ₗ[K] pageE C r where
  toFun e := mkJ C r (Classical.choose e.2)
  map_add' e₁ e₂ := by
    have h1 := Classical.choose_spec e₁.2
    have h2 := Classical.choose_spec e₂.2
    have h12 := Classical.choose_spec (e₁ + e₂).2
    have hpow : (C.i ^ r) (Classical.choose (e₁ + e₂).2) =
        (C.i ^ r) (Classical.choose e₁.2 + Classical.choose e₂.2) := by
      rw [map_add, h1, h2, h12]
      exact map_add C.k e₁.1 e₂.1
    rw [mkJ_eq_of_pow_eq C r hpow, mkJ, mkJ, mkJ, ← pageMk_add]
    congr 1
    exact Subtype.ext (map_add C.j _ _)
  map_smul' c e := by
    have h1 := Classical.choose_spec e.2
    have hc := Classical.choose_spec (c • e).2
    have hpow : (C.i ^ r) (Classical.choose (c • e).2) =
        (C.i ^ r) (c • Classical.choose e.2) := by
      rw [map_smul, h1, hc]
      exact map_smul C.k c e.1
    rw [mkJ_eq_of_pow_eq C r hpow, RingHom.id_apply, mkJ, mkJ, ← pageMk_smul]
    congr 1
    exact Subtype.ext (map_smul C.j _ _)

noncomputable def pageDiff (C : ExactCouple K) (r : ℕ) :
    pageE C r →ₗ[K] pageE C r :=
  Submodule.liftQ ((pageB C r).comap (pageZ C r).subtype) (pageDiffLift C r) (by
    intro e he
    change e.1 ∈ pageB C r at he
    have hk : C.k e.1 = 0 :=
      LinearMap.mem_ker.mp (C.exact_jk.symm ▸ pageB_le_range_j C r he)
    have hpow : (C.i ^ r) (Classical.choose e.2) = (C.i ^ r) 0 := by
      rw [Classical.choose_spec e.2, hk, map_zero]
    rw [LinearMap.mem_ker]
    change mkJ C r (Classical.choose e.2) = 0
    rw [mkJ_eq_of_pow_eq C r hpow, mkJ, pageMk_eq_zero_iff]
    dsimp only
    rw [map_zero]
    exact Submodule.zero_mem _)

lemma isPageDiff_pageDiff (C : ExactCouple K) (r : ℕ) :
    IsPageDiff C r (pageDiff C r) := by
  intro e x hx
  change mkJ C r (Classical.choose e.2) = mkJ C r x
  exact mkJ_eq_of_pow_eq C r ((Classical.choose_spec e.2).trans hx.symm)

lemma pageDiff_pageMk (C : ExactCouple K) (r : ℕ) (e : pageZ C r) (x : C.D)
    (hx : (C.i ^ r) x = C.k e.1) :
    pageDiff C r (pageMk C r e) = mkJ C r x :=
  isPageDiff_pageDiff C r e x hx

lemma isPageDiff_unique {C : ExactCouple K} {r : ℕ}
    {d₁ d₂ : pageE C r →ₗ[K] pageE C r}
    (h₁ : IsPageDiff C r d₁) (h₂ : IsPageDiff C r d₂) : d₁ = d₂ := by
  ext q
  refine Submodule.Quotient.induction_on _ q (fun e => ?_)
  obtain ⟨x, hx⟩ := e.2
  rw [h₁ e x hx, h₂ e x hx]

lemma pageDiff_mk_eq_zero_iff (C : ExactCouple K) (r : ℕ) (e : pageZ C r) :
    pageDiff C r (pageMk C r e) = 0 ↔ e.1 ∈ pageZ C (r + 1) := by
  obtain ⟨x, hx⟩ := e.2
  rw [pageDiff_pageMk C r e x hx, mkJ, pageMk_eq_zero_iff]
  dsimp only
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hsub : x - y ∈ LinearMap.ker C.j := by
      rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
    rw [C.exact_ij] at hsub
    obtain ⟨z, hz⟩ := hsub
    refine ⟨z, ?_⟩
    rw [pow_succ_apply_right, hz, map_sub, LinearMap.mem_ker.mp hy, sub_zero, hx]
  · rintro ⟨z, hz⟩
    refine ⟨x - C.i z, ?_, ?_⟩
    · show (C.i ^ r) (x - C.i z) = 0
      rw [map_sub, hx, ← pow_succ_apply_right, hz, sub_self]
    · rw [map_sub, j_i, sub_zero]

lemma mem_range_pageDiff_iff (C : ExactCouple K) (r : ℕ) (e : pageZ C r) :
    pageMk C r e ∈ LinearMap.range (pageDiff C r) ↔ e.1 ∈ pageB C (r + 1) := by
  constructor
  · rintro ⟨q, hq⟩
    refine Submodule.Quotient.induction_on _ q (fun e₀ hq => ?_) hq
    obtain ⟨x, hx⟩ := e₀.2
    change pageDiff C r (pageMk C r e₀) = pageMk C r e at hq
    rw [pageDiff_pageMk C r e₀ x hx, mkJ] at hq
    have hdiff : C.j x - e.1 ∈ pageB C r := (pageMk_eq_iff C r _ _).mp hq
    have hker : x ∈ LinearMap.ker (C.i ^ (r + 1)) := by
      show (C.i ^ (r + 1)) x = 0
      rw [pow_succ_apply_left, hx, i_k]
    have hjx : C.j x ∈ pageB C (r + 1) := ⟨x, hker, rfl⟩
    have hsub := Submodule.sub_mem (pageB C (r + 1)) hjx (pageB_le_succ C r hdiff)
    simpa using hsub
  · rintro ⟨x, hx, hxe⟩
    have hik : (C.i ^ r) x ∈ LinearMap.ker C.i := by
      show C.i ((C.i ^ r) x) = 0
      rw [← pow_succ_apply_left]
      exact LinearMap.mem_ker.mp hx
    rw [C.exact_ki] at hik
    obtain ⟨e₀, he₀⟩ := hik
    have he₀Z : e₀ ∈ pageZ C r := ⟨x, he₀.symm⟩
    refine ⟨pageMk C r ⟨e₀, he₀Z⟩, ?_⟩
    rw [pageDiff_pageMk C r ⟨e₀, he₀Z⟩ x he₀.symm, mkJ]
    congr 1
    exact Subtype.ext hxe

lemma isPageDiff_zero_iff (C : ExactCouple K) (r : ℕ) :
    IsPageDiff C r 0 ↔ pageZ C (r + 1) = pageZ C r ∧ pageB C (r + 1) = pageB C r := by
  constructor
  · intro h0
    have hd : pageDiff C r = 0 := isPageDiff_unique (isPageDiff_pageDiff C r) h0
    constructor
    · apply le_antisymm (pageZ_succ_le C r)
      intro e he
      rw [← pageDiff_mk_eq_zero_iff C r ⟨e, he⟩, hd]
      rfl
    · apply le_antisymm _ (pageB_le_succ C r)
      intro e he
      have heZ : e ∈ pageZ C r := pageZ_succ_le C r (pageB_le_pageZ C (r + 1) he)
      have hrng := (mem_range_pageDiff_iff C r ⟨e, heZ⟩).mpr he
      rw [hd] at hrng
      obtain ⟨q, hq⟩ := hrng
      change (0 : pageE C r) = pageMk C r ⟨e, heZ⟩ at hq
      exact (pageMk_eq_zero_iff C r ⟨e, heZ⟩).mp hq.symm
  · rintro ⟨hZ, _⟩
    have hd : pageDiff C r = 0 := by
      ext q
      refine Submodule.Quotient.induction_on _ q (fun e => ?_)
      change pageDiff C r (pageMk C r e) = 0
      rw [pageDiff_mk_eq_zero_iff, hZ]
      exact e.2
    rw [← hd]
    exact isPageDiff_pageDiff C r

lemma pageZ_eq_of_ge {C : ExactCouple K} {R : ℕ}
    (hR : ∀ r, R ≤ r → IsPageDiff C r 0) {r : ℕ} (hr : R ≤ r) :
    pageZ C r = pageZ C R := by
  induction hr with
  | refl => rfl
  | step h ih =>
    have h0 := (isPageDiff_zero_iff C _).mp (hR _ h)
    exact h0.1.trans ih

lemma pageB_eq_of_ge {C : ExactCouple K} {R : ℕ}
    (hR : ∀ r, R ≤ r → IsPageDiff C r 0) {r : ℕ} (hr : R ≤ r) :
    pageB C r = pageB C R := by
  induction hr with
  | refl => rfl
  | step h ih =>
    have h0 := (isPageDiff_zero_iff C _).mp (hR _ h)
    exact h0.2.trans ih

end SpectralBasics

section BarDecomposition

variable {K : Type u} [Field K]

structure SubmoduleSplit {V : Type u} [AddCommGroup V] [Module K V]
    (T S : Submodule K V) where
  U : Submodule K V
  le_S : U ≤ S
  equiv : (T × U) ≃ₗ[K] S
  val_eq : ∀ t u, (equiv (t, u)).1 = t.1 + u.1

noncomputable def splitSubmodule {V : Type u} [AddCommGroup V] [Module K V]
    {T S : Submodule K V} (h : T ≤ S) : SubmoduleSplit T S := by
  let T' : Submodule K S := T.comap S.subtype
  let hEx := Submodule.exists_isCompl T'
  let U' : Submodule K S := Classical.choose hEx
  have hcompl : IsCompl T' U' := Classical.choose_spec hEx
  let U : Submodule K V := U'.map S.subtype
  have hUS : U ≤ S := by
    rintro _ ⟨u', _, rfl⟩
    exact u'.2
  let eT : T ≃ₗ[K] T' :=
    { toFun := fun t => ⟨⟨t.1, h t.2⟩, t.2⟩
      invFun := fun t' => ⟨t'.1.1, t'.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eU : U ≃ₗ[K] U' :=
    { toFun := fun u => ⟨⟨u.1, hUS u.2⟩, by
        rcases u.2 with ⟨u', hu', hu'eq⟩
        have : (⟨u.1, hUS u.2⟩ : S) = u' := Subtype.ext hu'eq.symm
        rwa [this]⟩
      invFun := fun u' => ⟨u'.1.1, ⟨u', u'.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact
    { U := U
      le_S := hUS
      equiv := (LinearEquiv.prodCongr eT eU).trans (Submodule.prodEquivOfIsCompl T' U' hcompl)
      val_eq := fun _ _ => rfl }

structure BarDecomp (C : ExactCouple K) (R : ℕ) where
  Hp : Type u
  Hm : Type u
  A : Fin R → Type u
  [instAddHp : AddCommGroup Hp]
  [instModHp : Module K Hp]
  [instAddHm : AddCommGroup Hm]
  [instModHm : Module K Hm]
  [instAddA : ∀ a, AddCommGroup (A a)]
  [instModA : ∀ a, Module K (A a)]
  equiv : (Hp × Hm × ∀ a : Fin R, A a × A a) ≃ₗ[K] C.E
  mem_range_j : ∀ x, equiv x ∈ LinearMap.range C.j ↔
    x.2.1 = 0 ∧ ∀ a, (x.2.2 a).1 = 0
  mem_pageZ : ∀ r x, equiv x ∈ pageZ C r ↔
    ∀ a : Fin R, a.val < r → (x.2.2 a).1 = 0
  mem_pageB : ∀ r x, equiv x ∈ pageB C r ↔
    x.1 = 0 ∧ x.2.1 = 0 ∧ (∀ a, (x.2.2 a).1 = 0) ∧
      (∀ a : Fin R, r ≤ a.val → (x.2.2 a).2 = 0)
  pageDiff_equiv : ∀ r x (hx : equiv x ∈ pageZ C r),
    pageDiff C r (pageMk C r ⟨equiv x, hx⟩) =
      pageMk C r
        ⟨equiv (0, 0, fun a => (0, if a.val = r then (x.2.2 a).1 else 0)),
          (mem_pageZ r _).mpr (fun _ _ => rfl)⟩

instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) : AddCommGroup B.Hp := B.instAddHp
instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) : Module K B.Hp := B.instModHp
instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) : AddCommGroup B.Hm := B.instAddHm
instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) : Module K B.Hm := B.instModHm
instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) (a : Fin R) :
    AddCommGroup (B.A a) := B.instAddA a
instance {C : ExactCouple K} {R : ℕ} (B : BarDecomp C R) (a : Fin R) :
    Module K (B.A a) := B.instModA a

noncomputable def buildBarDecomp (C : ExactCouple K) (R : ℕ)
    (hR : ∀ r, R ≤ r → IsPageDiff C r 0) : BarDecomp C R := by
  classical
  let sZ : ∀ a : Fin R, SubmoduleSplit (pageZ C (a.val + 1)) (pageZ C a.val) :=
    fun a => splitSubmodule (pageZ_succ_le C a.val)
  let Asub : Fin R → Submodule K C.E := fun a => (sZ a).U
  let sB : ∀ a : Fin R, SubmoduleSplit (pageB C a.val) (pageB C (a.val + 1)) :=
    fun a => splitSubmodule (pageB_le_succ C a.val)
  let Wsub : Fin R → Submodule K C.E := fun a => (sB a).U
  let dA : ∀ a : Fin R, Asub a →ₗ[K] pageE C a.val := fun a =>
    (pageDiff C a.val).comp
      (((pageB C a.val).comap (pageZ C a.val).subtype).mkQ.comp
        (Submodule.inclusion (sZ a).le_S))
  let qW : ∀ a : Fin R, Wsub a →ₗ[K] pageE C a.val := fun a =>
    ((pageB C a.val).comap (pageZ C a.val).subtype).mkQ.comp
      (Submodule.inclusion ((sB a).le_S.trans
        ((pageB_le_pageZ C (a.val + 1)).trans (pageZ_succ_le C a.val))))
  have hqW_inj : ∀ a : Fin R, Function.Injective (qW a) := by
    intro a w₁ w₂ hw
    have hsub : w₁.1 - w₂.1 ∈ pageB C a.val :=
      (pageMk_eq_iff C a.val _ _).mp hw
    have h1 : (sB a).equiv (⟨w₁.1 - w₂.1, hsub⟩, 0) = (sB a).equiv (0, w₁ - w₂) := by
      apply Subtype.ext
      rw [(sB a).val_eq, (sB a).val_eq]
      simp
    have h2 := (sB a).equiv.injective h1
    have h3 : (0 : Wsub a) = w₁ - w₂ := congrArg Prod.snd h2
    exact sub_eq_zero.mp h3.symm
  have hdA_inj : ∀ a : Fin R, Function.Injective (dA a) := by
    intro a x₁ x₂ hx
    have h0 : dA a (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hZ : (x₁ - x₂).1 ∈ pageZ C (a.val + 1) :=
      (pageDiff_mk_eq_zero_iff C a.val _).mp h0
    have h1 : (sZ a).equiv (⟨(x₁ - x₂).1, hZ⟩, 0) = (sZ a).equiv (0, x₁ - x₂) := by
      apply Subtype.ext
      rw [(sZ a).val_eq, (sZ a).val_eq]
      simp
    have h2 := (sZ a).equiv.injective h1
    have h3 : (0 : Asub a) = x₁ - x₂ := congrArg Prod.snd h2
    exact sub_eq_zero.mp h3.symm
  have hdA_mem_qW : ∀ (a : Fin R) (x : Asub a), dA a x ∈ LinearMap.range (qW a) := by
    intro a x
    let z : pageZ C a.val := ⟨x.1, (sZ a).le_S x.2⟩
    obtain ⟨y, hy⟩ := z.2
    have hdy : dA a x = mkJ C a.val y := pageDiff_pageMk C a.val z y hy
    have hjB : C.j y ∈ pageB C (a.val + 1) := by
      refine ⟨y, ?_, rfl⟩
      show (C.i ^ (a.val + 1)) y = 0
      rw [pow_succ_apply_left, hy, i_k]
    obtain ⟨⟨b, w⟩, hbw⟩ := (sB a).equiv.surjective ⟨C.j y, hjB⟩
    refine ⟨w, ?_⟩
    rw [hdy, mkJ]
    change pageMk C a.val ⟨w.1, _⟩ = pageMk C a.val ⟨C.j y, _⟩
    rw [pageMk_eq_iff]
    dsimp only
    have heq : C.j y = b.1 + w.1 := by
      have := congrArg Subtype.val hbw
      rw [(sB a).val_eq] at this
      exact this.symm
    rw [heq]
    have : w.1 - (b.1 + w.1) = -b.1 := by abel
    rw [this]
    exact Submodule.neg_mem _ b.2
  have hqW_mem_dA : ∀ (a : Fin R) (w : Wsub a), qW a w ∈ LinearMap.range (dA a) := by
    intro a w
    have hwZ : w.1 ∈ pageZ C a.val :=
      pageZ_succ_le C a.val (pageB_le_pageZ C (a.val + 1) ((sB a).le_S w.2))
    have hrng : pageMk C a.val ⟨w.1, hwZ⟩ ∈ LinearMap.range (pageDiff C a.val) :=
      (mem_range_pageDiff_iff C a.val ⟨w.1, hwZ⟩).mpr ((sB a).le_S w.2)
    obtain ⟨q, hq⟩ := hrng
    refine Submodule.Quotient.induction_on _ q (fun z hq => ?_) hq
    obtain ⟨⟨z₁, x⟩, hz⟩ := (sZ a).equiv.surjective z
    refine ⟨x, ?_⟩
    change pageDiff C a.val (pageMk C a.val ⟨x.1, (sZ a).le_S x.2⟩) = pageMk C a.val ⟨w.1, hwZ⟩
    change pageDiff C a.val (pageMk C a.val z) = pageMk C a.val ⟨w.1, hwZ⟩ at hq
    rw [← hq]
    have hz_eq : z = ⟨z₁.1, pageZ_succ_le C a.val z₁.2⟩ + ⟨x.1, (sZ a).le_S x.2⟩ := by
      apply Subtype.ext
      have := congrArg Subtype.val hz
      rw [(sZ a).val_eq] at this
      exact this.symm
    rw [hz_eq, pageMk_add, map_add]
    have hz1 : pageDiff C a.val
        (pageMk C a.val ⟨z₁.1, pageZ_succ_le C a.val z₁.2⟩) = 0 :=
      (pageDiff_mk_eq_zero_iff C a.val _).mpr z₁.2
    rw [hz1, zero_add]
  let θ : ∀ a : Fin R, Asub a ≃ₗ[K] Wsub a := fun a =>
    LinearEquiv.ofBijective
      { toFun := fun x => Classical.choose (hdA_mem_qW a x)
        map_add' := fun x y => by
          apply hqW_inj a
          have hxy := Classical.choose_spec (hdA_mem_qW a (x + y))
          have hx := Classical.choose_spec (hdA_mem_qW a x)
          have hy := Classical.choose_spec (hdA_mem_qW a y)
          rw [hxy, map_add (dA a), map_add (qW a), hx, hy]
        map_smul' := fun c x => by
          apply hqW_inj a
          have hcx := Classical.choose_spec (hdA_mem_qW a (c • x))
          have hx := Classical.choose_spec (hdA_mem_qW a x)
          rw [RingHom.id_apply, hcx, map_smul (dA a), map_smul (qW a), hx] }
      ⟨fun x y hxy => by
        apply hdA_inj a
        have hxy' : Classical.choose (hdA_mem_qW a x) = Classical.choose (hdA_mem_qW a y) := hxy
        have hx := Classical.choose_spec (hdA_mem_qW a x)
        have hy := Classical.choose_spec (hdA_mem_qW a y)
        rw [← hx, ← hy, hxy'],
       fun w => by
        obtain ⟨x, hx⟩ := hqW_mem_dA a w
        refine ⟨x, hqW_inj a ?_⟩
        exact (Classical.choose_spec (hdA_mem_qW a x)).trans hx⟩
  have hθ_diff : ∀ (a : Fin R) (x : Asub a),
      pageDiff C a.val (pageMk C a.val ⟨x.1, (sZ a).le_S x.2⟩) =
        pageMk C a.val ⟨(θ a x).1,
          pageZ_succ_le C a.val (pageB_le_pageZ C (a.val + 1) ((sB a).le_S (θ a x).2))⟩ :=
    fun a x => (Classical.choose_spec (hdA_mem_qW a x)).symm
  let sJ : SubmoduleSplit (pageB C R) (LinearMap.range C.j) :=
    splitSubmodule (pageB_le_range_j C R)
  let sZR : SubmoduleSplit (LinearMap.range C.j) (pageZ C R) :=
    splitSubmodule (range_j_le_pageZ C R)
  let HpSub : Submodule K C.E := sJ.U
  let HmSub : Submodule K C.E := sZR.U
  let f : (HpSub × HmSub × ∀ a : Fin R, Asub a × Asub a) →ₗ[K] C.E :=
    { toFun := fun x =>
        x.1.1 + x.2.1.1 + ∑ a : Fin R, ((x.2.2 a).1.1 + (θ a (x.2.2 a).2).1)
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, map_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul_of_tower,
          map_smul, RingHom.id_apply, Finset.smul_sum, smul_add] }
  have hBm_mem : ∀ (m : ℕ) (w : ∀ a : Fin R, Asub a),
      (∀ a : Fin R, m ≤ a.val → w a = 0) →
      (∑ a : Fin R, (θ a (w a)).1) ∈ pageB C m := by
    intro m w hw
    refine Submodule.sum_mem _ (fun a _ => ?_)
    by_cases h : a.val < m
    · exact pageB_monotone C h ((sB a).le_S (θ a (w a)).2)
    · rw [hw a (Nat.le_of_not_lt h), map_zero, Submodule.coe_zero]
      exact Submodule.zero_mem _
  have hBm_unique : ∀ (m : ℕ) (hm : m ≤ R) (w : ∀ a : Fin R, Asub a),
      (∀ a : Fin R, m ≤ a.val → w a = 0) →
      (∑ a : Fin R, (θ a (w a)).1) = 0 → ∀ a : Fin R, w a = 0 := by
    intro m hm
    induction m with
    | zero =>
      intro w hw _ a
      exact hw a (Nat.zero_le _)
    | succ m ih =>
      intro w hw hsum
      let a₀ : Fin R := ⟨m, hm⟩
      let w' : ∀ a : Fin R, Asub a := fun a => if a = a₀ then 0 else w a
      have hw' : ∀ a : Fin R, m ≤ a.val → w' a = 0 := by
        intro a ha
        dsimp only [w']
        by_cases h : a = a₀
        · simp [h]
        · rw [if_neg h]
          have hne : a.val ≠ m := fun heq => h (Fin.ext heq)
          exact hw a (by omega)
      have hsplit_sum : (∑ a : Fin R, (θ a (w a)).1) =
          (∑ a : Fin R, (θ a (w' a)).1) + (θ a₀ (w a₀)).1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have h0 : (θ a₀ (w' a₀)).1 = 0 := by simp [w']
        rw [h0, zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp [w', (Finset.mem_erase.mp ha).1]
      have hbmem : (∑ a : Fin R, (θ a (w' a)).1) ∈ pageB C m := hBm_mem m w' hw'
      have heq0 : (sB a₀).equiv (⟨_, hbmem⟩, θ a₀ (w a₀)) = (sB a₀).equiv (0, 0) := by
        apply Subtype.ext
        rw [(sB a₀).val_eq, (sB a₀).val_eq]
        simpa [← hsplit_sum] using hsum
      have hpair := (sB a₀).equiv.injective heq0
      have hwa0 : w a₀ = 0 := (θ a₀).injective (by simpa using congrArg Prod.snd hpair)
      have hsum' : (∑ a : Fin R, (θ a (w' a)).1) = 0 := by
        simpa using congrArg Subtype.val (congrArg Prod.fst hpair)
      have hw'_zero := ih (Nat.le_of_succ_le hm) w' hw' hsum'
      intro a
      by_cases h : a = a₀
      · subst h; exact hwa0
      · simpa [w', h] using hw'_zero a
  have hBm_surj : ∀ (m : ℕ) (hm : m ≤ R) (b : pageB C m),
      ∃ (w : ∀ a : Fin R, Asub a),
        (∀ a : Fin R, m ≤ a.val → w a = 0) ∧ (∑ a : Fin R, (θ a (w a)).1) = b.1 := by
    intro m hm
    induction m with
    | zero =>
      intro b
      refine ⟨0, fun _ _ => rfl, ?_⟩
      have hb0 : b.1 = 0 := by
        generalize hb : b.1 = y
        have hy : y ∈ pageB C 0 := hb ▸ b.2
        rw [pageB_zero] at hy
        exact (Submodule.mem_bot K).mp hy
      simp [hb0]
    | succ m ih =>
      intro b
      let a₀ : Fin R := ⟨m, hm⟩
      obtain ⟨⟨b', w₀⟩, hbw⟩ := (sB a₀).equiv.surjective b
      obtain ⟨w', hw', hsum'⟩ := ih (Nat.le_of_succ_le hm) b'
      let w : ∀ a : Fin R, Asub a := fun a => if h : a = a₀ then h ▸ (θ a₀).symm w₀ else w' a
      refine ⟨w, ?_, ?_⟩
      · intro a ha
        dsimp only [w]
        have hne : a ≠ a₀ := fun h => by
          have : a.val = m := congrArg Fin.val h
          omega
        rw [dif_neg hne]
        exact hw' a (by omega)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have ha0 : (θ a₀ (w a₀)).1 = w₀.1 := by
          dsimp only [w]
          rw [dif_pos rfl]
          simp
        have hrest : (∑ a ∈ Finset.univ.erase a₀, (θ a (w a)).1) =
            ∑ a : Fin R, (θ a (w' a)).1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have h0 : w' a₀ = 0 := hw' a₀ le_rfl
          rw [h0, map_zero, Submodule.coe_zero, zero_add]
          refine Finset.sum_congr rfl (fun a ha => ?_)
          dsimp only [w]
          rw [dif_neg (Finset.mem_erase.mp ha).1]
        rw [ha0, hrest, hsum', add_comm]
        have := congrArg Subtype.val hbw
        rw [(sB a₀).val_eq] at this
        exact this
  have hZm_unique : ∀ (m : ℕ) (hm : m ≤ R) (zR : pageZ C R) (u : ∀ a : Fin R, Asub a),
      (∀ a : Fin R, a.val < m → u a = 0) →
      zR.1 + (∑ a : Fin R, (u a).1) = 0 → zR = 0 ∧ ∀ a : Fin R, u a = 0 := by
    intro m hm
    have hdesc : ∀ (k : ℕ) (hk : k ≤ R),
        ∀ (zR : pageZ C R) (u : ∀ a : Fin R, Asub a),
          (∀ a : Fin R, a.val < R - k → u a = 0) →
          zR.1 + (∑ a : Fin R, (u a).1) = 0 → zR = 0 ∧ ∀ a : Fin R, u a = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ zR u hu hsum
        have hu0 : ∀ a : Fin R, u a = 0 := fun a => hu a (by omega)
        simp only [hu0, Submodule.coe_zero, Finset.sum_const_zero, add_zero] at hsum
        exact ⟨Subtype.ext hsum, hu0⟩
      | succ k ih =>
        intro hk zR u hu hsum
        let a₀ : Fin R := ⟨R - (k + 1), by omega⟩
        let u' : ∀ a : Fin R, Asub a := fun a => if a = a₀ then 0 else u a
        have hu' : ∀ a : Fin R, a.val < R - k → u' a = 0 := by
          intro a ha
          dsimp only [u']
          by_cases h : a = a₀
          · simp [h]
          · rw [if_neg h]
            have hne : a.val ≠ R - (k + 1) := fun heq => h (Fin.ext heq)
            exact hu a (by omega)
        have hzmem : zR.1 + (∑ a : Fin R, (u' a).1) ∈ pageZ C (a₀.val + 1) := by
          refine Submodule.add_mem _ (pageZ_antitone C (by omega) zR.2) ?_
          refine Submodule.sum_mem _ (fun a _ => ?_)
          by_cases h : a₀.val + 1 ≤ a.val
          · exact pageZ_antitone C h ((sZ a).le_S (u' a).2)
          · have ha0val : a₀.val = R - (k + 1) := rfl
            rw [hu' a (by omega), Submodule.coe_zero]
            exact Submodule.zero_mem _
        have hsplit : zR.1 + (∑ a : Fin R, (u a).1) =
            (zR.1 + ∑ a : Fin R, (u' a).1) + (u a₀).1 := by
          rw [add_assoc]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have h0 : (u' a₀).1 = 0 := by simp [u']
          rw [h0, zero_add, add_comm]
          congr 1
          refine Finset.sum_congr rfl (fun a ha => ?_)
          simp [u', (Finset.mem_erase.mp ha).1]
        have heq0 : (sZ a₀).equiv (⟨_, hzmem⟩, u a₀) = (sZ a₀).equiv (0, 0) := by
          apply Subtype.ext
          rw [(sZ a₀).val_eq, (sZ a₀).val_eq]
          simpa [← hsplit] using hsum
        have hpair := (sZ a₀).equiv.injective heq0
        have hua0 : u a₀ = 0 := by simpa using congrArg Prod.snd hpair
        have hsum' : zR.1 + (∑ a : Fin R, (u' a).1) = 0 := by
          simpa using congrArg Subtype.val (congrArg Prod.fst hpair)
        obtain ⟨hz0, hu'0⟩ := ih (by omega) zR u' hu' hsum'
        refine ⟨hz0, fun a => ?_⟩
        by_cases h : a = a₀
        · subst h; exact hua0
        · simpa [u', h] using hu'0 a
    simpa [Nat.sub_sub_self hm] using hdesc (R - m) (Nat.sub_le R m)
  have hZm_surj : ∀ (m : ℕ) (hm : m ≤ R) (z : pageZ C m),
      ∃ (zR : pageZ C R) (u : ∀ a : Fin R, Asub a),
        (∀ a : Fin R, a.val < m → u a = 0) ∧ zR.1 + (∑ a : Fin R, (u a).1) = z.1 := by
    intro m hm
    have hdesc : ∀ (k : ℕ) (hk : k ≤ R) (z : pageZ C (R - k)),
        ∃ (zR : pageZ C R) (u : ∀ a : Fin R, Asub a),
          (∀ a : Fin R, a.val < R - k → u a = 0) ∧ zR.1 + (∑ a : Fin R, (u a).1) = z.1 := by
      intro k
      induction k with
      | zero =>
        intro _ z
        have hz : z.1 ∈ pageZ C R := by
          have h := z.2
          simp only [Nat.sub_zero] at h
          exact h
        exact ⟨⟨z.1, hz⟩, 0, fun _ _ => rfl, by simp⟩
      | succ k ih =>
        intro hk z
        let a₀ : Fin R := ⟨R - (k + 1), by omega⟩
        obtain ⟨⟨z₁, u₀⟩, hz₁⟩ := (sZ a₀).equiv.surjective ⟨z.1, z.2⟩
        have hz1_mem : z₁.1 ∈ pageZ C (R - k) := by
          have : a₀.val + 1 = R - k := by dsimp [a₀]; omega
          rw [← this]; exact z₁.2
        obtain ⟨zR, u', hu', hsum'⟩ := ih (by omega) ⟨z₁.1, hz1_mem⟩
        let u : ∀ a : Fin R, Asub a := fun a => if h : a = a₀ then h ▸ u₀ else u' a
        refine ⟨zR, u, ?_, ?_⟩
        · intro a ha
          dsimp only [u]
          have hne : a ≠ a₀ := fun h => by
            have : a.val = R - (k + 1) := congrArg Fin.val h
            omega
          rw [dif_neg hne]
          exact hu' a (by omega)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have ha0 : (u a₀).1 = u₀.1 := by
            dsimp only [u]
            rw [dif_pos rfl]
          have hrest : (∑ a ∈ Finset.univ.erase a₀, (u a).1) = ∑ a : Fin R, (u' a).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
            have h0 : u' a₀ = 0 := hu' a₀ (by dsimp [a₀]; omega)
            rw [h0, Submodule.coe_zero, zero_add]
            refine Finset.sum_congr rfl (fun a ha => ?_)
            dsimp only [u]
            rw [dif_neg (Finset.mem_erase.mp ha).1]
          rw [ha0, hrest]
          have hsum_eq : zR.1 + (u₀.1 + ∑ a : Fin R, (u' a).1) =
              (zR.1 + ∑ a : Fin R, (u' a).1) + u₀.1 := by abel
          rw [hsum_eq, hsum']
          have := congrArg Subtype.val hz₁
          rw [(sZ a₀).val_eq] at this
          exact this
    simpa [Nat.sub_sub_self hm] using hdesc (R - m) (Nat.sub_le R m)
  have hf_split : ∀ (x : HpSub × HmSub × ∀ a : Fin R, Asub a × Asub a),
      f x = (x.1.1 + x.2.1.1 + ∑ a : Fin R, (θ a (x.2.2 a).2).1) +
        ∑ a : Fin R, (x.2.2 a).1.1 := by
    intro x
    change x.1.1 + x.2.1.1 + ∑ a : Fin R, ((x.2.2 a).1.1 + (θ a (x.2.2 a).2).1) = _
    rw [Finset.sum_add_distrib]
    abel
  have hf_zR_mem : ∀ (x : HpSub × HmSub × ∀ a : Fin R, Asub a × Asub a),
      x.1.1 + x.2.1.1 + (∑ a : Fin R, (θ a (x.2.2 a).2).1) ∈ pageZ C R := by
    intro x
    have hb : (∑ a : Fin R, (θ a (x.2.2 a).2).1) ∈ pageB C R :=
      hBm_mem R (fun a => (x.2.2 a).2) (fun a ha => False.elim (Nat.not_lt.mpr ha a.2))
    have hj : x.1.1 + (∑ a : Fin R, (θ a (x.2.2 a).2).1) ∈ LinearMap.range C.j :=
      Submodule.add_mem _ (sJ.le_S x.1.2) (pageB_le_range_j C R hb)
    have hzr : x.1.1 + x.2.1.1 + (∑ a : Fin R, (θ a (x.2.2 a).2).1) =
        (x.1.1 + ∑ a : Fin R, (θ a (x.2.2 a).2).1) + x.2.1.1 := by abel
    rw [hzr]
    exact Submodule.add_mem _ (range_j_le_pageZ C R hj) (sZR.le_S x.2.1.2)
  have hf_zR_zero : ∀ (hp : HpSub) (hm : HmSub) (w : ∀ a : Fin R, Asub a),
      hp.1 + hm.1 + (∑ a : Fin R, (θ a (w a)).1) = 0 →
      hp = 0 ∧ hm = 0 ∧ ∀ a : Fin R, w a = 0 := by
    intro hp hm w hsum
    have hb : (∑ a : Fin R, (θ a (w a)).1) ∈ pageB C R :=
      hBm_mem R w (fun a ha => False.elim (Nat.not_lt.mpr ha a.2))
    have hj : (∑ a : Fin R, (θ a (w a)).1) + hp.1 ∈ LinearMap.range C.j :=
      Submodule.add_mem _ (pageB_le_range_j C R hb) (sJ.le_S hp.2)
    have heqZR : sZR.equiv (⟨_, hj⟩, hm) = sZR.equiv (0, 0) := by
      apply Subtype.ext
      rw [sZR.val_eq, sZR.val_eq]
      simp only [Submodule.coe_zero, add_zero]
      have : (∑ a : Fin R, (θ a (w a)).1) + hp.1 + hm.1 =
          hp.1 + hm.1 + ∑ a : Fin R, (θ a (w a)).1 := by abel
      rw [this, hsum]
    have hpZR := sZR.equiv.injective heqZR
    have hhm0 : hm = 0 := by simpa using congrArg Prod.snd hpZR
    have hj0 : (∑ a : Fin R, (θ a (w a)).1) + hp.1 = 0 := by
      simpa using congrArg Subtype.val (congrArg Prod.fst hpZR)
    have heqJ : sJ.equiv (⟨_, hb⟩, hp) = sJ.equiv (0, 0) := by
      apply Subtype.ext
      rw [sJ.val_eq, sJ.val_eq]
      simpa using hj0
    have hpJ := sJ.equiv.injective heqJ
    have hhp0 : hp = 0 := by simpa using congrArg Prod.snd hpJ
    have hb0 : (∑ a : Fin R, (θ a (w a)).1) = 0 := by
      simpa using congrArg Subtype.val (congrArg Prod.fst hpJ)
    exact ⟨hhp0, hhm0, hBm_unique R le_rfl w (fun a ha => False.elim (Nat.not_lt.mpr ha a.2)) hb0⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [hf_split] at h0
    obtain ⟨hz0, hu0⟩ := hZm_unique 0 (Nat.zero_le R) ⟨_, hf_zR_mem (x - y)⟩
      (fun a => ((x - y).2.2 a).1) (fun _ ha => False.elim (Nat.not_lt_zero _ ha)) h0
    obtain ⟨hhp, hhm, hw0⟩ := hf_zR_zero (x - y).1 (x - y).2.1 (fun a => ((x - y).2.2 a).2)
      (congrArg Subtype.val hz0)
    have hsub : x - y = 0 := by
      apply Prod.ext hhp
      apply Prod.ext hhm
      funext a
      exact Prod.ext (hu0 a) (hw0 a)
    exact sub_eq_zero.mp hsub
  have hf_surj : Function.Surjective f := by
    intro e
    have heZ0 : e ∈ pageZ C 0 := by rw [pageZ_zero]; trivial
    obtain ⟨zR, u, _, hsumZ⟩ := hZm_surj 0 (Nat.zero_le R) ⟨e, heZ0⟩
    obtain ⟨⟨jval, hm⟩, hjhm⟩ := sZR.equiv.surjective zR
    obtain ⟨⟨bval, hp⟩, hbhp⟩ := sJ.equiv.surjective jval
    obtain ⟨w, _, hsumB⟩ := hBm_surj R le_rfl bval
    refine ⟨(hp, hm, fun a => (u a, w a)), ?_⟩
    rw [hf_split]
    have h1 : hp.1 + hm.1 + (∑ a : Fin R, (θ a (w a)).1) = zR.1 := by
      have hj1 := congrArg Subtype.val hbhp
      rw [sJ.val_eq] at hj1
      have hz1 := congrArg Subtype.val hjhm
      rw [sZR.val_eq] at hz1
      rw [hsumB, ← hz1, ← hj1]
      abel
    rw [h1, hsumZ]
  let feq : (HpSub × HmSub × ∀ a : Fin R, Asub a × Asub a) ≃ₗ[K] C.E :=
    LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmem_j : ∀ x, feq x ∈ LinearMap.range C.j ↔
      x.2.1 = 0 ∧ ∀ a, (x.2.2 a).1 = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨bval, hp⟩, hbhp⟩ := sJ.equiv.surjective ⟨feq x, hx⟩
      obtain ⟨w, _, hsumB⟩ := hBm_surj R le_rfl bval
      have hfx : feq (hp, 0, fun a => (0, w a)) = feq x := by
        change f (hp, 0, fun a => (0, w a)) = feq x
        rw [hf_split]
        simp only [Submodule.coe_zero, add_zero, Finset.sum_const_zero, hsumB]
        have := congrArg Subtype.val hbhp
        rw [sJ.val_eq] at this
        rw [add_comm, this]
      have hxeq := feq.injective hfx
      rw [← hxeq]
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨hhm, hu⟩
      change f x ∈ LinearMap.range C.j
      rw [hf_split]
      have hu0 : (∑ a : Fin R, (x.2.2 a).1.1) = 0 := by simp [hu]
      rw [hu0, add_zero, hhm, Submodule.coe_zero, add_zero]
      have hb : (∑ a : Fin R, (θ a (x.2.2 a).2).1) ∈ pageB C R :=
        hBm_mem R (fun a => (x.2.2 a).2) (fun a ha => False.elim (Nat.not_lt.mpr ha a.2))
      exact Submodule.add_mem _ (sJ.le_S x.1.2) (pageB_le_range_j C R hb)
  have hmem_Z : ∀ r x, feq x ∈ pageZ C r ↔
      ∀ a : Fin R, a.val < r → (x.2.2 a).1 = 0 := by
    intro r x
    by_cases hr : r ≤ R
    · constructor
      · intro hx
        obtain ⟨zR, u, hu, hsumZ⟩ := hZm_surj r hr ⟨feq x, hx⟩
        obtain ⟨⟨jval, hm⟩, hjhm⟩ := sZR.equiv.surjective zR
        obtain ⟨⟨bval, hp⟩, hbhp⟩ := sJ.equiv.surjective jval
        obtain ⟨w, _, hsumB⟩ := hBm_surj R le_rfl bval
        have hfx : feq (hp, hm, fun a => (u a, w a)) = feq x := by
          change f (hp, hm, fun a => (u a, w a)) = feq x
          rw [hf_split]
          have h1 : hp.1 + hm.1 + (∑ a : Fin R, (θ a (w a)).1) = zR.1 := by
            have hj1 := congrArg Subtype.val hbhp
            rw [sJ.val_eq] at hj1
            have hz1 := congrArg Subtype.val hjhm
            rw [sZR.val_eq] at hz1
            rw [hsumB, ← hz1, ← hj1]
            abel
          rw [h1, hsumZ]
        have hxeq := feq.injective hfx
        rw [← hxeq]
        exact hu
      · intro hu
        change f x ∈ pageZ C r
        rw [hf_split]
        refine Submodule.add_mem _ (pageZ_antitone C hr (hf_zR_mem x)) ?_
        refine Submodule.sum_mem _ (fun a _ => ?_)
        by_cases h : a.val < r
        · rw [hu a h, Submodule.coe_zero]; exact Submodule.zero_mem _
        · exact pageZ_antitone C (Nat.le_of_not_lt h) ((sZ a).le_S (x.2.2 a).1.2)
    · have hge : R ≤ r := Nat.le_of_not_le hr
      rw [pageZ_eq_of_ge hR hge]
      constructor
      · intro hx
        obtain ⟨⟨jval, hm⟩, hjhm⟩ := sZR.equiv.surjective ⟨feq x, hx⟩
        obtain ⟨⟨bval, hp⟩, hbhp⟩ := sJ.equiv.surjective jval
        obtain ⟨w, _, hsumB⟩ := hBm_surj R le_rfl bval
        have hfx : feq (hp, hm, fun a => (0, w a)) = feq x := by
          change f (hp, hm, fun a => (0, w a)) = feq x
          rw [hf_split]
          simp only [Submodule.coe_zero, Finset.sum_const_zero, add_zero, hsumB]
          have hj1 := congrArg Subtype.val hbhp
          rw [sJ.val_eq] at hj1
          have hz1 : jval.1 + hm.1 = feq x := by
            have := congrArg Subtype.val hjhm
            rw [sZR.val_eq] at this
            exact this
          rw [← hz1, ← hj1]
          abel
        have hxeq := feq.injective hfx
        rw [← hxeq]
        intro _ _; rfl
      · intro hu
        change f x ∈ pageZ C R
        rw [hf_split]
        have hu0 : (∑ a : Fin R, (x.2.2 a).1.1) = 0 := by
          refine Finset.sum_eq_zero (fun a _ => ?_)
          rw [hu a (Nat.lt_of_lt_of_le a.2 hge), Submodule.coe_zero]
        rw [hu0, add_zero]
        exact hf_zR_mem x
  have hmem_B : ∀ r x, feq x ∈ pageB C r ↔
      x.1 = 0 ∧ x.2.1 = 0 ∧ (∀ a, (x.2.2 a).1 = 0) ∧
        (∀ a : Fin R, r ≤ a.val → (x.2.2 a).2 = 0) := by
    intro r x
    by_cases hr : r ≤ R
    · constructor
      · intro hx
        obtain ⟨w, hw, hsumB⟩ := hBm_surj r hr ⟨feq x, hx⟩
        have hfx : feq (0, 0, fun a => (0, w a)) = feq x := by
          change f (0, 0, fun a => (0, w a)) = feq x
          rw [hf_split]
          simp [hsumB]
        have hxeq := feq.injective hfx
        rw [← hxeq]
        exact ⟨rfl, rfl, fun _ => rfl, hw⟩
      · rintro ⟨hhp, hhm, hu, hw⟩
        change f x ∈ pageB C r
        rw [hf_split]
        have hu0 : (∑ a : Fin R, (x.2.2 a).1.1) = 0 := by simp [hu]
        rw [hhp, hhm, hu0]
        simpa using hBm_mem r (fun a => (x.2.2 a).2) hw
    · have hge : R ≤ r := Nat.le_of_not_le hr
      rw [pageB_eq_of_ge hR hge]
      constructor
      · intro hx
        obtain ⟨w, _, hsumB⟩ := hBm_surj R le_rfl ⟨feq x, hx⟩
        have hfx : feq (0, 0, fun a => (0, w a)) = feq x := by
          change f (0, 0, fun a => (0, w a)) = feq x
          rw [hf_split]
          simp [hsumB]
        have hxeq := feq.injective hfx
        rw [← hxeq]
        exact ⟨rfl, rfl, fun _ => rfl, fun a ha => False.elim (by omega)⟩
      · rintro ⟨hhp, hhm, hu, _⟩
        change f x ∈ pageB C R
        rw [hf_split]
        have hu0 : (∑ a : Fin R, (x.2.2 a).1.1) = 0 := by simp [hu]
        rw [hhp, hhm, hu0]
        simpa using hBm_mem R (fun a => (x.2.2 a).2)
          (fun a ha => False.elim (Nat.not_lt.mpr ha a.2))
  have hdiff : ∀ r x (hx : feq x ∈ pageZ C r),
      pageDiff C r (pageMk C r ⟨feq x, hx⟩) =
        pageMk C r
          ⟨feq (0, 0, fun a => (0, if a.val = r then (x.2.2 a).1 else 0)),
            (hmem_Z r _).mpr (fun _ _ => rfl)⟩ := by
    intro r x hx
    by_cases hr : r < R
    · have hu := (hmem_Z r x).mp hx
      let rFin : Fin R := ⟨r, hr⟩
      have hterm_zR : x.1.1 + x.2.1.1 + (∑ a : Fin R, (θ a (x.2.2 a).2).1) ∈
          pageZ C (r + 1) :=
        pageZ_antitone C hr (hf_zR_mem x)
      have hrest : (∑ a ∈ Finset.univ.erase rFin, (x.2.2 a).1.1) ∈ pageZ C (r + 1) := by
        refine Submodule.sum_mem _ (fun a ha => ?_)
        have hne : a.val ≠ r := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
        by_cases hlt : a.val < r
        · rw [hu a hlt, Submodule.coe_zero]; exact Submodule.zero_mem _
        · exact pageZ_antitone C (by omega) ((sZ a).le_S (x.2.2 a).1.2)
      have hx_split : (⟨feq x, hx⟩ : pageZ C r) =
          ⟨(x.1.1 + x.2.1.1 + ∑ a : Fin R, (θ a (x.2.2 a).2).1) +
            ∑ a ∈ Finset.univ.erase rFin, (x.2.2 a).1.1,
            pageZ_succ_le C r (Submodule.add_mem _ hterm_zR hrest)⟩ +
          ⟨(x.2.2 rFin).1.1, (sZ rFin).le_S (x.2.2 rFin).1.2⟩ := by
        apply Subtype.ext
        change f x = ((x.1.1 + x.2.1.1 + ∑ a : Fin R, (θ a (x.2.2 a).2).1) +
          ∑ a ∈ Finset.univ.erase rFin, (x.2.2 a).1.1) + (x.2.2 rFin).1.1
        rw [hf_split]
        conv_lhs => arg 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
        abel
      rw [hx_split, pageMk_add, map_add]
      have hz0 : pageDiff C r (pageMk C r
          ⟨(x.1.1 + x.2.1.1 + ∑ a : Fin R, (θ a (x.2.2 a).2).1) +
            ∑ a ∈ Finset.univ.erase rFin, (x.2.2 a).1.1,
            pageZ_succ_le C r (Submodule.add_mem _ hterm_zR hrest)⟩) = 0 :=
        (pageDiff_mk_eq_zero_iff C r _).mpr (Submodule.add_mem _ hterm_zR hrest)
      rw [hz0, zero_add, hθ_diff rFin (x.2.2 rFin).1]
      congr 1
      apply Subtype.ext
      change (θ rFin (x.2.2 rFin).1).1 =
        f (0, 0, fun a => (0, if a.val = r then (x.2.2 a).1 else 0))
      rw [hf_split]
      simp only [Submodule.coe_zero, add_zero, Finset.sum_const_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
      have h0 : ∑ a ∈ Finset.univ.erase rFin,
          (θ a (if a.val = r then (x.2.2 a).1 else 0)).1 = 0 := by
        refine Finset.sum_eq_zero (fun a ha => ?_)
        have hne : a.val ≠ r := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
        simp [hne]
      rw [h0, add_zero]
      simp [rFin]
    · have hge : R ≤ r := Nat.le_of_not_lt hr
      have hd0 : pageDiff C r = 0 :=
        isPageDiff_unique (isPageDiff_pageDiff C r) (hR r hge)
      rw [hd0]
      change (0 : pageE C r) = _
      symm
      rw [pageMk_eq_zero_iff]
      dsimp only
      have hzero : (0, 0, fun a : Fin R => (0, if a.val = r then (x.2.2 a).1 else 0)) =
          (0 : HpSub × HmSub × ∀ a : Fin R, Asub a × Asub a) := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext a
        have hne : a.val ≠ r := by omega
        simp [hne]
      rw [hzero, map_zero]
      exact Submodule.zero_mem _
  exact
    { Hp := HpSub
      Hm := HmSub
      A := fun a => Asub a
      equiv := feq
      mem_range_j := hmem_j
      mem_pageZ := hmem_Z
      mem_pageB := hmem_B
      pageDiff_equiv := hdiff }

end BarDecomposition

section ExactCoupleOfBar

variable {K : Type u} [Field K]

abbrev BarD (H : Type u) {R : ℕ} (A : Fin R → Type u) : Type u :=
  (ℕ → H) × (∀ a : Fin R, Fin (a.val + 1) → A a)

def barI (H : Type u) [AddCommGroup H] [Module K H]
    {R : ℕ} (A : Fin R → Type u) [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)] :
    BarD H A →ₗ[K] BarD H A where
  toFun fg :=
    (fun n => match n with | 0 => 0 | m + 1 => fg.1 m,
     fun a m => if h : 0 < m.val then fg.2 a ⟨m.val - 1, by omega⟩ else 0)
  map_add' x y := by
    apply Prod.ext
    · funext n; cases n <;> simp
    · funext a m
      change (if h : 0 < m.val then (x + y).2 a ⟨m.val - 1, by omega⟩ else 0) =
        (if h : 0 < m.val then x.2 a ⟨m.val - 1, by omega⟩ else 0) +
        (if h : 0 < m.val then y.2 a ⟨m.val - 1, by omega⟩ else 0)
      by_cases h : 0 < m.val
      · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c x := by
    apply Prod.ext
    · funext n; cases n <;> simp
    · funext a m
      change (if h : 0 < m.val then (c • x).2 a ⟨m.val - 1, by omega⟩ else 0) =
        c • (if h : 0 < m.val then x.2 a ⟨m.val - 1, by omega⟩ else 0)
      by_cases h : 0 < m.val
      · rw [dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h, dif_neg h, smul_zero]

lemma barI_pow_apply {H : Type u} [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (r : ℕ) (fg : BarD H A) :
    ((barI (K := K) H A ^ r) fg).1 = (fun n => if r ≤ n then fg.1 (n - r) else 0) ∧
    ((barI (K := K) H A ^ r) fg).2 =
      (fun a m => if h : r ≤ m.val then fg.2 a ⟨m.val - r, by omega⟩ else 0) := by
  induction r with
  | zero =>
    constructor
    · funext n; simp
    · funext a m; simp
  | succ r ih =>
    constructor
    · funext n
      rw [pow_succ_apply_left]
      change (match n with | 0 => 0 | m + 1 => ((barI (K := K) H A ^ r) fg).1 m) = _
      rw [ih.1]
      cases n with
      | zero => simp
      | succ m =>
        dsimp only
        by_cases h : r ≤ m
        · have h1 : r + 1 ≤ m + 1 := Nat.succ_le_succ h
          simp [h, h1]
        · have h1 : ¬ (r + 1 ≤ m + 1) := by omega
          simp [h, h1]
    · funext a m
      rw [pow_succ_apply_left]
      change (if h : 0 < m.val then ((barI (K := K) H A ^ r) fg).2 a ⟨m.val - 1, by omega⟩
        else 0) = _
      rw [ih.2]
      by_cases h0 : 0 < m.val
      · rw [dif_pos h0]
        dsimp only
        by_cases hr : r ≤ m.val - 1
        · have h1 : r + 1 ≤ m.val := by omega
          rw [dif_pos hr, dif_pos h1]
          apply congrArg (fg.2 a)
          apply Fin.ext
          dsimp
          omega
        · have h1 : ¬ (r + 1 ≤ m.val) := by omega
          rw [dif_neg hr, dif_neg h1]
      · have h1 : ¬ (r + 1 ≤ m.val) := by omega
        rw [dif_neg h0, dif_neg h1]

def barJ {E H : Type u} [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) :
    BarD H A →ₗ[K] E where
  toFun fg := e (fg.1 0, fun a => (0, fg.2 a ⟨0, Nat.zero_lt_succ _⟩))
  map_add' x y := by
    rw [← map_add]
    congr 1
    refine Prod.ext rfl ?_
    funext a
    simp
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine Prod.ext rfl ?_
    funext a
    simp

def barK {E H : Type u} [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) :
    E →ₗ[K] BarD H A where
  toFun x :=
    (0, fun a m => if m.val = a.val then ((e.symm x).2 a).1 else 0)
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext a m
      dsimp only
      simp only [map_add, Prod.snd_add, Pi.add_apply, Prod.fst_add]
      split_ifs <;> simp
  map_smul' c x := by
    apply Prod.ext
    · simp
    · funext a m
      dsimp only
      simp only [map_smul, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, RingHom.id_apply]
      split_ifs <;> simp

def exactCoupleOfBar {E H : Type u} [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) : ExactCouple K where
  D := BarD H A
  E := E
  i := barI H A
  j := barJ e
  k := barK e
  exact_ij := by
    ext ⟨f, g⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, barJ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h
      have h0 : (f 0, fun a => ((0 : A a), g a ⟨0, Nat.zero_lt_succ _⟩)) = 0 :=
        e.injective (by simpa using h)
      have hf0 : f 0 = 0 := congrArg Prod.fst h0
      have hg0 : ∀ a, g a ⟨0, Nat.zero_lt_succ _⟩ = 0 := fun a =>
        congrArg Prod.snd (congrFun (congrArg Prod.snd h0) a)
      refine ⟨(fun n => f (n + 1),
        fun a m => if hm : m.val + 1 < a.val + 1 then g a ⟨m.val + 1, hm⟩ else 0), ?_⟩
      apply Prod.ext
      · funext n
        cases n with
        | zero => exact hf0.symm
        | succ m => rfl
      · funext a m
        change (if h : 0 < m.val then
          (if hm : m.val - 1 + 1 < a.val + 1 then g a ⟨m.val - 1 + 1, hm⟩ else 0) else 0) = g a m
        by_cases hpos : 0 < m.val
        · have hm : m.val - 1 + 1 < a.val + 1 := by have := m.isLt; omega
          rw [dif_pos hpos, dif_pos hm]
          congr 1
          apply Fin.ext
          dsimp
          omega
        · rw [dif_neg hpos]
          have hm0 : m = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
          rw [hm0, hg0 a]
    · rintro ⟨⟨f', g'⟩, h⟩
      have hf0 : f 0 = 0 := (congrFun (congrArg Prod.fst h) 0).symm
      have hg0 : ∀ a, g a ⟨0, Nat.zero_lt_succ _⟩ = 0 := fun a =>
        (congrFun (congrFun (congrArg Prod.snd h) a) ⟨0, Nat.zero_lt_succ _⟩).symm
      have hpair : (f 0, fun a => ((0 : A a), g a ⟨0, Nat.zero_lt_succ _⟩)) = 0 := by
        refine Prod.ext hf0 ?_
        funext a
        exact Prod.ext rfl (hg0 a)
      rw [hpair, map_zero]
  exact_jk := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, barK, barJ, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h
      have h1 : ∀ a, ((e.symm x).2 a).1 = 0 := fun a => by
        have := congrFun (congrFun (congrArg Prod.snd h) a) ⟨a.val, Nat.lt_succ_self _⟩
        simpa using this
      refine ⟨(fun _ => (e.symm x).1, fun a _ => ((e.symm x).2 a).2), ?_⟩
      have heq : ((e.symm x).1, fun a => ((0 : A a), ((e.symm x).2 a).2)) = e.symm x := by
        refine Prod.ext rfl ?_
        funext a
        exact Prod.ext (h1 a).symm rfl
      rw [heq, e.apply_symm_apply]
    · rintro ⟨⟨f, g⟩, rfl⟩
      refine Prod.ext rfl ?_
      funext a m
      simp
  exact_ki := by
    ext ⟨f, g⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, barI, barK, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h
      have hf : f = 0 := by
        funext m
        exact congrFun (congrArg Prod.fst h) (m + 1)
      have hg : ∀ (a : Fin R) (m : Fin (a.val + 1)), m.val < a.val → g a m = 0 := by
        intro a m hm
        have := congrFun (congrFun (congrArg Prod.snd h) a) ⟨m.val + 1, by omega⟩
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at this
        exact this
      refine ⟨e (0, fun a => (g a ⟨a.val, Nat.lt_succ_self _⟩, 0)), ?_⟩
      refine Prod.ext hf.symm ?_
      funext a m
      simp only [LinearEquiv.symm_apply_apply]
      by_cases hma : m.val = a.val
      · rw [if_pos hma]
        congr 1
        exact Fin.ext hma.symm
      · rw [if_neg hma]
        exact (hg a m (by have := m.isLt; omega)).symm
    · rintro ⟨x, h⟩
      have hf : f = 0 := (congrArg Prod.fst h).symm
      have hg : ∀ a m, g a m = if m.val = a.val then ((e.symm x).2 a).1 else 0 := fun a m =>
        (congrFun (congrFun (congrArg Prod.snd h) a) m).symm
      apply Prod.ext
      · funext n; cases n <;> simp [hf]
      · funext a m
        dsimp only
        by_cases hpos : 0 < m.val
        · rw [dif_pos hpos, hg]
          have hne : m.val - 1 ≠ a.val := by have := m.isLt; omega
          rw [if_neg hne]
          rfl
        · rw [dif_neg hpos]
          rfl

lemma mem_pageZ_exactCoupleOfBar {E H : Type u} [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) (r : ℕ) (x : E) :
    x ∈ pageZ (exactCoupleOfBar e) r ↔
      ∀ a : Fin R, a.val < r → ((e.symm x).2 a).1 = 0 := by
  constructor
  · rintro ⟨fg, hfg⟩ a ha
    have h2 := (barI_pow_apply (K := K) r fg).2
    have hpt := congrFun (congrFun (congrArg Prod.snd hfg) a) ⟨a.val, Nat.lt_succ_self _⟩
    change ((barI (K := K) H A ^ r) fg).2 a ⟨a.val, Nat.lt_succ_self _⟩ =
      (if a.val = a.val then ((e.symm x).2 a).1 else 0) at hpt
    rw [h2] at hpt
    dsimp only at hpt
    rw [dif_neg (Nat.not_le.mpr ha), if_pos rfl] at hpt
    exact hpt.symm
  · intro h
    refine ⟨(0, fun a m => if m.val + r = a.val then ((e.symm x).2 a).1 else 0), ?_⟩
    have h12 := barI_pow_apply (K := K) r
      ((0 : ℕ → H), fun a m => if m.val + r = a.val then ((e.symm x).2 a).1 else 0)
    apply Prod.ext
    · change ((barI (K := K) H A ^ r) _).1 = 0
      rw [h12.1]
      funext n
      dsimp only
      split_ifs <;> rfl
    · change ((barI (K := K) H A ^ r) _).2 =
        fun a m => if m.val = a.val then ((e.symm x).2 a).1 else 0
      rw [h12.2]
      funext a m
      by_cases hrm : r ≤ m.val
      · rw [dif_pos hrm]
        dsimp only
        have hiff : m.val - r + r = a.val ↔ m.val = a.val := by omega
        by_cases hma : m.val = a.val
        · rw [if_pos (hiff.mpr hma), if_pos hma]
        · rw [if_neg (mt hiff.mp hma), if_neg hma]
      · rw [dif_neg hrm]
        by_cases hma : m.val = a.val
        · rw [if_pos hma]
          exact (h a (by omega)).symm
        · rw [if_neg hma]

lemma mem_pageB_exactCoupleOfBar {E H : Type u} [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) (r : ℕ) (x : E) :
    x ∈ pageB (exactCoupleOfBar e) r ↔
      (e.symm x).1 = 0 ∧ (∀ a, ((e.symm x).2 a).1 = 0) ∧
        (∀ a : Fin R, r ≤ a.val → ((e.symm x).2 a).2 = 0) := by
  constructor
  · rintro ⟨fg, hker, rfl⟩
    have h12 := barI_pow_apply (K := K) r fg
    have hf0 : fg.1 0 = 0 := by
      have h1 := congrFun (congrArg Prod.fst hker) r
      change ((barI (K := K) H A ^ r) fg).1 r = 0 at h1
      rw [h12.1] at h1
      dsimp only at h1
      rw [if_pos le_rfl, Nat.sub_self] at h1
      exact h1
    have hg0 : ∀ a : Fin R, r ≤ a.val → fg.2 a ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
      intro a ha
      have h2 := congrFun (congrFun (congrArg Prod.snd hker) a) ⟨r, Nat.lt_succ_of_le ha⟩
      change ((barI (K := K) H A ^ r) fg).2 a ⟨r, Nat.lt_succ_of_le ha⟩ = 0 at h2
      rw [h12.2] at h2
      dsimp only at h2
      rw [dif_pos le_rfl] at h2
      simpa using h2
    have hsymm : e.symm ((exactCoupleOfBar e).j fg) =
        (fg.1 0, fun a => (0, fg.2 a ⟨0, Nat.zero_lt_succ _⟩)) :=
      e.symm_apply_apply _
    rw [hsymm]
    exact ⟨hf0, fun _ => rfl, hg0⟩
  · rintro ⟨hh, hu, hw⟩
    let fg : BarD H A := (0, fun a m => if m.val = 0 then ((e.symm x).2 a).2 else 0)
    refine ⟨fg, ?_, ?_⟩
    · show ((exactCoupleOfBar e).i ^ r) fg = 0
      have h12 := barI_pow_apply (K := K) r fg
      apply Prod.ext
      · change ((barI (K := K) H A ^ r) fg).1 = 0
        rw [h12.1]; funext n; split_ifs <;> rfl
      · change ((barI (K := K) H A ^ r) fg).2 = 0
        rw [h12.2]; funext a m
        by_cases hrm : r ≤ m.val
        · rw [dif_pos hrm]
          change (if m.val - r = 0 then ((e.symm x).2 a).2 else 0) = 0
          by_cases h0 : m.val - r = 0
          · rw [if_pos h0]
            exact hw a (by omega)
          · rw [if_neg h0]
        · rw [dif_neg hrm]; rfl
    · change e (0, fun a => (0, ((e.symm x).2 a).2)) = x
      have heq : (0, fun a => ((0 : A a), ((e.symm x).2 a).2)) = e.symm x := by
        refine Prod.ext hh.symm ?_
        funext a
        exact Prod.ext (hu a).symm rfl
      rw [heq, e.apply_symm_apply]

lemma pageDiff_exactCoupleOfBar {E H : Type u} [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H]
    {R : ℕ} {A : Fin R → Type u} [∀ a, AddCommGroup (A a)] [∀ a, Module K (A a)]
    (e : (H × ∀ a : Fin R, A a × A a) ≃ₗ[K] E) (r : ℕ) (x : E)
    (hx : x ∈ pageZ (exactCoupleOfBar e) r) :
    pageDiff (exactCoupleOfBar e) r (pageMk (exactCoupleOfBar e) r ⟨x, hx⟩) =
      pageMk (exactCoupleOfBar e) r
        ⟨e (0, fun a => (0, if a.val = r then ((e.symm x).2 a).1 else 0)),
          (mem_pageZ_exactCoupleOfBar e r _).mpr (fun _ _ => by simp)⟩ := by
  have h := (mem_pageZ_exactCoupleOfBar e r x).mp hx
  let fg : BarD H A := (0, fun a m => if m.val + r = a.val then ((e.symm x).2 a).1 else 0)
  have hfg : ((exactCoupleOfBar e).i ^ r) fg = (exactCoupleOfBar e).k x := by
    have h12 := barI_pow_apply (K := K) r fg
    apply Prod.ext
    · change ((barI (K := K) H A ^ r) fg).1 = 0
      rw [h12.1]; funext n; split_ifs <;> rfl
    · change ((barI (K := K) H A ^ r) fg).2 =
        fun a m => if m.val = a.val then ((e.symm x).2 a).1 else 0
      rw [h12.2]; funext a m
      by_cases hrm : r ≤ m.val
      · rw [dif_pos hrm]
        change (if m.val - r + r = a.val then ((e.symm x).2 a).1 else 0) = _
        have hiff : m.val - r + r = a.val ↔ m.val = a.val := by omega
        by_cases hma : m.val = a.val
        · rw [if_pos (hiff.mpr hma), if_pos hma]
        · rw [if_neg (mt hiff.mp hma), if_neg hma]
      · rw [dif_neg hrm]
        by_cases hma : m.val = a.val
        · rw [if_pos hma]; exact (h a (by omega)).symm
        · rw [if_neg hma]
  rw [pageDiff_pageMk (exactCoupleOfBar e) r ⟨x, hx⟩ fg hfg]
  dsimp only [mkJ]
  congr 1
  apply Subtype.ext
  change e (0, fun a => (0, if 0 + r = a.val then ((e.symm x).2 a).1 else 0)) =
    e (0, fun a => (0, if a.val = r then ((e.symm x).2 a).1 else 0))
  congr 1
  refine Prod.ext rfl ?_
  funext a
  simp only [zero_add, eq_comm]

end ExactCoupleOfBar

section TensorProductBars

variable {K : Type u} [Field K]

abbrev S1 (Hp₁ Hm₁ : Type u) {R : ℕ} (A₁ : Fin R → Type u) : Type u :=
  Hp₁ × Hm₁ × ∀ a : Fin R, A₁ a × A₁ a

abbrev S2 (H₂ : Type u) {R : ℕ} (A₂ : Fin R → Type u) : Type u :=
  H₂ × ∀ b : Fin R, A₂ b × A₂ b

abbrev ProdH (K : Type u) [Field K]
    (Hp₁ Hm₁ H₂ : Type u)
    [AddCommGroup Hp₁] [Module K Hp₁]
    [AddCommGroup Hm₁] [Module K Hm₁]
    [AddCommGroup H₂] [Module K H₂] : Type u :=
  (Hp₁ ⊗[K] H₂) × (Hm₁ ⊗[K] H₂)

abbrev ProdBar (K : Type u) [Field K] {R : ℕ}
    (Hp₁ Hm₁ : Type u) [AddCommGroup Hp₁] [Module K Hp₁] [AddCommGroup Hm₁] [Module K Hm₁]
    (A₁ : Fin R → Type u) [∀ a, AddCommGroup (A₁ a)] [∀ a, Module K (A₁ a)]
    (H₂ : Type u) [AddCommGroup H₂] [Module K H₂]
    (A₂ : Fin R → Type u) [∀ b, AddCommGroup (A₂ b)] [∀ b, Module K (A₂ b)]
    (t : Fin R) : Type u :=
  (A₁ t ⊗[K] H₂) ×
  (Hp₁ ⊗[K] A₂ t) ×
  (Hm₁ ⊗[K] A₂ t) ×
  (∀ b : { b : Fin R // t.val < b.val }, (A₁ t ⊗[K] A₂ b.1) × (A₁ t ⊗[K] A₂ b.1)) ×
  (∀ a : { a : Fin R // t.val < a.val }, (A₁ a.1 ⊗[K] A₂ t) × (A₁ a.1 ⊗[K] A₂ t)) ×
  ((A₁ t ⊗[K] A₂ t) × (A₁ t ⊗[K] A₂ t))

abbrev ProdTotal (K : Type u) [Field K] {R : ℕ}
    (Hp₁ Hm₁ : Type u) [AddCommGroup Hp₁] [Module K Hp₁] [AddCommGroup Hm₁] [Module K Hm₁]
    (A₁ : Fin R → Type u) [∀ a, AddCommGroup (A₁ a)] [∀ a, Module K (A₁ a)]
    (H₂ : Type u) [AddCommGroup H₂] [Module K H₂]
    (A₂ : Fin R → Type u) [∀ b, AddCommGroup (A₂ b)] [∀ b, Module K (A₂ b)] : Type u :=
  ProdH K Hp₁ Hm₁ H₂ ×
    ∀ t : Fin R, ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t × ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t

variable {R : ℕ}
variable {Hp₁ Hm₁ H₂ : Type u}
variable [AddCommGroup Hp₁] [Module K Hp₁]
variable [AddCommGroup Hm₁] [Module K Hm₁]
variable [AddCommGroup H₂] [Module K H₂]
variable {A₁ A₂ : Fin R → Type u}
variable [∀ a, AddCommGroup (A₁ a)] [∀ a, Module K (A₁ a)]
variable [∀ b, AddCommGroup (A₂ b)] [∀ b, Module K (A₂ b)]

def inHp : Hp₁ →ₗ[K] S1 Hp₁ Hm₁ A₁ where
  toFun x := (x, 0, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def inHm : Hm₁ →ₗ[K] S1 Hp₁ Hm₁ A₁ where
  toFun x := (0, x, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def inA1 (a : Fin R) : A₁ a →ₗ[K] S1 Hp₁ Hm₁ A₁ where
  toFun x := (0, 0, Pi.single a (x, 0))
  map_add' x y := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i; by_cases h : i = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c x := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i; by_cases h : i = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

def inW1 (a : Fin R) : A₁ a →ₗ[K] S1 Hp₁ Hm₁ A₁ where
  toFun x := (0, 0, Pi.single a (0, x))
  map_add' x y := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i; by_cases h : i = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c x := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext i; by_cases h : i = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

def inH2 : H₂ →ₗ[K] S2 H₂ A₂ where
  toFun y := (y, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def inA2 (b : Fin R) : A₂ b →ₗ[K] S2 H₂ A₂ where
  toFun y := (0, Pi.single b (y, 0))
  map_add' x y := by
    refine Prod.ext (by simp) ?_
    funext i; by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c x := by
    refine Prod.ext (by simp) ?_
    funext i; by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

def inW2 (b : Fin R) : A₂ b →ₗ[K] S2 H₂ A₂ where
  toFun y := (0, Pi.single b (0, y))
  map_add' x y := by
    refine Prod.ext (by simp) ?_
    funext i; by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_smul' c x := by
    refine Prod.ext (by simp) ?_
    funext i; by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

-- Projections from S1 and S2!
def pHp : S1 Hp₁ Hm₁ A₁ →ₗ[K] Hp₁ := LinearMap.fst K _ _
def pHm : S1 Hp₁ Hm₁ A₁ →ₗ[K] Hm₁ := (LinearMap.fst K _ _).comp (LinearMap.snd K _ _)
def pA1 (a : Fin R) : S1 Hp₁ Hm₁ A₁ →ₗ[K] A₁ a :=
  (LinearMap.fst K _ _).comp
    ((LinearMap.proj a).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))
def pW1 (a : Fin R) : S1 Hp₁ Hm₁ A₁ →ₗ[K] A₁ a :=
  (LinearMap.snd K _ _).comp
    ((LinearMap.proj a).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))
def pH2 : S2 H₂ A₂ →ₗ[K] H₂ := LinearMap.fst K _ _
def pA2 (b : Fin R) : S2 H₂ A₂ →ₗ[K] A₂ b :=
  (LinearMap.fst K _ _).comp ((LinearMap.proj b).comp (LinearMap.snd K _ _))
def pW2 (b : Fin R) : S2 H₂ A₂ →ₗ[K] A₂ b :=
  (LinearMap.snd K _ _).comp ((LinearMap.proj b).comp (LinearMap.snd K _ _))

@[simp] lemma pHp_inHp : (pHp (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp inHp =
    LinearMap.id := rfl
@[simp] lemma pHp_inHm : (pHp (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp inHm = 0 := rfl
@[simp] lemma pHp_inA1 (a : Fin R) :
    (pHp (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp (inA1 a) = 0 := rfl
@[simp] lemma pHp_inW1 (a : Fin R) :
    (pHp (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp (inW1 a) = 0 := rfl

@[simp] lemma pHm_inHp : (pHm (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp inHp = 0 := rfl
@[simp] lemma pHm_inHm : (pHm (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp inHm =
    LinearMap.id := rfl
@[simp] lemma pHm_inA1 (a : Fin R) :
    (pHm (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp (inA1 a) = 0 := rfl
@[simp] lemma pHm_inW1 (a : Fin R) :
    (pHm (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)).comp (inW1 a) = 0 := rfl

@[simp] lemma pA1_inHp (i : Fin R) :
    (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp inHp = 0 := rfl
@[simp] lemma pA1_inHm (i : Fin R) :
    (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp inHm = 0 := rfl
@[simp] lemma pA1_inA1_same (i : Fin R) :
    (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 i) = LinearMap.id := by
  ext x; simp [pA1, inA1]
lemma pA1_inA1_ne {i a : Fin R} (h : i ≠ a) :
    (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a) = 0 := by
  ext x; simp [pA1, inA1, Pi.single_eq_of_ne h]
@[simp] lemma pA1_inW1 (i a : Fin R) :
    (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a) = 0 := by
  ext x; by_cases h : i = a
  · subst h; simp [pA1, inW1]
  · simp [pA1, inW1, Pi.single_eq_of_ne h]

@[simp] lemma pW1_inHp (i : Fin R) :
    (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp inHp = 0 := rfl
@[simp] lemma pW1_inHm (i : Fin R) :
    (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp inHm = 0 := rfl
@[simp] lemma pW1_inA1 (i a : Fin R) :
    (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a) = 0 := by
  ext x; by_cases h : i = a
  · subst h; simp [pW1, inA1]
  · simp [pW1, inA1, Pi.single_eq_of_ne h]
@[simp] lemma pW1_inW1_same (i : Fin R) :
    (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 i) = LinearMap.id := by
  ext x; simp [pW1, inW1]
lemma pW1_inW1_ne {i a : Fin R} (h : i ≠ a) :
    (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a) = 0 := by
  ext x; simp [pW1, inW1, Pi.single_eq_of_ne h]

@[simp] lemma pH2_inH2 : (pH2 (K := K) (H₂ := H₂) (A₂ := A₂)).comp inH2 = LinearMap.id := rfl
@[simp] lemma pH2_inA2 (b : Fin R) :
    (pH2 (K := K) (H₂ := H₂) (A₂ := A₂)).comp (inA2 b) = 0 := rfl
@[simp] lemma pH2_inW2 (b : Fin R) :
    (pH2 (K := K) (H₂ := H₂) (A₂ := A₂)).comp (inW2 b) = 0 := rfl

@[simp] lemma pA2_inH2 (j : Fin R) :
    (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp inH2 = 0 := rfl
@[simp] lemma pA2_inA2_same (j : Fin R) :
    (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inA2 j) = LinearMap.id := by
  ext y; simp [pA2, inA2]
lemma pA2_inA2_ne {j b : Fin R} (h : j ≠ b) :
    (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inA2 b) = 0 := by
  ext y; simp [pA2, inA2, Pi.single_eq_of_ne h]
@[simp] lemma pA2_inW2 (j b : Fin R) :
    (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inW2 b) = 0 := by
  ext y; by_cases h : j = b
  · subst h; simp [pA2, inW2]
  · simp [pA2, inW2, Pi.single_eq_of_ne h]

@[simp] lemma pW2_inH2 (j : Fin R) :
    (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp inH2 = 0 := rfl
@[simp] lemma pW2_inA2 (j b : Fin R) :
    (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inA2 b) = 0 := by
  ext y; by_cases h : j = b
  · subst h; simp [pW2, inA2]
  · simp [pW2, inA2, Pi.single_eq_of_ne h]
@[simp] lemma pW2_inW2_same (j : Fin R) :
    (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inW2 j) = LinearMap.id := by
  ext y; simp [pW2, inW2]
lemma pW2_inW2_ne {j b : Fin R} (h : j ≠ b) :
    (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) j).comp (inW2 b) = 0 := by
  ext y; simp [pW2, inW2, Pi.single_eq_of_ne h]

lemma s1_decomp (s : S1 Hp₁ Hm₁ A₁) :
    s = inHp (K := K) s.1 + inHm (K := K) s.2.1 +
      ∑ a : Fin R, (inA1 (K := K) a (s.2.2 a).1 + inW1 (K := K) a (s.2.2 a).2) := by
  apply Prod.ext
  · change s.1 = (s.1 + 0) + (∑ a : Fin R, (inA1 (K := K) a (s.2.2 a).1 +
      inW1 (K := K) a (s.2.2 a).2 : S1 Hp₁ Hm₁ A₁)).1
    rw [Prod.fst_sum]
    simp [inA1, inW1]
  apply Prod.ext
  · change s.2.1 = (0 + s.2.1) + (∑ a : Fin R, (inA1 (K := K) a (s.2.2 a).1 +
      inW1 (K := K) a (s.2.2 a).2 : S1 Hp₁ Hm₁ A₁)).2.1
    rw [Prod.snd_sum, Prod.fst_sum]
    simp [inA1, inW1]
  funext i
  simp only [inHp, inHm, inA1, inW1, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.snd_add, Pi.add_apply, zero_add, Finset.sum_apply, Prod.snd_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne (Ne.symm ha)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma s2_decomp (s : S2 H₂ A₂) :
    s = inH2 (K := K) s.1 +
      ∑ b : Fin R, (inA2 (K := K) b (s.2 b).1 + inW2 (K := K) b (s.2 b).2) := by
  apply Prod.ext
  · change s.1 = s.1 + (∑ b : Fin R, (inA2 (K := K) b (s.2 b).1 +
      inW2 (K := K) b (s.2 b).2 : S2 H₂ A₂)).1
    rw [Prod.fst_sum]
    simp [inA2, inW2]
  funext i
  simp only [inH2, inA2, inW2, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.snd_add, Pi.add_apply, Finset.sum_apply, Prod.snd_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Construct `barToTensorAt t` directly as a linear map combinator (zero `map_add'` overhead!). -/
def barToTensorAt (t : Fin R) :
    (ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t × ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) →ₗ[K]
      (S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) :=
  let uP := LinearMap.fst K (ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) (ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t)
  let vP := LinearMap.snd K (ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) (ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t)
  let c1 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) := (LinearMap.fst K _ _).comp P
  let c2 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :=
    (LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp P)
  let c3 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :=
    (LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp P))
  let c4 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :=
    (LinearMap.fst K _ _).comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp P)))
  let c5 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :=
    (LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp P))))
  let c6 (P : _ →ₗ[K] ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :=
    (LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp
      ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp P))))
  (TensorProduct.map (inA1 t) inH2).comp (c1 uP) +
  (TensorProduct.map (inW1 t) inH2).comp (c1 vP) +
  (TensorProduct.map inHp (inA2 t)).comp (c2 uP) +
  (TensorProduct.map inHp (inW2 t)).comp (c2 vP) +
  (TensorProduct.map inHm (inA2 t)).comp (c3 uP) -
  (TensorProduct.map inHm (inW2 t)).comp (c3 vP) +
  (∑ b : { b : Fin R // t.val < b.val },
    ((TensorProduct.map (inA1 t) (inA2 b.1)).comp
        ((LinearMap.fst K _ _).comp ((LinearMap.proj b).comp (c4 uP))) +
     (TensorProduct.map (inW1 t) (inA2 b.1)).comp
        ((LinearMap.fst K _ _).comp ((LinearMap.proj b).comp (c4 vP))) +
     (TensorProduct.map (inA1 t) (inW2 b.1)).comp
        ((LinearMap.snd K _ _).comp ((LinearMap.proj b).comp (c4 uP))) +
     (TensorProduct.map (inW1 t) (inW2 b.1)).comp
        ((LinearMap.snd K _ _).comp ((LinearMap.proj b).comp (c4 vP))))) +
  (∑ a : { a : Fin R // t.val < a.val },
    ((TensorProduct.map (inA1 a.1) (inA2 t)).comp
        ((LinearMap.fst K _ _).comp ((LinearMap.proj a).comp (c5 uP))) +
     (TensorProduct.map (inW1 a.1) (inA2 t)).comp
        ((LinearMap.snd K _ _).comp ((LinearMap.proj a).comp (c5 uP))) -
     (TensorProduct.map (inA1 a.1) (inW2 t)).comp
        ((LinearMap.fst K _ _).comp ((LinearMap.proj a).comp (c5 vP))) +
     (TensorProduct.map (inW1 a.1) (inW2 t)).comp
        ((LinearMap.snd K _ _).comp ((LinearMap.proj a).comp (c5 vP))))) +
  (TensorProduct.map (inA1 t) (inA2 t)).comp ((LinearMap.fst K _ _).comp (c6 uP)) +
  (TensorProduct.map (inW1 t) (inA2 t)).comp ((LinearMap.fst K _ _).comp (c6 vP)) +
  (TensorProduct.map (inA1 t) (inW2 t)).comp
    ((LinearMap.snd K _ _).comp (c6 uP) - (LinearMap.fst K _ _).comp (c6 vP)) +
  (TensorProduct.map (inW1 t) (inW2 t)).comp ((LinearMap.snd K _ _).comp (c6 vP))

lemma barToTensorAt_apply (t : Fin R)
    (uv : ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t × ProdBar K Hp₁ Hm₁ A₁ H₂ A₂ t) :
    barToTensorAt t uv =
      TensorProduct.map (inA1 t) inH2 uv.1.1 +
      TensorProduct.map (inW1 t) inH2 uv.2.1 +
      TensorProduct.map inHp (inA2 t) uv.1.2.1 +
      TensorProduct.map inHp (inW2 t) uv.2.2.1 +
      TensorProduct.map inHm (inA2 t) uv.1.2.2.1 -
      TensorProduct.map inHm (inW2 t) uv.2.2.2.1 +
      (∑ b : { b : Fin R // t.val < b.val },
        (TensorProduct.map (inA1 t) (inA2 b.1) (uv.1.2.2.2.1 b).1 +
         TensorProduct.map (inW1 t) (inA2 b.1) (uv.2.2.2.2.1 b).1 +
         TensorProduct.map (inA1 t) (inW2 b.1) (uv.1.2.2.2.1 b).2 +
         TensorProduct.map (inW1 t) (inW2 b.1) (uv.2.2.2.2.1 b).2)) +
      (∑ a : { a : Fin R // t.val < a.val },
        (TensorProduct.map (inA1 a.1) (inA2 t) (uv.1.2.2.2.2.1 a).1 +
         TensorProduct.map (inW1 a.1) (inA2 t) (uv.1.2.2.2.2.1 a).2 -
         TensorProduct.map (inA1 a.1) (inW2 t) (uv.2.2.2.2.2.1 a).1 +
         TensorProduct.map (inW1 a.1) (inW2 t) (uv.2.2.2.2.2.1 a).2)) +
      TensorProduct.map (inA1 t) (inA2 t) uv.1.2.2.2.2.2.1 +
      TensorProduct.map (inW1 t) (inA2 t) uv.2.2.2.2.2.2.1 +
      TensorProduct.map (inA1 t) (inW2 t) (uv.1.2.2.2.2.2.2 - uv.2.2.2.2.2.2.1) +
      TensorProduct.map (inW1 t) (inW2 t) uv.2.2.2.2.2.2.2 := by
  simp only [barToTensorAt, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]

def barToTensor :
    ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂ →ₗ[K] (S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) :=
  (TensorProduct.map inHp inH2).comp ((LinearMap.fst K _ _).comp (LinearMap.fst K _ _)) +
  (TensorProduct.map inHm inH2).comp ((LinearMap.snd K _ _).comp (LinearMap.fst K _ _)) +
  ∑ t : Fin R, (barToTensorAt t).comp ((LinearMap.proj t).comp (LinearMap.snd K _ _))

lemma barToTensor_apply (hP : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) :
    barToTensor hP =
      TensorProduct.map inHp inH2 hP.1.1 +
      TensorProduct.map inHm inH2 hP.1.2 +
      ∑ t : Fin R, barToTensorAt t (hP.2 t) := by
  simp only [barToTensor, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]

/-- Construct `tensorToBar` directly via `TensorProduct.map` on projections! -/
def tensorToBar :
    (S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) →ₗ[K] ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂ :=
  LinearMap.prod
    (LinearMap.prod
      (TensorProduct.map pHp pH2)
      (TensorProduct.map pHm pH2))
    (LinearMap.pi fun t =>
      LinearMap.prod
        (LinearMap.prod (TensorProduct.map (pA1 t) pH2)
          (LinearMap.prod (TensorProduct.map pHp (pA2 t))
            (LinearMap.prod (TensorProduct.map pHm (pA2 t))
              (LinearMap.prod
                (LinearMap.pi fun b =>
                  LinearMap.prod
                    (TensorProduct.map (pA1 t) (pA2 b.1))
                    (TensorProduct.map (pA1 t) (pW2 b.1)))
                (LinearMap.prod
                  (LinearMap.pi fun a =>
                    LinearMap.prod
                      (TensorProduct.map (pA1 a.1) (pA2 t))
                      (TensorProduct.map (pW1 a.1) (pA2 t)))
                  (LinearMap.prod
                    (TensorProduct.map (pA1 t) (pA2 t))
                    (TensorProduct.map (pA1 t) (pW2 t) +
                      TensorProduct.map (pW1 t) (pA2 t))))))))
        (LinearMap.prod (TensorProduct.map (pW1 t) pH2)
          (LinearMap.prod (TensorProduct.map pHp (pW2 t))
            (LinearMap.prod (-(TensorProduct.map pHm (pW2 t)))
              (LinearMap.prod
                (LinearMap.pi fun b =>
                  LinearMap.prod
                    (TensorProduct.map (pW1 t) (pA2 b.1))
                    (TensorProduct.map (pW1 t) (pW2 b.1)))
                (LinearMap.prod
                  (LinearMap.pi fun a =>
                    LinearMap.prod
                      (-(TensorProduct.map (pA1 a.1) (pW2 t)))
                      (TensorProduct.map (pW1 a.1) (pW2 t)))
                  (LinearMap.prod
                    (TensorProduct.map (pW1 t) (pA2 t))
                    (TensorProduct.map (pW1 t) (pW2 t)))))))))

lemma tensorToBar_tmul (s₁ : S1 Hp₁ Hm₁ A₁) (s₂ : S2 H₂ A₂) :
    tensorToBar (s₁ ⊗ₜ[K] s₂) =
      ((s₁.1 ⊗ₜ[K] s₂.1, s₁.2.1 ⊗ₜ[K] s₂.1),
       fun t =>
         (((s₁.2.2 t).1 ⊗ₜ[K] s₂.1,
           s₁.1 ⊗ₜ[K] (s₂.2 t).1,
           s₁.2.1 ⊗ₜ[K] (s₂.2 t).1,
           fun (b : { b : Fin R // t.val < b.val }) =>
             ((s₁.2.2 t).1 ⊗ₜ[K] (s₂.2 b.1).1, (s₁.2.2 t).1 ⊗ₜ[K] (s₂.2 b.1).2),
           fun (a : { a : Fin R // t.val < a.val }) =>
             ((s₁.2.2 a.1).1 ⊗ₜ[K] (s₂.2 t).1, (s₁.2.2 a.1).2 ⊗ₜ[K] (s₂.2 t).1),
           ((s₁.2.2 t).1 ⊗ₜ[K] (s₂.2 t).1,
            (s₁.2.2 t).1 ⊗ₜ[K] (s₂.2 t).2 + (s₁.2.2 t).2 ⊗ₜ[K] (s₂.2 t).1)),
          ((s₁.2.2 t).2 ⊗ₜ[K] s₂.1,
           s₁.1 ⊗ₜ[K] (s₂.2 t).2,
           -(s₁.2.1 ⊗ₜ[K] (s₂.2 t).2),
           fun (b : { b : Fin R // t.val < b.val }) =>
             ((s₁.2.2 t).2 ⊗ₜ[K] (s₂.2 b.1).1, (s₁.2.2 t).2 ⊗ₜ[K] (s₂.2 b.1).2),
           fun (a : { a : Fin R // t.val < a.val }) =>
             (-((s₁.2.2 a.1).1 ⊗ₜ[K] (s₂.2 t).2), (s₁.2.2 a.1).2 ⊗ₜ[K] (s₂.2 t).2),
           ((s₁.2.2 t).2 ⊗ₜ[K] (s₂.2 t).1, (s₁.2.2 t).2 ⊗ₜ[K] (s₂.2 t).2)))) := by
  refine Prod.ext
    (Prod.ext
      (by change TensorProduct.map pHp pH2 (s₁ ⊗ₜ[K] s₂) = _; simp [pHp, pH2])
      (by change TensorProduct.map pHm pH2 (s₁ ⊗ₜ[K] s₂) = _; simp [pHm, pH2])) ?_
  funext t
  refine Prod.ext ?_ ?_
  · refine Prod.ext
      (by change TensorProduct.map (pA1 t) pH2 (s₁ ⊗ₜ[K] s₂) = _; simp [pA1, pH2])
      (Prod.ext
        (by change TensorProduct.map pHp (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pHp, pA2])
        (Prod.ext
          (by change TensorProduct.map pHm (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pHm, pA2])
          (Prod.ext
            (funext fun b => Prod.ext
              (by change TensorProduct.map (pA1 t) (pA2 b.1) (s₁ ⊗ₜ[K] s₂) = _; simp [pA1, pA2])
              (by change TensorProduct.map (pA1 t) (pW2 b.1) (s₁ ⊗ₜ[K] s₂) = _; simp [pA1, pW2]))
            (Prod.ext
              (funext fun a => Prod.ext
                (by change TensorProduct.map (pA1 a.1) (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pA1, pA2])
                (by change TensorProduct.map (pW1 a.1) (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pA2]))
              (Prod.ext
                (by change TensorProduct.map (pA1 t) (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pA1, pA2])
                (by
                  change ((TensorProduct.map (pA1 t) (pW2 t) +
                    TensorProduct.map (pW1 t) (pA2 t) :
                      (S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) →ₗ[K] (A₁ t ⊗[K] A₂ t)) (s₁ ⊗ₜ[K] s₂)) = _
                  simp [pA1, pW2, pW1, pA2]))))))
  · refine Prod.ext
      (by change TensorProduct.map (pW1 t) pH2 (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pH2])
      (Prod.ext
        (by change TensorProduct.map pHp (pW2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pHp, pW2])
        (Prod.ext
          (by change -(TensorProduct.map pHm (pW2 t) (s₁ ⊗ₜ[K] s₂)) = _; simp [pHm, pW2])
          (Prod.ext
            (funext fun b => Prod.ext
              (by change TensorProduct.map (pW1 t) (pA2 b.1) (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pA2])
              (by change TensorProduct.map (pW1 t) (pW2 b.1) (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pW2]))
            (Prod.ext
              (funext fun a => Prod.ext
                (by
                  change -(TensorProduct.map (pA1 a.1) (pW2 t) (s₁ ⊗ₜ[K] s₂)) = _
                  simp [pA1, pW2])
                (by change TensorProduct.map (pW1 a.1) (pW2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pW2]))
              (Prod.ext
                (by change TensorProduct.map (pW1 t) (pA2 t) (s₁ ⊗ₜ[K] s₂) = _; simp [pW1, pA2])
                (by
                  change TensorProduct.map (pW1 t) (pW2 t) (s₁ ⊗ₜ[K] s₂) = _
                  simp [pW1, pW2]))))))

lemma double_sum_trichotomy {M : Type*} [AddCommGroup M] (F : Fin R → Fin R → M) :
    (∑ a : Fin R, ∑ b : Fin R, F a b) =
      (∑ t : Fin R, ∑ b : { b : Fin R // t.val < b.val }, F t b.1) +
      (∑ t : Fin R, ∑ a : { a : Fin R // t.val < a.val }, F a.1 t) +
      (∑ t : Fin R, F t t) := by
  have h1 : ∀ a : Fin R, ∑ b : Fin R, F a b =
      (∑ b : { b : Fin R // a.val < b.val }, F a b.1) +
      (∑ b : { b : Fin R // b.val < a.val }, F a b.1) + F a a := by
    intro a
    have hlt : (∑ b : { b : Fin R // a.val < b.val }, F a b.1) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin R => a.val < b.val), F a b :=
      (Finset.sum_subtype (Finset.univ.filter (fun b : Fin R => a.val < b.val))
        (fun _ => by simp) (fun b => F a b)).symm
    have hgt : (∑ b : { b : Fin R // b.val < a.val }, F a b.1) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin R => b.val < a.val), F a b :=
      (Finset.sum_subtype (Finset.univ.filter (fun b : Fin R => b.val < a.val))
        (fun _ => by simp) (fun b => F a b)).symm
    rw [hlt, hgt]
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_filter]
      intro b _ h1 h2; omega)]
    have hunion : Finset.univ.filter (fun b : Fin R => a.val < b.val) ∪
        Finset.univ.filter (fun b : Fin R => b.val < a.val) = Finset.univ.erase a := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) heq <;> subst heq <;> omega
      · intro hne
        have : b.val ≠ a.val := fun heq => hne (Fin.ext heq)
        omega
    rw [hunion, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  congr 1
  have hL : (∑ a : Fin R, ∑ b : { b : Fin R // b.val < a.val }, F a b.1) =
      ∑ a : Fin R, ∑ b : Fin R, if b.val < a.val then F a b else 0 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_subtype (Finset.univ.filter (fun b : Fin R => b.val < a.val))
      (fun _ => by simp) (fun b => F a b), Finset.sum_filter]
  have hR : (∑ t : Fin R, ∑ a : { a : Fin R // t.val < a.val }, F a.1 t) =
      ∑ t : Fin R, ∑ a : Fin R, if t.val < a.val then F a t else 0 := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a : Fin R => t.val < a.val))
      (fun _ => by simp) (fun a => F a t), Finset.sum_filter]
  rw [hL, hR, Finset.sum_comm]

lemma barToTensorAt_tensorToBar (s₁ : S1 Hp₁ Hm₁ A₁) (s₂ : S2 H₂ A₂) (t : Fin R) :
    barToTensorAt t ((tensorToBar (s₁ ⊗ₜ[K] s₂)).2 t) =
      (inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inH2 (K := K) s₂.1 +
        inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inH2 (K := K) s₂.1) +
      (inHp (K := K) s₁.1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
        inHp (K := K) s₁.1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2) +
      (inHm (K := K) s₁.2.1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
        inHm (K := K) s₁.2.1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2) +
      (∑ b : { b : Fin R // t.val < b.val },
        (inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inA2 (K := K) b.1 (s₂.2 b.1).1 +
         inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inA2 (K := K) b.1 (s₂.2 b.1).1 +
         inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inW2 (K := K) b.1 (s₂.2 b.1).2 +
         inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inW2 (K := K) b.1 (s₂.2 b.1).2)) +
      (∑ a : { a : Fin R // t.val < a.val },
        (inA1 (K := K) a.1 (s₁.2.2 a.1).1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
         inW1 (K := K) a.1 (s₁.2.2 a.1).2 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
         inA1 (K := K) a.1 (s₁.2.2 a.1).1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2 +
         inW1 (K := K) a.1 (s₁.2.2 a.1).2 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2)) +
      (inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
       inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
       inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2 +
       inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2) := by
  rw [tensorToBar_tmul, barToTensorAt_apply]
  dsimp only
  simp only [TensorProduct.map_tmul, map_neg, sub_neg_eq_add, add_sub_cancel_right]
  abel

lemma add6_reassoc {M : Type*} [AddCommGroup M] (a b c d e f : M) :
    ((a + d) + (b + e)) + (c + f) = (a + b) + c + d + e + f := by abel

lemma add4_swap {M : Type*} [AddCommGroup M] (a b c d : M) :
    (a + c) + (b + d) = a + b + c + d := by abel

lemma add8_reassoc {M : Type*} [AddCommGroup M] (a b c d e f g h : M) :
    a + b + (c + d + e + f + g + h) = (a + b) + c + d + e + (f + g + h) := by abel

lemma barToTensor_tensorToBar (z : S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) :
    barToTensor (tensorToBar z) = z := by
  have hcomp : (barToTensor (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁)
      (H₂ := H₂) (A₂ := A₂)).comp tensorToBar = LinearMap.id := by
    apply TensorProduct.ext'
    intro s₁ s₂
    change barToTensor (tensorToBar (s₁ ⊗ₜ[K] s₂)) = s₁ ⊗ₜ[K] s₂
    rw [barToTensor_apply]
    simp_rw [barToTensorAt_tensorToBar]
    have h1 : (tensorToBar (s₁ ⊗ₜ[K] s₂)).1.1 = s₁.1 ⊗ₜ[K] s₂.1 := by
      rw [tensorToBar_tmul]
    have h2 : (tensorToBar (s₁ ⊗ₜ[K] s₂)).1.2 = s₁.2.1 ⊗ₜ[K] s₂.1 := by
      rw [tensorToBar_tmul]
    rw [h1, h2, TensorProduct.map_tmul, TensorProduct.map_tmul]
    have hRHS : s₁ ⊗ₜ[K] s₂ =
        (inHp (K := K) s₁.1 ⊗ₜ[K] inH2 (K := K) s₂.1 +
          inHm (K := K) s₁.2.1 ⊗ₜ[K] inH2 (K := K) s₂.1) +
        (∑ t : Fin R, (inA1 (K := K) t (s₁.2.2 t).1 ⊗ₜ[K] inH2 (K := K) s₂.1 +
          inW1 (K := K) t (s₁.2.2 t).2 ⊗ₜ[K] inH2 (K := K) s₂.1)) +
        (∑ t : Fin R, (inHp (K := K) s₁.1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
          inHp (K := K) s₁.1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2)) +
        (∑ t : Fin R, (inHm (K := K) s₁.2.1 ⊗ₜ[K] inA2 (K := K) t (s₂.2 t).1 +
          inHm (K := K) s₁.2.1 ⊗ₜ[K] inW2 (K := K) t (s₂.2 t).2)) +
        ∑ a : Fin R, ∑ b : Fin R,
          (inA1 (K := K) a (s₁.2.2 a).1 ⊗ₜ[K] inA2 (K := K) b (s₂.2 b).1 +
           inW1 (K := K) a (s₁.2.2 a).2 ⊗ₜ[K] inA2 (K := K) b (s₂.2 b).1 +
           inA1 (K := K) a (s₁.2.2 a).1 ⊗ₜ[K] inW2 (K := K) b (s₂.2 b).2 +
           inW1 (K := K) a (s₁.2.2 a).2 ⊗ₜ[K] inW2 (K := K) b (s₂.2 b).2) := by
      conv_lhs => rw [s1_decomp (K := K) s₁, s2_decomp (K := K) s₂]
      rw [TensorProduct.add_tmul, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        TensorProduct.tmul_sum, TensorProduct.tmul_sum,
        TensorProduct.sum_tmul, TensorProduct.sum_tmul]
      simp_rw [TensorProduct.add_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_add,
        ← Finset.sum_add_distrib]
      have hswap : ∀ (a b : Fin R),
          (inA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).1 ⊗ₜ[K]
            inA2 (K := K) (H₂ := H₂) b (s₂.2 b).1 +
           inA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).1 ⊗ₜ[K]
            inW2 (K := K) (H₂ := H₂) b (s₂.2 b).2) +
          (inW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).2 ⊗ₜ[K]
            inA2 (K := K) (H₂ := H₂) b (s₂.2 b).1 +
           inW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).2 ⊗ₜ[K]
            inW2 (K := K) (H₂ := H₂) b (s₂.2 b).2) =
          inA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).1 ⊗ₜ[K]
            inA2 (K := K) (H₂ := H₂) b (s₂.2 b).1 +
          inW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).2 ⊗ₜ[K]
            inA2 (K := K) (H₂ := H₂) b (s₂.2 b).1 +
          inA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).1 ⊗ₜ[K]
            inW2 (K := K) (H₂ := H₂) b (s₂.2 b).2 +
          inW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) a (s₁.2.2 a).2 ⊗ₜ[K]
            inW2 (K := K) (H₂ := H₂) b (s₂.2 b).2 :=
        fun _ _ => add4_swap _ _ _ _
      simp_rw [hswap]
      conv_lhs => arg 2; rw [Finset.sum_add_distrib]
      exact add6_reassoc (M := S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) _ _ _ _ _ _
    rw [hRHS, double_sum_trichotomy]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact add8_reassoc (M := S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) _ _ _ _ _ _ _ _
  exact LinearMap.congr_fun hcomp z

lemma map_comp_apply {M₁ M₂ N₁ N₂ P₁ P₂ : Type u}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    (g₁ : N₁ →ₗ[K] P₁) (g₂ : N₂ →ₗ[K] P₂) (f₁ : M₁ →ₗ[K] N₁) (f₂ : M₂ →ₗ[K] N₂)
    (w : M₁ ⊗[K] M₂) :
    TensorProduct.map g₁ g₂ (TensorProduct.map f₁ f₂ w) =
      TensorProduct.map (g₁.comp f₁) (g₂.comp f₂) w := by
  change ((TensorProduct.map g₁ g₂).comp (TensorProduct.map f₁ f₂)) w = _
  rw [← TensorProduct.map_comp]

lemma proj_barToTensor {P₁ P₂ : Type u} [AddCommGroup P₁] [Module K P₁]
    [AddCommGroup P₂] [Module K P₂]
    (g₁ : S1 Hp₁ Hm₁ A₁ →ₗ[K] P₁) (g₂ : S2 H₂ A₂ →ₗ[K] P₂)
    (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) :
    TensorProduct.map g₁ g₂ (barToTensor x) =
      TensorProduct.map (g₁.comp inHp) (g₂.comp inH2) x.1.1 +
      TensorProduct.map (g₁.comp inHm) (g₂.comp inH2) x.1.2 +
      ∑ t : Fin R,
        (TensorProduct.map (g₁.comp (inA1 t)) (g₂.comp inH2) (x.2 t).1.1 +
         TensorProduct.map (g₁.comp (inW1 t)) (g₂.comp inH2) (x.2 t).2.1 +
         TensorProduct.map (g₁.comp inHp) (g₂.comp (inA2 t)) (x.2 t).1.2.1 +
         TensorProduct.map (g₁.comp inHp) (g₂.comp (inW2 t)) (x.2 t).2.2.1 +
         TensorProduct.map (g₁.comp inHm) (g₂.comp (inA2 t)) (x.2 t).1.2.2.1 -
         TensorProduct.map (g₁.comp inHm) (g₂.comp (inW2 t)) (x.2 t).2.2.2.1 +
         (∑ b : { b : Fin R // t.val < b.val },
           (TensorProduct.map (g₁.comp (inA1 t)) (g₂.comp (inA2 b.1)) ((x.2 t).1.2.2.2.1 b).1 +
            TensorProduct.map (g₁.comp (inW1 t)) (g₂.comp (inA2 b.1)) ((x.2 t).2.2.2.2.1 b).1 +
            TensorProduct.map (g₁.comp (inA1 t)) (g₂.comp (inW2 b.1)) ((x.2 t).1.2.2.2.1 b).2 +
            TensorProduct.map (g₁.comp (inW1 t)) (g₂.comp (inW2 b.1)) ((x.2 t).2.2.2.2.1 b).2)) +
         (∑ a : { a : Fin R // t.val < a.val },
           (TensorProduct.map (g₁.comp (inA1 a.1)) (g₂.comp (inA2 t)) ((x.2 t).1.2.2.2.2.1 a).1 +
            TensorProduct.map (g₁.comp (inW1 a.1)) (g₂.comp (inA2 t)) ((x.2 t).1.2.2.2.2.1 a).2 -
            TensorProduct.map (g₁.comp (inA1 a.1)) (g₂.comp (inW2 t)) ((x.2 t).2.2.2.2.2.1 a).1 +
            TensorProduct.map (g₁.comp (inW1 a.1)) (g₂.comp (inW2 t)) ((x.2 t).2.2.2.2.2.1 a).2)) +
         TensorProduct.map (g₁.comp (inA1 t)) (g₂.comp (inA2 t)) (x.2 t).1.2.2.2.2.2.1 +
         TensorProduct.map (g₁.comp (inW1 t)) (g₂.comp (inA2 t)) (x.2 t).2.2.2.2.2.2.1 +
         TensorProduct.map (g₁.comp (inA1 t)) (g₂.comp (inW2 t))
           ((x.2 t).1.2.2.2.2.2.2 - (x.2 t).2.2.2.2.2.2.1) +
         TensorProduct.map (g₁.comp (inW1 t)) (g₂.comp (inW2 t)) (x.2 t).2.2.2.2.2.2.2) := by
  rw [barToTensor_apply]
  simp_rw [barToTensorAt_apply]
  simp only [map_add, map_sub, map_sum, map_comp_apply]

lemma proj_Hp_H2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) :
    TensorProduct.map pHp pH2 (barToTensor x) = x.1.1 := by
  rw [proj_barToTensor]; simp

lemma proj_Hm_H2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) :
    TensorProduct.map pHm pH2 (barToTensor x) = x.1.2 := by
  rw [proj_barToTensor]; simp

lemma proj_A1_H2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pA1 i) pH2 (barToTensor x) = (x.2 i).1.1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pH2_inH2, pH2_inA2, pH2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pA1_inA1_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_H2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pW1 i) pH2 (barToTensor x) = (x.2 i).2.1 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pH2_inH2, pH2_inA2, pH2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pW1_inW1_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_Hp_A2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map pHp (pA2 i) (barToTensor x) = (x.2 i).1.2.1 := by
  rw [proj_barToTensor]
  simp only [pHp_inHp, pHp_inHm, pHp_inA1, pHp_inW1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pA2_inA2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_Hp_W2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map pHp (pW2 i) (barToTensor x) = (x.2 i).2.2.1 := by
  rw [proj_barToTensor]
  simp only [pHp_inHp, pHp_inHm, pHp_inA1, pHp_inW1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pW2_inW2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_Hm_A2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map pHm (pA2 i) (barToTensor x) = (x.2 i).1.2.2.1 := by
  rw [proj_barToTensor]
  simp only [pHm_inHp, pHm_inHm, pHm_inA1, pHm_inW1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pA2_inA2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_Hm_W2 (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    -(TensorProduct.map pHm (pW2 i) (barToTensor x)) = (x.2 i).2.2.2.1 := by
  rw [proj_barToTensor]
  simp only [pHm_inHp, pHm_inHm, pHm_inA1, pHm_inW1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht; simp [pW2_inW2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_A2_lt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (b : { b : Fin R // i.val < b.val }) :
    TensorProduct.map (pA1 i) (pA2 b.1) (barToTensor x) = ((x.2 i).1.2.2.2.1 b).1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hib : i ≠ b.1 := fun h => by have := b.2; have := congrArg Fin.val h; omega
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1) = 0 :=
      fun a => pA1_inA1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp only [pA1_inA1_same, pA2_inA2_ne hib.symm, hGt0,
      TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [pA2_inA2_ne (fun h => hj (Subtype.ext h.symm))]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro t _ ht
    have hA : (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 t) = 0 :=
      pA1_inA1_ne (Ne.symm ht)
    have hGt0 : ∀ a : { a : Fin R // t.val < a.val },
        TensorProduct.map
          ((pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1))
          ((pA2 (K := K) (H₂ := H₂) (A₂ := A₂) b.1).comp (inA2 t))
          ((x.2 t).1.2.2.2.2.1 a).1 = 0 := by
      intro a
      by_cases htb : b.1 = t
      · have hne : i ≠ a.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val htb; omega
        simp [pA1_inA1_ne hne]
      · simp [pA2_inA2_ne htb]
    simp [hA, hGt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_W2_lt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (b : { b : Fin R // i.val < b.val }) :
    TensorProduct.map (pA1 i) (pW2 b.1) (barToTensor x) = ((x.2 i).1.2.2.2.1 b).2 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hib : i ≠ b.1 := fun h => by have := b.2; have := congrArg Fin.val h; omega
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1) = 0 :=
      fun a => pA1_inA1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp only [pA1_inA1_same, pW2_inW2_ne hib.symm, hGt0,
      TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, sub_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [pW2_inW2_ne (fun h => hj (Subtype.ext h.symm))]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro t _ ht
    have hA : (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 t) = 0 :=
      pA1_inA1_ne (Ne.symm ht)
    have hGt0 : ∀ a : { a : Fin R // t.val < a.val },
        TensorProduct.map
          ((pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1))
          ((pW2 (K := K) (H₂ := H₂) (A₂ := A₂) b.1).comp (inW2 t))
          ((x.2 t).2.2.2.2.2.1 a).1 = 0 := by
      intro a
      by_cases htb : b.1 = t
      · have hne : i ≠ a.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val htb; omega
        simp [pA1_inA1_ne hne]
      · simp [pW2_inW2_ne htb]
    simp [hA, hGt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_A2_lt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (b : { b : Fin R // i.val < b.val }) :
    TensorProduct.map (pW1 i) (pA2 b.1) (barToTensor x) = ((x.2 i).2.2.2.2.1 b).1 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hib : i ≠ b.1 := fun h => by have := b.2; have := congrArg Fin.val h; omega
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1) = 0 :=
      fun a => pW1_inW1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp only [pW1_inW1_same, pA2_inA2_ne hib.symm, hGt0,
      TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [pA2_inA2_ne (fun h => hj (Subtype.ext h.symm))]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro t _ ht
    have hW : (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 t) = 0 :=
      pW1_inW1_ne (Ne.symm ht)
    have hGt0 : ∀ a : { a : Fin R // t.val < a.val },
        TensorProduct.map
          ((pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1))
          ((pA2 (K := K) (H₂ := H₂) (A₂ := A₂) b.1).comp (inA2 t))
          ((x.2 t).1.2.2.2.2.1 a).2 = 0 := by
      intro a
      by_cases htb : b.1 = t
      · have hne : i ≠ a.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val htb; omega
        simp [pW1_inW1_ne hne]
      · simp [pA2_inA2_ne htb]
    simp [hW, hGt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_W2_lt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (b : { b : Fin R // i.val < b.val }) :
    TensorProduct.map (pW1 i) (pW2 b.1) (barToTensor x) = ((x.2 i).2.2.2.2.1 b).2 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hib : i ≠ b.1 := fun h => by have := b.2; have := congrArg Fin.val h; omega
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1) = 0 :=
      fun a => pW1_inW1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp only [pW1_inW1_same, pW2_inW2_ne hib.symm, hGt0,
      TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [pW2_inW2_ne (fun h => hj (Subtype.ext h.symm))]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro t _ ht
    have hW : (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 t) = 0 :=
      pW1_inW1_ne (Ne.symm ht)
    have hGt0 : ∀ a : { a : Fin R // t.val < a.val },
        TensorProduct.map
          ((pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1))
          ((pW2 (K := K) (H₂ := H₂) (A₂ := A₂) b.1).comp (inW2 t))
          ((x.2 t).2.2.2.2.2.1 a).2 = 0 := by
      intro a
      by_cases htb : b.1 = t
      · have hne : i ≠ a.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val htb; omega
        simp [pW1_inW1_ne hne]
      · simp [pW2_inW2_ne htb]
    simp [hW, hGt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_A2_gt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (a : { a : Fin R // i.val < a.val }) :
    TensorProduct.map (pA1 a.1) (pA2 i) (barToTensor x) = ((x.2 i).1.2.2.2.2.1 a).1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hia : a.1 ≠ i := fun h => by have := a.2; have := congrArg Fin.val h; omega
    have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1) = 0 :=
      fun b => pA2_inA2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    simp only [pA2_inA2_same, pA1_inA1_ne hia, hLt0,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [pA1_inA1_ne (fun h => hj (Subtype.ext h.symm))]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro t _ ht
    have h2 : (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 t) = 0 :=
      pA2_inA2_ne (Ne.symm ht)
    have hLt0 : ∀ b : { b : Fin R // t.val < b.val },
        TensorProduct.map
          ((pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) a.1).comp (inA1 t))
          ((pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1))
          ((x.2 t).1.2.2.2.1 b).1 = 0 := by
      intro b
      by_cases hta : a.1 = t
      · have hne : i ≠ b.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val hta; omega
        simp [pA2_inA2_ne hne]
      · simp [pA1_inA1_ne hta]
    simp [h2, hLt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_A2_gt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (a : { a : Fin R // i.val < a.val }) :
    TensorProduct.map (pW1 a.1) (pA2 i) (barToTensor x) = ((x.2 i).1.2.2.2.2.1 a).2 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hia : a.1 ≠ i := fun h => by have := a.2; have := congrArg Fin.val h; omega
    have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1) = 0 :=
      fun b => pA2_inA2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    simp only [pA2_inA2_same, pW1_inW1_ne hia, hLt0,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [pW1_inW1_ne (fun h => hj (Subtype.ext h.symm))]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro t _ ht
    have h2 : (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 t) = 0 :=
      pA2_inA2_ne (Ne.symm ht)
    have hLt0 : ∀ b : { b : Fin R // t.val < b.val },
        TensorProduct.map
          ((pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) a.1).comp (inW1 t))
          ((pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1))
          ((x.2 t).2.2.2.2.1 b).1 = 0 := by
      intro b
      by_cases hta : a.1 = t
      · have hne : i ≠ b.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val hta; omega
        simp [pA2_inA2_ne hne]
      · simp [pW1_inW1_ne hta]
    simp [h2, hLt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_W2_gt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (a : { a : Fin R // i.val < a.val }) :
    -(TensorProduct.map (pA1 a.1) (pW2 i) (barToTensor x)) = ((x.2 i).2.2.2.2.2.1 a).1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hia : a.1 ≠ i := fun h => by have := a.2; have := congrArg Fin.val h; omega
    have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1) = 0 :=
      fun b => pW2_inW2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    simp only [pW2_inW2_same, pA1_inA1_ne hia, hLt0,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [pA1_inA1_ne (fun h => hj (Subtype.ext h.symm))]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro t _ ht
    have h2 : (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 t) = 0 :=
      pW2_inW2_ne (Ne.symm ht)
    have hLt0 : ∀ b : { b : Fin R // t.val < b.val },
        TensorProduct.map
          ((pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) a.1).comp (inA1 t))
          ((pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1))
          ((x.2 t).1.2.2.2.1 b).2 = 0 := by
      intro b
      by_cases hta : a.1 = t
      · have hne : i ≠ b.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val hta; omega
        simp [pW2_inW2_ne hne]
      · simp [pA1_inA1_ne hta]
    simp [h2, hLt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_W2_gt (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R)
    (a : { a : Fin R // i.val < a.val }) :
    TensorProduct.map (pW1 a.1) (pW2 i) (barToTensor x) = ((x.2 i).2.2.2.2.2.1 a).2 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hia : a.1 ≠ i := fun h => by have := a.2; have := congrArg Fin.val h; omega
    have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1) = 0 :=
      fun b => pW2_inW2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    simp only [pW2_inW2_same, pW1_inW1_ne hia, hLt0,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
      add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [pW1_inW1_ne (fun h => hj (Subtype.ext h.symm))]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro t _ ht
    have h2 : (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 t) = 0 :=
      pW2_inW2_ne (Ne.symm ht)
    have hLt0 : ∀ b : { b : Fin R // t.val < b.val },
        TensorProduct.map
          ((pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) a.1).comp (inW1 t))
          ((pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1))
          ((x.2 t).2.2.2.2.1 b).2 = 0 := by
      intro b
      by_cases hta : a.1 = t
      · have hne : i ≠ b.1 := fun h => by
          have := a.2; have := b.2; have := congrArg Fin.val h; have := congrArg Fin.val hta; omega
        simp [pW2_inW2_ne hne]
      · simp [pW1_inW1_ne hta]
    simp [h2, hLt0]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_A2_eq (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pA1 i) (pA2 i) (barToTensor x) = (x.2 i).1.2.2.2.2.2.1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1) = 0 :=
      fun b => pA2_inA2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1) = 0 :=
      fun a => pA1_inA1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp [hLt0, hGt0]
  · intro t _ ht; simp [pA1_inA1_ne (Ne.symm ht), pA2_inA2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_A1_W2_eq (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pA1 i) (pW2 i) (barToTensor x) =
      (x.2 i).1.2.2.2.2.2.2 - (x.2 i).2.2.2.2.2.2.1 := by
  rw [proj_barToTensor]
  simp only [pA1_inHp, pA1_inHm, pA1_inW1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1) = 0 :=
      fun b => pW2_inW2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pA1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inA1 a.1) = 0 :=
      fun a => pA1_inA1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp [hLt0, hGt0]
  · intro t _ ht; simp [pA1_inA1_ne (Ne.symm ht), pW2_inW2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_A2_eq (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pW1 i) (pA2 i) (barToTensor x) = (x.2 i).2.2.2.2.2.2.1 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pA2_inH2, pA2_inW2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pA2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inA2 b.1) = 0 :=
      fun b => pA2_inA2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1) = 0 :=
      fun a => pW1_inW1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp [hLt0, hGt0]
  · intro t _ ht; simp [pW1_inW1_ne (Ne.symm ht), pA2_inA2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma proj_W1_W2_eq (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) (i : Fin R) :
    TensorProduct.map (pW1 i) (pW2 i) (barToTensor x) = (x.2 i).2.2.2.2.2.2.2 := by
  rw [proj_barToTensor]
  simp only [pW1_inHp, pW1_inHm, pW1_inA1, pW2_inH2, pW2_inA2,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
    add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hLt0 : ∀ b : { b : Fin R // i.val < b.val },
        (pW2 (K := K) (H₂ := H₂) (A₂ := A₂) i).comp (inW2 b.1) = 0 :=
      fun b => pW2_inW2_ne (fun h => by have := b.2; have := congrArg Fin.val h; omega)
    have hGt0 : ∀ a : { a : Fin R // i.val < a.val },
        (pW1 (K := K) (Hp₁ := Hp₁) (Hm₁ := Hm₁) (A₁ := A₁) i).comp (inW1 a.1) = 0 :=
      fun a => pW1_inW1_ne (fun h => by have := a.2; have := congrArg Fin.val h; omega)
    simp [hLt0, hGt0]
  · intro t _ ht; simp [pW1_inW1_ne (Ne.symm ht), pW2_inW2_ne (Ne.symm ht)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma tensorToBar_barToTensor (x : ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂) :
    tensorToBar (barToTensor x) = x := by
  refine Prod.ext (Prod.ext (proj_Hp_H2 x) (proj_Hm_H2 x)) ?_
  funext i
  refine Prod.ext ?_ ?_
  · refine Prod.ext (proj_A1_H2 x i) (Prod.ext (proj_Hp_A2 x i) (Prod.ext (proj_Hm_A2 x i)
      (Prod.ext (funext fun b => Prod.ext (proj_A1_A2_lt x i b) (proj_A1_W2_lt x i b))
        (Prod.ext (funext fun a => Prod.ext (proj_A1_A2_gt x i a) (proj_W1_A2_gt x i a))
          (Prod.ext (proj_A1_A2_eq x i) (by
            change TensorProduct.map (pA1 i) (pW2 i) (barToTensor x) +
              TensorProduct.map (pW1 i) (pA2 i) (barToTensor x) = (x.2 i).1.2.2.2.2.2.2
            rw [proj_A1_W2_eq, proj_W1_A2_eq, sub_add_cancel]))))))
  · refine Prod.ext (proj_W1_H2 x i) (Prod.ext (proj_Hp_W2 x i) (Prod.ext (proj_Hm_W2 x i)
      (Prod.ext (funext fun b => Prod.ext (proj_W1_A2_lt x i b) (proj_W1_W2_lt x i b))
        (Prod.ext (funext fun a => Prod.ext (proj_A1_W2_gt x i a) (proj_W1_W2_gt x i a))
          (Prod.ext (proj_W1_A2_eq x i) (proj_W1_W2_eq x i))))))

def barTensorEquiv :
    ProdTotal K Hp₁ Hm₁ A₁ H₂ A₂ ≃ₗ[K] (S1 Hp₁ Hm₁ A₁ ⊗[K] S2 H₂ A₂) :=
  LinearEquiv.ofLinearMap barToTensor tensorToBar
    (LinearMap.ext barToTensor_tensorToBar)
    (LinearMap.ext tensorToBar_barToTensor)

end TensorProductBars

section MainTheorem

section GivenDecomps

variable {K : Type u} [Field K] {C₁ C₂ : ExactCouple K} {R : ℕ}
variable (B₁ : BarDecomp C₁ R) (B₂ : BarDecomp C₂ R)

abbrev H2Of : Type u := B₂.Hp × B₂.Hm

def e2Of : S2 (H2Of B₂) B₂.A ≃ₗ[K] C₂.E where
  toFun s := B₂.equiv (s.1.1, s.1.2, s.2)
  invFun y := let x := B₂.equiv.symm y; ((x.1, x.2.1), x.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
  right_inv y := by simp
  map_add' x y := B₂.equiv.map_add (x.1.1, x.1.2, x.2) (y.1.1, y.1.2, y.2)
  map_smul' c x := B₂.equiv.map_smul c (x.1.1, x.1.2, x.2)

lemma e2Of_mem_pageZ (r : ℕ) (s : S2 (H2Of B₂) B₂.A) :
    e2Of B₂ s ∈ pageZ C₂ r ↔ ∀ b : Fin R, b.val < r → (s.2 b).1 = 0 :=
  B₂.mem_pageZ r (s.1.1, s.1.2, s.2)

lemma e2Of_mem_pageB (r : ℕ) (s : S2 (H2Of B₂) B₂.A) :
    e2Of B₂ s ∈ pageB C₂ r ↔
      s.1 = 0 ∧ (∀ b, (s.2 b).1 = 0) ∧ (∀ b : Fin R, r ≤ b.val → (s.2 b).2 = 0) := by
  rw [show e2Of B₂ s = B₂.equiv (s.1.1, s.1.2, s.2) from rfl, B₂.mem_pageB]
  have hpair : (s.1.1 = 0 ∧ s.1.2 = 0) ↔ s.1 = 0 :=
    ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  tauto

lemma e2Of_pageDiff (r : ℕ) (s : S2 (H2Of B₂) B₂.A) (hs : e2Of B₂ s ∈ pageZ C₂ r) :
    pageDiff C₂ r (pageMk C₂ r ⟨e2Of B₂ s, hs⟩) =
      pageMk C₂ r
        ⟨e2Of B₂ (0, fun b => (0, if b.val = r then (s.2 b).1 else 0)),
          (e2Of_mem_pageZ B₂ r _).mpr (fun _ _ => rfl)⟩ :=
  B₂.pageDiff_equiv r (s.1.1, s.1.2, s.2) hs

def etotOf : ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A ≃ₗ[K] (C₁.E ⊗[K] C₂.E) :=
  (barTensorEquiv (K := K)).trans (TensorProduct.congr B₁.equiv (e2Of B₂))

abbrev tensorCoupleOf : ExactCouple K := exactCoupleOfBar (etotOf B₁ B₂)

lemma etotOf_symm_tmul (s₁ : S1 B₁.Hp B₁.Hm B₁.A) (s₂ : S2 (H2Of B₂) B₂.A) :
    (etotOf B₁ B₂).symm (B₁.equiv s₁ ⊗ₜ[K] e2Of B₂ s₂) = tensorToBar (s₁ ⊗ₜ[K] s₂) := by
  change barTensorEquiv.symm ((TensorProduct.congr B₁.equiv (e2Of B₂)).symm
    (B₁.equiv s₁ ⊗ₜ[K] e2Of B₂ s₂)) = tensorToBar (s₁ ⊗ₜ[K] s₂)
  have hcongr : (TensorProduct.congr B₁.equiv (e2Of B₂)).symm
      (B₁.equiv s₁ ⊗ₜ[K] e2Of B₂ s₂) = s₁ ⊗ₜ[K] s₂ := by
    simp [TensorProduct.congr_symm, TensorProduct.congr_tmul]
  rw [hcongr]
  rfl

def epsS1Of : S1 B₁.Hp B₁.Hm B₁.A →ₗ[K] S1 B₁.Hp B₁.Hm B₁.A where
  toFun s := (s.1, -s.2.1, fun a => (-(s.2.2 a).1, (s.2.2 a).2))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (neg_add _ _) ?_)
    funext a; exact Prod.ext (neg_add _ _) rfl
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext (smul_neg _ _).symm ?_)
    funext a; exact Prod.ext (smul_neg _ _).symm rfl

def eps1Of : C₁.E →ₗ[K] C₁.E :=
  (B₁.equiv.toLinearMap.comp (epsS1Of B₁)).comp B₁.equiv.symm.toLinearMap

lemma eps1Of_apply (s : S1 B₁.Hp B₁.Hm B₁.A) :
    eps1Of B₁ (B₁.equiv s) = B₁.equiv (epsS1Of B₁ s) := by
  simp [eps1Of]

lemma eps1Of_comp_self : (eps1Of B₁).comp (eps1Of B₁) = LinearMap.id := by
  ext e
  obtain ⟨s, rfl⟩ := B₁.equiv.surjective e
  simp only [LinearMap.comp_apply, LinearMap.id_apply, eps1Of_apply]
  congr 1
  refine Prod.ext rfl (Prod.ext (neg_neg _) ?_)
  funext a; exact Prod.ext (neg_neg _) rfl

lemma eps1Of_j (x : C₁.D) : eps1Of B₁ (C₁.j x) = C₁.j x := by
  obtain ⟨s, hs⟩ := B₁.equiv.surjective (C₁.j x)
  rw [← hs, eps1Of_apply]
  have hmem : B₁.equiv s ∈ LinearMap.range C₁.j := hs.symm ▸ ⟨x, rfl⟩
  obtain ⟨hhm, hu⟩ := (B₁.mem_range_j s).mp hmem
  congr 1
  refine Prod.ext rfl (Prod.ext (by simp [epsS1Of, hhm]) ?_)
  funext a; exact Prod.ext (by simp [epsS1Of, hu a]) rfl

lemma eps1Of_k (e : C₁.E) : C₁.k (eps1Of B₁ e) = -(C₁.k e) := by
  obtain ⟨s, rfl⟩ := B₁.equiv.surjective e
  rw [eps1Of_apply]
  have hsum : B₁.equiv (epsS1Of B₁ s) + B₁.equiv s ∈ LinearMap.range C₁.j := by
    rw [← map_add, B₁.mem_range_j]
    exact ⟨by simp [epsS1Of], fun a => by simp [epsS1Of]⟩
  have hk0 : C₁.k (B₁.equiv (epsS1Of B₁ s) + B₁.equiv s) = 0 :=
    LinearMap.mem_ker.mp (C₁.exact_jk.symm ▸ hsum)
  rw [map_add] at hk0
  exact eq_neg_of_add_eq_zero_left hk0

lemma eps1Of_mem_pageZ (r : ℕ) (e : C₁.E) (he : e ∈ pageZ C₁ r) :
    eps1Of B₁ e ∈ pageZ C₁ r := by
  obtain ⟨x, hx⟩ := he
  exact ⟨-x, by rw [map_neg, hx, eps1Of_k]⟩

lemma eps1Of_mem_pageB (r : ℕ) (e : C₁.E) (he : e ∈ pageB C₁ r) :
    eps1Of B₁ e ∈ pageB C₁ r := by
  obtain ⟨x, hx, rfl⟩ := he
  rw [eps1Of_j]
  exact ⟨x, hx, rfl⟩

def eps1PageZ (r : ℕ) : pageZ C₁ r →ₗ[K] pageZ C₁ r where
  toFun e := ⟨eps1Of B₁ e.1, eps1Of_mem_pageZ B₁ r e.1 e.2⟩
  map_add' _ _ := Subtype.ext (map_add (eps1Of B₁) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (eps1Of B₁) _ _)

def eps1Page (r : ℕ) : pageE C₁ r →ₗ[K] pageE C₁ r :=
  Submodule.liftQ ((pageB C₁ r).comap (pageZ C₁ r).subtype)
    (((pageB C₁ r).comap (pageZ C₁ r).subtype).mkQ.comp (eps1PageZ B₁ r))
    (fun e he => by
      show pageMk C₁ r ⟨eps1Of B₁ e.1, eps1Of_mem_pageZ B₁ r e.1 e.2⟩ = 0
      exact (pageMk_eq_zero_iff C₁ r _).mpr (eps1Of_mem_pageB B₁ r e.1 he))

lemma eps1Page_mk (r : ℕ) (e e' : pageZ C₁ r) (he' : e'.1 = eps1Of B₁ e.1) :
    eps1Page B₁ r (pageMk C₁ r e) = pageMk C₁ r e' := by
  change pageMk C₁ r ⟨eps1Of B₁ e.1, eps1Of_mem_pageZ B₁ r e.1 e.2⟩ = pageMk C₁ r e'
  congr 1
  exact Subtype.ext he'.symm

lemma tmul_mem_pageZ (r : ℕ) (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r) :
    e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageZ (tensorCoupleOf B₁ B₂) r := by
  obtain ⟨s₁, hs₁⟩ := B₁.equiv.surjective e₁.1
  obtain ⟨s₂, hs₂⟩ := (e2Of B₂).surjective e₂'.1
  have hz1 := (B₁.mem_pageZ r s₁).mp (hs₁.symm ▸ e₁.2)
  have hz2 := (e2Of_mem_pageZ B₂ r s₂).mp (hs₂.symm ▸ e₂'.2)
  rw [← hs₁, ← hs₂, mem_pageZ_exactCoupleOfBar, etotOf_symm_tmul, tensorToBar_tmul]
  intro t ht
  dsimp only
  rw [hz1 t ht, hz2 t ht]
  refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
  refine Prod.ext (funext fun b => by simp) ?_
  refine Prod.ext (funext fun a => by simp) ?_
  simp

lemma tmul_mem_pageB_left (r : ℕ) (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r)
    (hb1 : e₁.1 ∈ pageB C₁ r) :
    e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageB (tensorCoupleOf B₁ B₂) r := by
  obtain ⟨s₁, hs₁⟩ := B₁.equiv.surjective e₁.1
  obtain ⟨s₂, hs₂⟩ := (e2Of B₂).surjective e₂'.1
  obtain ⟨hhp, hhm, hu1, hw1⟩ := (B₁.mem_pageB r s₁).mp (hs₁.symm ▸ hb1)
  have hz2 := (e2Of_mem_pageZ B₂ r s₂).mp (hs₂.symm ▸ e₂'.2)
  rw [← hs₁, ← hs₂, mem_pageB_exactCoupleOfBar, etotOf_symm_tmul, tensorToBar_tmul]
  refine ⟨by simp [hhp, hhm], ?_, ?_⟩
  · intro t
    dsimp only
    refine Prod.ext (by simp [hu1]) (Prod.ext (by simp [hhp]) (Prod.ext (by simp [hhm]) ?_))
    refine Prod.ext (funext fun b => by simp [hu1]) ?_
    refine Prod.ext (funext fun a => ?_) ?_
    · apply Prod.ext (by simp [hu1])
      by_cases htr : t.val < r
      · simp [hz2 t htr]
      · simp [hw1 a.1 (by have := a.2; omega)]
    · apply Prod.ext (by simp [hu1])
      by_cases htr : t.val < r
      · simp [hu1, hz2 t htr]
      · simp [hu1, hw1 t (Nat.le_of_not_lt htr)]
  · intro t hrt
    dsimp only
    refine Prod.ext (by simp [hw1 t hrt])
      (Prod.ext (by simp [hhp]) (Prod.ext (by simp [hhm]) ?_))
    refine Prod.ext (funext fun b => by simp [hw1 t hrt]) ?_
    refine Prod.ext (funext fun a => by
      have ha : r ≤ a.1.val := by have := a.2; omega
      simp [hu1, hw1 a.1 ha]) ?_
    simp [hw1 t hrt]

lemma tmul_mem_pageB_right (r : ℕ) (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r)
    (hb2 : e₂'.1 ∈ pageB C₂ r) :
    e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageB (tensorCoupleOf B₁ B₂) r := by
  obtain ⟨s₁, hs₁⟩ := B₁.equiv.surjective e₁.1
  obtain ⟨s₂, hs₂⟩ := (e2Of B₂).surjective e₂'.1
  have hz1 := (B₁.mem_pageZ r s₁).mp (hs₁.symm ▸ e₁.2)
  obtain ⟨hh2, hu2, hw2⟩ := (e2Of_mem_pageB B₂ r s₂).mp (hs₂.symm ▸ hb2)
  rw [← hs₁, ← hs₂, mem_pageB_exactCoupleOfBar, etotOf_symm_tmul, tensorToBar_tmul]
  refine ⟨by simp [hh2], ?_, ?_⟩
  · intro t
    dsimp only
    refine Prod.ext (by simp [hh2]) (Prod.ext (by simp [hu2]) (Prod.ext (by simp [hu2]) ?_))
    refine Prod.ext (funext fun b => ?_) ?_
    · apply Prod.ext (by simp [hu2])
      by_cases htr : t.val < r
      · simp [hz1 t htr]
      · simp [hw2 b.1 (by have := b.2; omega)]
    · refine Prod.ext (funext fun a => by simp [hu2]) ?_
      apply Prod.ext (by simp [hu2])
      by_cases htr : t.val < r
      · simp [hz1 t htr, hu2]
      · simp [hw2 t (Nat.le_of_not_lt htr), hu2]
  · intro t hrt
    dsimp only
    refine Prod.ext (by simp [hh2])
      (Prod.ext (by simp [hw2 t hrt]) (Prod.ext (by simp [hw2 t hrt]) ?_))
    refine Prod.ext (funext fun b => by
      have hb : r ≤ b.1.val := by have := b.2; omega
      simp [hu2, hw2 b.1 hb]) ?_
    refine Prod.ext (funext fun a => by simp [hw2 t hrt]) ?_
    simp [hu2, hw2 t hrt]

def psiBilinZ (r : ℕ) : pageZ C₁ r →ₗ[K] pageZ C₂ r →ₗ[K] pageE (tensorCoupleOf B₁ B₂) r :=
  LinearMap.mk₂ K
    (fun e₁ e₂' =>
      pageMk (tensorCoupleOf B₁ B₂) r ⟨e₁.1 ⊗ₜ[K] e₂'.1, tmul_mem_pageZ B₁ B₂ r e₁ e₂'⟩)
    (fun e₁ e₁' e₂' => by
      rw [← pageMk_add]
      congr 1; exact Subtype.ext (TensorProduct.add_tmul e₁.1 e₁'.1 e₂'.1))
    (fun c e₁ e₂' => by
      rw [← pageMk_smul]
      congr 1)
    (fun e₁ e₂' e₂'' => by
      rw [← pageMk_add]
      congr 1; exact Subtype.ext (TensorProduct.tmul_add e₁.1 e₂'.1 e₂''.1))
    (fun c e₁ e₂' => by
      rw [← pageMk_smul]
      congr 1; exact Subtype.ext (TensorProduct.tmul_smul c e₁.1 e₂'.1))

def psiBilinR (r : ℕ) : pageZ C₁ r →ₗ[K] pageE C₂ r →ₗ[K] pageE (tensorCoupleOf B₁ B₂) r where
  toFun e₁ :=
    Submodule.liftQ ((pageB C₂ r).comap (pageZ C₂ r).subtype) (psiBilinZ B₁ B₂ r e₁)
      (fun e₂' he₂' => by
        show psiBilinZ B₁ B₂ r e₁ e₂' = 0
        exact (pageMk_eq_zero_iff (tensorCoupleOf B₁ B₂) r _).mpr
          (tmul_mem_pageB_right B₁ B₂ r e₁ e₂' he₂'))
  map_add' e₁ e₁' := by
    ext q₂
    refine Submodule.Quotient.induction_on _ q₂ (fun e₂' => ?_)
    change psiBilinZ B₁ B₂ r (e₁ + e₁') e₂' = psiBilinZ B₁ B₂ r e₁ e₂' + psiBilinZ B₁ B₂ r e₁' e₂'
    exact LinearMap.congr_fun (map_add (psiBilinZ B₁ B₂ r) e₁ e₁') e₂'
  map_smul' c e₁ := by
    ext q₂
    refine Submodule.Quotient.induction_on _ q₂ (fun e₂' => ?_)
    change psiBilinZ B₁ B₂ r (c • e₁) e₂' = c • psiBilinZ B₁ B₂ r e₁ e₂'
    exact LinearMap.congr_fun (map_smul (psiBilinZ B₁ B₂ r) c e₁) e₂'

def psiFwd (r : ℕ) :
    (pageE C₁ r ⊗[K] pageE C₂ r) →ₗ[K] pageE (tensorCoupleOf B₁ B₂) r :=
  TensorProduct.lift
    (Submodule.liftQ ((pageB C₁ r).comap (pageZ C₁ r).subtype) (psiBilinR B₁ B₂ r)
      (fun e₁ he₁ => by
        show psiBilinR B₁ B₂ r e₁ = 0
        ext q₂
        refine Submodule.Quotient.induction_on _ q₂ (fun e₂' => ?_)
        exact (pageMk_eq_zero_iff (tensorCoupleOf B₁ B₂) r _).mpr
          (tmul_mem_pageB_left B₁ B₂ r e₁ e₂' he₁)))

lemma psiFwd_tmul (r : ℕ) (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r)
    (h : e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageZ (tensorCoupleOf B₁ B₂) r) :
    psiFwd B₁ B₂ r (pageMk C₁ r e₁ ⊗ₜ[K] pageMk C₂ r e₂') =
      pageMk (tensorCoupleOf B₁ B₂) r ⟨e₁.1 ⊗ₜ[K] e₂'.1, h⟩ := rfl

def truncS1Of (r : ℕ) : S1 B₁.Hp B₁.Hm B₁.A →ₗ[K] S1 B₁.Hp B₁.Hm B₁.A where
  toFun s := (s.1, s.2.1, fun a => if r ≤ a.val then s.2.2 a else 0)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext a
    change (if r ≤ a.val then (x + y).2.2 a else 0) =
      (if r ≤ a.val then x.2.2 a else 0) + (if r ≤ a.val then y.2.2 a else 0)
    by_cases h : r ≤ a.val
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext a
    change (if r ≤ a.val then (c • x).2.2 a else 0) =
      c • (if r ≤ a.val then x.2.2 a else 0)
    by_cases h : r ≤ a.val
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, smul_zero]

def truncS2Of (r : ℕ) : S2 (H2Of B₂) B₂.A →ₗ[K] S2 (H2Of B₂) B₂.A where
  toFun s := (s.1, fun b => if r ≤ b.val then s.2 b else 0)
  map_add' x y := by
    refine Prod.ext rfl ?_
    funext b
    change (if r ≤ b.val then (x + y).2 b else 0) =
      (if r ≤ b.val then x.2 b else 0) + (if r ≤ b.val then y.2 b else 0)
    by_cases h : r ≤ b.val
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  map_smul' c x := by
    refine Prod.ext rfl ?_
    funext b
    change (if r ≤ b.val then (c • x).2 b else 0) =
      c • (if r ≤ b.val then x.2 b else 0)
    by_cases h : r ≤ b.val
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, smul_zero]

lemma truncS1Of_mem_Z (r : ℕ) (s₁ : S1 B₁.Hp B₁.Hm B₁.A) :
    B₁.equiv (truncS1Of B₁ r s₁) ∈ pageZ C₁ r :=
  (B₁.mem_pageZ r _).mpr (fun a ha => by
    have : ¬ (r ≤ a.val) := by omega
    simp [truncS1Of, this])

lemma truncS2Of_mem_Z (r : ℕ) (s₂ : S2 (H2Of B₂) B₂.A) :
    e2Of B₂ (truncS2Of B₂ r s₂) ∈ pageZ C₂ r :=
  (e2Of_mem_pageZ B₂ r _).mpr (fun b hb => by
    have : ¬ (r ≤ b.val) := by omega
    simp [truncS2Of, this])

def qS1Of (r : ℕ) : S1 B₁.Hp B₁.Hm B₁.A →ₗ[K] pageE C₁ r where
  toFun s₁ := pageMk C₁ r ⟨B₁.equiv (truncS1Of B₁ r s₁), truncS1Of_mem_Z B₁ r s₁⟩
  map_add' x y := by
    rw [← pageMk_add]
    congr 1; apply Subtype.ext
    change B₁.equiv (truncS1Of B₁ r (x + y)) =
      B₁.equiv (truncS1Of B₁ r x) + B₁.equiv (truncS1Of B₁ r y)
    rw [map_add, map_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← pageMk_smul]
    congr 1; apply Subtype.ext
    change B₁.equiv (truncS1Of B₁ r (c • x)) = c • B₁.equiv (truncS1Of B₁ r x)
    rw [map_smul, map_smul]

def qS2Of (r : ℕ) : S2 (H2Of B₂) B₂.A →ₗ[K] pageE C₂ r where
  toFun s₂ := pageMk C₂ r ⟨e2Of B₂ (truncS2Of B₂ r s₂), truncS2Of_mem_Z B₂ r s₂⟩
  map_add' x y := by
    rw [← pageMk_add]
    congr 1; apply Subtype.ext
    change e2Of B₂ (truncS2Of B₂ r (x + y)) =
      e2Of B₂ (truncS2Of B₂ r x) + e2Of B₂ (truncS2Of B₂ r y)
    rw [map_add, map_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← pageMk_smul]
    congr 1; apply Subtype.ext
    change e2Of B₂ (truncS2Of B₂ r (c • x)) = c • e2Of B₂ (truncS2Of B₂ r x)
    rw [map_smul, map_smul]

lemma qS1Of_eq (r : ℕ) (s₁ : S1 B₁.Hp B₁.Hm B₁.A) (hs₁ : B₁.equiv s₁ ∈ pageZ C₁ r) :
    qS1Of B₁ r s₁ = pageMk C₁ r ⟨B₁.equiv s₁, hs₁⟩ := by
  have hz1 := (B₁.mem_pageZ r s₁).mp hs₁
  change pageMk C₁ r _ = pageMk C₁ r _
  rw [pageMk_eq_iff]
  dsimp only
  rw [← map_sub, B₁.mem_pageB]
  refine ⟨by simp [truncS1Of], by simp [truncS1Of], fun a => ?_, fun a ha => ?_⟩
  · dsimp [truncS1Of]
    by_cases h : r ≤ a.val
    · simp [h]
    · simp [h, hz1 a (by omega)]
  · simp [truncS1Of, ha]

lemma qS2Of_eq (r : ℕ) (s₂ : S2 (H2Of B₂) B₂.A) (hs₂ : e2Of B₂ s₂ ∈ pageZ C₂ r) :
    qS2Of B₂ r s₂ = pageMk C₂ r ⟨e2Of B₂ s₂, hs₂⟩ := by
  have hz2 := (e2Of_mem_pageZ B₂ r s₂).mp hs₂
  change pageMk C₂ r _ = pageMk C₂ r _
  rw [pageMk_eq_iff]
  dsimp only
  rw [← map_sub, e2Of_mem_pageB]
  refine ⟨by simp [truncS2Of], fun b => ?_, fun b hb => ?_⟩
  · dsimp [truncS2Of]
    by_cases h : r ≤ b.val
    · simp [h]
    · simp [h, hz2 b (by omega)]
  · simp [truncS2Of, hb]

def truncBarOf (r : ℕ) :
    ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A →ₗ[K]
      ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A where
  toFun hP := (hP.1, fun t => if r ≤ t.val then hP.2 t else 0)
  map_add' x y := by
    refine Prod.ext rfl ?_
    funext t
    change (if r ≤ t.val then (x + y).2 t else 0) =
      (if r ≤ t.val then x.2 t else 0) + (if r ≤ t.val then y.2 t else 0)
    by_cases h : r ≤ t.val
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  map_smul' c x := by
    refine Prod.ext rfl ?_
    funext t
    change (if r ≤ t.val then (c • x).2 t else 0) =
      c • (if r ≤ t.val then x.2 t else 0)
    by_cases h : r ≤ t.val
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, smul_zero]

def psiInv (r : ℕ) :
    pageE (tensorCoupleOf B₁ B₂) r →ₗ[K] (pageE C₁ r ⊗[K] pageE C₂ r) :=
  Submodule.liftQ ((pageB (tensorCoupleOf B₁ B₂) r).comap (pageZ (tensorCoupleOf B₁ B₂) r).subtype)
    (((TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r)).comp
      (barToTensor.comp ((truncBarOf B₁ B₂ r).comp (etotOf B₁ B₂).symm.toLinearMap))).comp
        (pageZ (tensorCoupleOf B₁ B₂) r).subtype)
    (fun e he => by
      show TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r)
        (barToTensor (truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm e.1))) = 0
      obtain ⟨hh, hu, hw⟩ := (mem_pageB_exactCoupleOfBar (etotOf B₁ B₂) r e.1).mp he
      have htr0 : truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm e.1) = 0 := by
        refine Prod.ext hh ?_
        funext t
        change (if r ≤ t.val then ((etotOf B₁ B₂).symm e.1).2 t else 0) = 0
        by_cases hrt : r ≤ t.val
        · rw [if_pos hrt]
          exact Prod.ext (hu t) (hw t hrt)
        · rw [if_neg hrt]
      rw [htr0, map_zero, map_zero])

lemma psiInv_psiFwd (r : ℕ) (z : pageE C₁ r ⊗[K] pageE C₂ r) :
    psiInv B₁ B₂ r (psiFwd B₁ B₂ r z) = z := by
  have hcomp : (psiInv B₁ B₂ r).comp (psiFwd B₁ B₂ r) = LinearMap.id := by
    apply TensorProduct.ext'
    intro q₁ q₂
    refine Submodule.Quotient.induction_on _ q₁ (fun e₁ => ?_)
    refine Submodule.Quotient.induction_on _ q₂ (fun e₂' => ?_)
    obtain ⟨s₁, hs₁⟩ := B₁.equiv.surjective e₁.1
    obtain ⟨s₂, hs₂⟩ := (e2Of B₂).surjective e₂'.1
    let s₁' := truncS1Of B₁ r s₁
    let s₂' := truncS2Of B₂ r s₂
    have he1_eq : pageMk C₁ r e₁ = pageMk C₁ r ⟨B₁.equiv s₁', truncS1Of_mem_Z B₁ r s₁⟩ := by
      have he1' : e₁ = ⟨B₁.equiv s₁, hs₁.symm ▸ e₁.2⟩ := Subtype.ext hs₁.symm
      rw [he1', ← qS1Of_eq B₁ r s₁ (hs₁.symm ▸ e₁.2)]
      rfl
    have he2_eq : pageMk C₂ r e₂' = pageMk C₂ r ⟨e2Of B₂ s₂', truncS2Of_mem_Z B₂ r s₂⟩ := by
      have he2' : e₂' = ⟨e2Of B₂ s₂, hs₂.symm ▸ e₂'.2⟩ := Subtype.ext hs₂.symm
      rw [he2', ← qS2Of_eq B₂ r s₂ (hs₂.symm ▸ e₂'.2)]
      rfl
    change psiInv B₁ B₂ r (psiFwd B₁ B₂ r (pageMk C₁ r e₁ ⊗ₜ[K] pageMk C₂ r e₂')) =
      pageMk C₁ r e₁ ⊗ₜ[K] pageMk C₂ r e₂'
    rw [he1_eq, he2_eq, psiFwd_tmul B₁ B₂ r _ _ (tmul_mem_pageZ B₁ B₂ r _ _)]
    change TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r)
      (barToTensor (truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm (B₁.equiv s₁' ⊗ₜ[K] e2Of B₂ s₂')))) = _
    rw [etotOf_symm_tmul]
    have hfix : truncBarOf B₁ B₂ r (tensorToBar (s₁' ⊗ₜ[K] s₂')) = tensorToBar (s₁' ⊗ₜ[K] s₂') := by
      refine Prod.ext rfl ?_
      funext t
      change (if r ≤ t.val then (tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t else 0) =
        (tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t
      by_cases hrt : r ≤ t.val
      · rw [if_pos hrt]
      · rw [if_neg hrt, tensorToBar_tmul]
        have hs1t : s₁'.2.2 t = 0 := by
          change (if r ≤ t.val then s₁.2.2 t else 0) = 0; rw [if_neg hrt]
        have hs2t : s₂'.2 t = 0 := by
          change (if r ≤ t.val then s₂.2 t else 0) = 0; rw [if_neg hrt]
        dsimp only
        rw [hs1t, hs2t]
        refine Prod.ext ?_ ?_
        · refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
            (Prod.ext (funext fun b => Prod.ext (by simp) (by simp))
              (Prod.ext (funext fun a => Prod.ext (by simp) (by simp))
                (Prod.ext (by simp) (by simp))))))
        · refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
            (Prod.ext (funext fun b => Prod.ext (by simp) (by simp))
              (Prod.ext (funext fun a => Prod.ext (by simp) (by simp))
                (Prod.ext (by simp) (by simp))))))
    rw [hfix, barToTensor_tensorToBar, TensorProduct.map_tmul,
      qS1Of_eq B₁ r s₁' (truncS1Of_mem_Z B₁ r s₁),
      qS2Of_eq B₂ r s₂' (truncS2Of_mem_Z B₂ r s₂)]
  exact LinearMap.congr_fun hcomp z

lemma truncS1Of_inHp (r : ℕ) : (truncS1Of B₁ r).comp (inHp (K := K)) = inHp := by
  apply LinearMap.ext; intro x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext a; simp [truncS1Of, inHp]

lemma truncS1Of_inHm (r : ℕ) : (truncS1Of B₁ r).comp (inHm (K := K)) = inHm := by
  apply LinearMap.ext; intro x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext a; simp [truncS1Of, inHm]

lemma truncS2Of_inH2 (r : ℕ) : (truncS2Of B₂ r).comp (inH2 (K := K)) = inH2 := by
  apply LinearMap.ext; intro y
  refine Prod.ext rfl ?_
  funext b; simp [truncS2Of, inH2]

lemma truncS1Of_inA1 (r : ℕ) (a : Fin R) (ha : r ≤ a.val) :
    (truncS1Of B₁ r).comp (inA1 (K := K) a) = inA1 a := by
  apply LinearMap.ext; intro x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i; dsimp [truncS1Of, inA1]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · simp [Pi.single_eq_of_ne hi]

lemma truncS1Of_inW1 (r : ℕ) (a : Fin R) (ha : r ≤ a.val) :
    (truncS1Of B₁ r).comp (inW1 (K := K) a) = inW1 a := by
  apply LinearMap.ext; intro x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i; dsimp [truncS1Of, inW1]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · simp [Pi.single_eq_of_ne hi]

lemma truncS2Of_inA2 (r : ℕ) (b : Fin R) (hb : r ≤ b.val) :
    (truncS2Of B₂ r).comp (inA2 (K := K) b) = inA2 b := by
  apply LinearMap.ext; intro y
  refine Prod.ext rfl ?_
  funext i; dsimp [truncS2Of, inA2]
  by_cases hi : i = b
  · subst hi; simp [hb]
  · simp [Pi.single_eq_of_ne hi]

lemma truncS2Of_inW2 (r : ℕ) (b : Fin R) (hb : r ≤ b.val) :
    (truncS2Of B₂ r).comp (inW2 (K := K) b) = inW2 b := by
  apply LinearMap.ext; intro y
  refine Prod.ext rfl ?_
  funext i; dsimp [truncS2Of, inW2]
  by_cases hi : i = b
  · subst hi; simp [hb]
  · simp [Pi.single_eq_of_ne hi]

lemma trunc_barToTensor_truncBar (r : ℕ)
    (w : ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A) :
    TensorProduct.map (truncS1Of B₁ r) (truncS2Of B₂ r) (barToTensor (truncBarOf B₁ B₂ r w)) =
      barToTensor (truncBarOf B₁ B₂ r w) := by
  rw [barToTensor_apply]
  simp only [map_add, map_sum, map_comp_apply, truncS1Of_inHp, truncS1Of_inHm, truncS2Of_inH2]
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change TensorProduct.map (truncS1Of B₁ r) (truncS2Of B₂ r)
      (barToTensorAt t (if r ≤ t.val then w.2 t else 0)) =
    barToTensorAt t (if r ≤ t.val then w.2 t else 0)
  by_cases hrt : r ≤ t.val
  · rw [if_pos hrt, barToTensorAt_apply]
    simp only [map_add, map_sub, map_sum, map_comp_apply,
      truncS1Of_inHp, truncS1Of_inHm, truncS2Of_inH2,
      truncS1Of_inA1 B₁ r t hrt, truncS1Of_inW1 B₁ r t hrt,
      truncS2Of_inA2 B₂ r t hrt, truncS2Of_inW2 B₂ r t hrt]
    have hB_A2 : ∀ b : { b : Fin R // t.val < b.val },
        (truncS2Of B₂ r).comp (inA2 (K := K) b.1) = inA2 b.1 :=
      fun b => truncS2Of_inA2 B₂ r b.1 (by have := b.2; omega)
    have hB_W2 : ∀ b : { b : Fin R // t.val < b.val },
        (truncS2Of B₂ r).comp (inW2 (K := K) b.1) = inW2 b.1 :=
      fun b => truncS2Of_inW2 B₂ r b.1 (by have := b.2; omega)
    have hA_A1 : ∀ a : { a : Fin R // t.val < a.val },
        (truncS1Of B₁ r).comp (inA1 (K := K) a.1) = inA1 a.1 :=
      fun a => truncS1Of_inA1 B₁ r a.1 (by have := a.2; omega)
    have hA_W1 : ∀ a : { a : Fin R // t.val < a.val },
        (truncS1Of B₁ r).comp (inW1 (K := K) a.1) = inW1 a.1 :=
      fun a => truncS1Of_inW1 B₁ r a.1 (by have := a.2; omega)
    simp only [hB_A2, hB_W2, hA_A1, hA_W1]
  · rw [if_neg hrt, map_zero, map_zero]

def mapTruncZOf (r : ℕ) :
    (S1 B₁.Hp B₁.Hm B₁.A ⊗[K] S2 (H2Of B₂) B₂.A) →ₗ[K] pageZ (tensorCoupleOf B₁ B₂) r :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun s₁ s₂ =>
      ⟨B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂),
        tmul_mem_pageZ B₁ B₂ r
          ⟨B₁.equiv (truncS1Of B₁ r s₁), truncS1Of_mem_Z B₁ r s₁⟩
          ⟨e2Of B₂ (truncS2Of B₂ r s₂), truncS2Of_mem_Z B₂ r s₂⟩⟩)
    (fun s₁ s₁' s₂ => Subtype.ext (by
      change B₁.equiv (truncS1Of B₁ r (s₁ + s₁')) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂) =
        B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂) +
        B₁.equiv (truncS1Of B₁ r s₁') ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂)
      simp only [map_add, TensorProduct.add_tmul]))
    (fun c s₁ s₂ => Subtype.ext (by
      change B₁.equiv (truncS1Of B₁ r (c • s₁)) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂) =
        c • (B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂))
      rw [map_smul, map_smul, TensorProduct.smul_tmul']))
    (fun s₁ s₂ s₂' => Subtype.ext (by
      change B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r (s₂ + s₂')) =
        B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂) +
        B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂')
      simp only [map_add, TensorProduct.tmul_add]))
    (fun c s₁ s₂ => Subtype.ext (by
      change B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r (c • s₂)) =
        c • (B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂))
      rw [map_smul, map_smul, TensorProduct.tmul_smul])))

lemma psiFwd_qS (r : ℕ) (z : S1 B₁.Hp B₁.Hm B₁.A ⊗[K] S2 (H2Of B₂) B₂.A) :
    psiFwd B₁ B₂ r (TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r) z) =
      pageMk (tensorCoupleOf B₁ B₂) r (mapTruncZOf B₁ B₂ r z) := by
  have hcomp : (psiFwd B₁ B₂ r).comp (TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r)) =
      ((pageB (tensorCoupleOf B₁ B₂) r).comap
        (pageZ (tensorCoupleOf B₁ B₂) r).subtype).mkQ.comp (mapTruncZOf B₁ B₂ r) := by
    apply TensorProduct.ext'
    intro s₁ s₂
    change psiFwd B₁ B₂ r (qS1Of B₁ r s₁ ⊗ₜ[K] qS2Of B₂ r s₂) =
      pageMk (tensorCoupleOf B₁ B₂) r (mapTruncZOf B₁ B₂ r (s₁ ⊗ₜ[K] s₂))
    rw [show mapTruncZOf B₁ B₂ r (s₁ ⊗ₜ[K] s₂) =
      ⟨B₁.equiv (truncS1Of B₁ r s₁) ⊗ₜ[K] e2Of B₂ (truncS2Of B₂ r s₂),
        tmul_mem_pageZ B₁ B₂ r
          ⟨B₁.equiv (truncS1Of B₁ r s₁), truncS1Of_mem_Z B₁ r s₁⟩
          ⟨e2Of B₂ (truncS2Of B₂ r s₂), truncS2Of_mem_Z B₂ r s₂⟩⟩ from
      TensorProduct.lift.tmul s₁ s₂]
    exact psiFwd_tmul B₁ B₂ r _ _ _
  exact LinearMap.congr_fun hcomp z

lemma mapTruncZOf_val (r : ℕ) (z : S1 B₁.Hp B₁.Hm B₁.A ⊗[K] S2 (H2Of B₂) B₂.A) :
    (mapTruncZOf B₁ B₂ r z).1 =
      TensorProduct.congr B₁.equiv (e2Of B₂)
        (TensorProduct.map (truncS1Of B₁ r) (truncS2Of B₂ r) z) := by
  have hcomp : (pageZ (tensorCoupleOf B₁ B₂) r).subtype.comp (mapTruncZOf B₁ B₂ r) =
      (TensorProduct.congr B₁.equiv (e2Of B₂)).toLinearMap.comp
        (TensorProduct.map (truncS1Of B₁ r) (truncS2Of B₂ r)) := by
    apply TensorProduct.ext'
    intro s₁ s₂
    change (mapTruncZOf B₁ B₂ r (s₁ ⊗ₜ[K] s₂)).1 =
      TensorProduct.congr B₁.equiv (e2Of B₂) (truncS1Of B₁ r s₁ ⊗ₜ[K] truncS2Of B₂ r s₂)
    simp [mapTruncZOf, TensorProduct.congr_tmul]
    rfl
  exact LinearMap.congr_fun hcomp z

lemma psiFwd_psiInv (r : ℕ) (q : pageE (tensorCoupleOf B₁ B₂) r) :
    psiFwd B₁ B₂ r (psiInv B₁ B₂ r q) = q := by
  refine Submodule.Quotient.induction_on _ q (fun e => ?_)
  change psiFwd B₁ B₂ r (TensorProduct.map (qS1Of B₁ r) (qS2Of B₂ r)
    (barToTensor (truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm e.1)))) =
      pageMk (tensorCoupleOf B₁ B₂) r e
  rw [psiFwd_qS, pageMk_eq_iff]
  let eVal : C₁.E ⊗[K] C₂.E := e.1
  let mVal : C₁.E ⊗[K] C₂.E :=
    (mapTruncZOf B₁ B₂ r (barToTensor (truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm eVal)))).1
  have h1 : mVal = etotOf B₁ B₂ (truncBarOf B₁ B₂ r ((etotOf B₁ B₂).symm eVal)) := by
    dsimp only [mVal]
    rw [mapTruncZOf_val, trunc_barToTensor_truncBar]
    rfl
  change mVal - eVal ∈ pageB (tensorCoupleOf B₁ B₂) r
  rw [h1]
  have heZ := (mem_pageZ_exactCoupleOfBar (etotOf B₁ B₂) r eVal).mp e.2
  rw [mem_pageB_exactCoupleOfBar, map_sub, LinearEquiv.symm_apply_apply]
  refine ⟨sub_self _, fun t => ?_, fun t hrt => ?_⟩
  · change (if r ≤ t.val then ((etotOf B₁ B₂).symm eVal).2 t else 0).1 -
      (((etotOf B₁ B₂).symm eVal).2 t).1 = 0
    by_cases h : r ≤ t.val
    · rw [if_pos h, sub_self]
    · rw [if_neg h, heZ t (by omega), Prod.fst_zero, sub_self]
  · change (if r ≤ t.val then ((etotOf B₁ B₂).symm eVal).2 t else 0).2 -
      (((etotOf B₁ B₂).symm eVal).2 t).2 = 0
    rw [if_pos hrt, sub_self]

def psiEquiv (r : ℕ) :
    (pageE C₁ r ⊗[K] pageE C₂ r) ≃ₗ[K] pageE (tensorCoupleOf B₁ B₂) r :=
  LinearEquiv.ofLinearMap (psiFwd B₁ B₂ r) (psiInv B₁ B₂ r)
    (LinearMap.ext (psiFwd_psiInv B₁ B₂ r))
    (LinearMap.ext (psiInv_psiFwd B₁ B₂ r))

lemma leibniz_reassoc {M : Type*} [AddCommGroup M]
    (a b c d e f g h i : M) :
    a + b - c + d + e + f + -g + (h + i) =
      (a + (f + h) + d) + (b - c + (-g + i) + e) := by abel

lemma leibniz_S1_S2 (r : ℕ) (hr : r < R)
    (s₁ : S1 B₁.Hp B₁.Hm B₁.A) (s₂ : S2 (H2Of B₂) B₂.A) :
    let rFin : Fin R := ⟨r, hr⟩
    let s₁' := truncS1Of B₁ r s₁
    let s₂' := truncS2Of B₂ r s₂
    barToTensorAt rFin (0, ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 rFin).1) =
      inW1 (K := K) rFin (s₁'.2.2 rFin).1 ⊗ₜ[K] s₂' +
      epsS1Of B₁ s₁' ⊗ₜ[K] inW2 (K := K) rFin (s₂'.2 rFin).1 := by
  intro rFin s₁' s₂'
  have hs2'_expand : s₂' = inH2 (K := K) s₂'.1 +
      (inA2 (K := K) rFin (s₂'.2 rFin).1 + inW2 (K := K) rFin (s₂'.2 rFin).2) +
      ∑ b : { b : Fin R // rFin.val < b.val },
        (inA2 (K := K) b.1 (s₂'.2 b.1).1 + inW2 (K := K) b.1 (s₂'.2 b.1).2) := by
    conv_lhs => rw [s2_decomp (K := K) s₂']
    rw [add_assoc]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
    congr 1
    have hsub :
        (∑ b ∈ Finset.univ.filter (fun b : Fin R => rFin.val < b.val),
          (inA2 (K := K) (H₂ := H2Of B₂) b (s₂'.2 b).1 +
            inW2 (K := K) (H₂ := H2Of B₂) b (s₂'.2 b).2)) =
        ∑ b : { b : Fin R // rFin.val < b.val },
          (inA2 (K := K) (H₂ := H2Of B₂) b.1 (s₂'.2 b.1).1 +
            inW2 (K := K) (H₂ := H2Of B₂) b.1 (s₂'.2 b.1).2) :=
      Finset.sum_subtype (Finset.univ.filter (fun b : Fin R => rFin.val < b.val))
        (fun _ => by simp)
        (fun b => inA2 (K := K) (H₂ := H2Of B₂) b (s₂'.2 b).1 +
          inW2 (K := K) (H₂ := H2Of B₂) b (s₂'.2 b).2)
    rw [← hsub]
    symm
    refine Finset.sum_subset (fun b hb => ?_) (fun b hb hnot => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [Finset.mem_erase]
      exact ⟨fun heq => by rw [heq] at hb; omega, Finset.mem_univ b⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hne : b.val ≠ r := fun heq => (Finset.mem_erase.mp hb).1 (Fin.ext heq)
      have hlt : ¬ (r ≤ b.val) := by dsimp [rFin] at hnot; omega
      have h0 : s₂'.2 b = 0 := by dsimp [s₂', truncS2Of]; simp [hlt]
      simp [h0]
  have hεs1'_expand : epsS1Of B₁ s₁' = inHp (K := K) s₁'.1 - inHm (K := K) s₁'.2.1 +
      (-(inA1 (K := K) rFin (s₁'.2.2 rFin).1) + inW1 (K := K) rFin (s₁'.2.2 rFin).2) +
      ∑ a : { a : Fin R // rFin.val < a.val },
        (-(inA1 (K := K) a.1 (s₁'.2.2 a.1).1) + inW1 (K := K) a.1 (s₁'.2.2 a.1).2) := by
    conv_lhs => rw [s1_decomp (K := K) (epsS1Of B₁ s₁')]
    dsimp only [epsS1Of, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_neg, ← sub_eq_add_neg]
    rw [add_assoc]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
    congr 1
    have hsub :
        (∑ a ∈ Finset.univ.filter (fun a : Fin R => rFin.val < a.val),
          (-(inA1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a (s₁'.2.2 a).1) +
            inW1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a (s₁'.2.2 a).2)) =
        ∑ a : { a : Fin R // rFin.val < a.val },
          (-(inA1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a.1 (s₁'.2.2 a.1).1) +
            inW1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a.1 (s₁'.2.2 a.1).2) :=
      Finset.sum_subtype (Finset.univ.filter (fun a : Fin R => rFin.val < a.val))
        (fun _ => by simp)
        (fun a => -(inA1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a (s₁'.2.2 a).1) +
          inW1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) a (s₁'.2.2 a).2)
    rw [← hsub]
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_erase]
      exact ⟨fun heq => by rw [heq] at ha; omega, Finset.mem_univ a⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hne : a.val ≠ r := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
      have hlt : ¬ (r ≤ a.val) := by dsimp [rFin] at hnot; omega
      have h0 : s₁'.2.2 a = 0 := by dsimp [s₁', truncS1Of]; simp [hlt]
      simp [h0]
  have htmul1 : inW1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) rFin (s₁'.2.2 rFin).1 ⊗ₜ[K] s₂' =
      inW1 (K := K) rFin (s₁'.2.2 rFin).1 ⊗ₜ[K]
        (inH2 (K := K) s₂'.1 +
          (inA2 (K := K) rFin (s₂'.2 rFin).1 + inW2 (K := K) rFin (s₂'.2 rFin).2) +
          ∑ b : { b : Fin R // rFin.val < b.val },
            (inA2 (K := K) b.1 (s₂'.2 b.1).1 + inW2 (K := K) b.1 (s₂'.2 b.1).2)) :=
    congrArg (fun v => inW1 (K := K) rFin (s₁'.2.2 rFin).1 ⊗ₜ[K] v) hs2'_expand
  have htmul2 : epsS1Of B₁ s₁' ⊗ₜ[K] inW2 (K := K) (H₂ := H2Of B₂) rFin (s₂'.2 rFin).1 =
      (inHp (K := K) s₁'.1 - inHm (K := K) s₁'.2.1 +
        (-(inA1 (K := K) rFin (s₁'.2.2 rFin).1) + inW1 (K := K) rFin (s₁'.2.2 rFin).2) +
        ∑ a : { a : Fin R // rFin.val < a.val },
          (-(inA1 (K := K) a.1 (s₁'.2.2 a.1).1) + inW1 (K := K) a.1 (s₁'.2.2 a.1).2)) ⊗ₜ[K]
        inW2 (K := K) rFin (s₂'.2 rFin).1 :=
    congrArg (fun u => u ⊗ₜ[K] inW2 (K := K) rFin (s₂'.2 rFin).1) hεs1'_expand
  rw [htmul1, htmul2, barToTensorAt_apply, tensorToBar_tmul]
  dsimp only
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, zero_add, add_zero, zero_sub,
    map_neg, map_add, TensorProduct.map_tmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.neg_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact leibniz_reassoc _ _ _ _ _ _ _ _ _

lemma leibniz_E1_E2 (r : ℕ)
    (s₁ : S1 B₁.Hp B₁.Hm B₁.A) (s₂ : S2 (H2Of B₂) B₂.A) :
    let s₁' := truncS1Of B₁ r s₁
    let s₂' := truncS2Of B₂ r s₂
    etotOf B₁ B₂ (0, fun t =>
        (0, if t.val = r then ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t).1 else 0)) =
      B₁.equiv (0, 0, fun a => (0, if a.val = r then (s₁'.2.2 a).1 else 0)) ⊗ₜ[K] e2Of B₂ s₂' +
      B₁.equiv (epsS1Of B₁ s₁') ⊗ₜ[K]
        e2Of B₂ (0, fun b => (0, if b.val = r then (s₂'.2 b).1 else 0)) := by
  intro s₁' s₂'
  by_cases hr : r < R
  · let rFin : Fin R := ⟨r, hr⟩
    have hLHS_bar :
        (((0 : ProdH K B₁.Hp B₁.Hm (H2Of B₂)),
          fun t : Fin R =>
            ((0 : ProdBar K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A t),
              if t.val = r then ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t).1 else 0)) :
          ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A) =
          ((0 : ProdH K B₁.Hp B₁.Hm (H2Of B₂)),
            Pi.single rFin (0, ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 rFin).1)) := by
      refine Prod.ext rfl ?_
      funext t
      dsimp only
      by_cases ht : t = rFin
      · subst ht
        rw [Pi.single_eq_same, if_pos rfl]
      · have hne : t.val ≠ r := fun heq => ht (Fin.ext heq)
        rw [Pi.single_eq_of_ne ht, if_neg hne]
        rfl
    refine (congrArg (etotOf B₁ B₂) hLHS_bar).trans ?_
    have hLHS_val :
        etotOf B₁ B₂ (0, Pi.single rFin (0, ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 rFin).1)) =
          TensorProduct.congr B₁.equiv (e2Of B₂)
            (barToTensorAt rFin (0, ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 rFin).1)) := by
      change TensorProduct.congr B₁.equiv (e2Of B₂) (barToTensor _) = _
      congr 1
      rw [barToTensor_apply]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single rFin]
      · rw [Pi.single_eq_same]
      · intro t _ ht; rw [Pi.single_eq_of_ne ht, map_zero]
      · intro h; exact False.elim (h (Finset.mem_univ rFin))
    rw [hLHS_val]
    have hd1_eq :
        ((0, 0, fun a : Fin R => (0, if a.val = r then (s₁'.2.2 a).1 else 0)) :
          S1 B₁.Hp B₁.Hm B₁.A) =
          inW1 (K := K) (Hp₁ := B₁.Hp) (Hm₁ := B₁.Hm) rFin (s₁'.2.2 rFin).1 := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext a; dsimp [inW1]
      by_cases ha : a = rFin
      · subst ha; simp [rFin]
      · have hne : a.val ≠ r := fun heq => ha (Fin.ext heq)
        simp [hne, Pi.single_eq_of_ne ha]
    have hd2_eq :
        ((0, fun b : Fin R => (0, if b.val = r then (s₂'.2 b).1 else 0)) :
          S2 (H2Of B₂) B₂.A) =
          inW2 (K := K) (H₂ := H2Of B₂) rFin (s₂'.2 rFin).1 := by
      refine Prod.ext rfl ?_
      funext b; dsimp [inW2]
      by_cases hb : b = rFin
      · subst hb; simp [rFin]
      · have hne : b.val ≠ r := fun heq => hb (Fin.ext heq)
        simp [hne, Pi.single_eq_of_ne hb]
    rw [hd1_eq, hd2_eq]
    have hRHS_congr :
        B₁.equiv (inW1 (K := K) rFin (s₁'.2.2 rFin).1) ⊗ₜ[K] e2Of B₂ s₂' +
        B₁.equiv (epsS1Of B₁ s₁') ⊗ₜ[K] e2Of B₂ (inW2 (K := K) rFin (s₂'.2 rFin).1) =
          TensorProduct.congr B₁.equiv (e2Of B₂)
            (inW1 (K := K) rFin (s₁'.2.2 rFin).1 ⊗ₜ[K] s₂' +
             epsS1Of B₁ s₁' ⊗ₜ[K] inW2 (K := K) rFin (s₂'.2 rFin).1) := by
      rw [map_add, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    rw [hRHS_congr]
    exact congrArg (TensorProduct.congr B₁.equiv (e2Of B₂)) (leibniz_S1_S2 B₁ B₂ r hr s₁ s₂)
  · have hge : R ≤ r := Nat.le_of_not_lt hr
    have hLHS0 :
        (0, fun t : Fin R =>
          (0, if t.val = r then ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t).1 else 0)) =
          (0 : ProdTotal K B₁.Hp B₁.Hm B₁.A (H2Of B₂) B₂.A) := by
      refine Prod.ext rfl ?_
      funext t
      dsimp only
      have hne : t.val ≠ r := by omega
      rw [if_neg hne]
      rfl
    have hd1_0 :
        (0, 0, fun a : Fin R => (0, if a.val = r then (s₁'.2.2 a).1 else 0)) =
          (0 : S1 B₁.Hp B₁.Hm B₁.A) := by
      refine Prod.ext rfl (Prod.ext rfl ?_); funext a
      have hne : a.val ≠ r := by omega
      simp [hne]
    have hd2_0 :
        (0, fun b : Fin R => (0, if b.val = r then (s₂'.2 b).1 else 0)) =
          (0 : S2 (H2Of B₂) B₂.A) := by
      refine Prod.ext rfl ?_; funext b
      have hne : b.val ≠ r := by omega
      simp [hne]
    rw [hLHS0, hd1_0, hd2_0, map_zero, map_zero, map_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

lemma psiFwd_leibniz (r : ℕ) :
    (pageDiff (tensorCoupleOf B₁ B₂) r).comp (psiFwd B₁ B₂ r) =
      (psiFwd B₁ B₂ r).comp
        (TensorProduct.map (pageDiff C₁ r) (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
          TensorProduct.map (eps1Page B₁ r) (pageDiff C₂ r)) := by
  apply TensorProduct.ext'
  intro q₁ q₂
  refine Submodule.Quotient.induction_on _ q₁ (fun e₁ => ?_)
  refine Submodule.Quotient.induction_on _ q₂ (fun e₂' => ?_)
  obtain ⟨s₁, hs₁⟩ := B₁.equiv.surjective e₁.1
  obtain ⟨s₂, hs₂⟩ := (e2Of B₂).surjective e₂'.1
  let s₁' := truncS1Of B₁ r s₁
  let s₂' := truncS2Of B₂ r s₂
  have hs1'_Z : B₁.equiv s₁' ∈ pageZ C₁ r := truncS1Of_mem_Z B₁ r s₁
  have hs2'_Z : e2Of B₂ s₂' ∈ pageZ C₂ r := truncS2Of_mem_Z B₂ r s₂
  have he1_eq : pageMk C₁ r e₁ = pageMk C₁ r ⟨B₁.equiv s₁', hs1'_Z⟩ := by
    have he1' : e₁ = ⟨B₁.equiv s₁, hs₁.symm ▸ e₁.2⟩ := Subtype.ext hs₁.symm
    rw [he1', ← qS1Of_eq B₁ r s₁ (hs₁.symm ▸ e₁.2)]
    rfl
  have he2_eq : pageMk C₂ r e₂' = pageMk C₂ r ⟨e2Of B₂ s₂', hs2'_Z⟩ := by
    have he2' : e₂' = ⟨e2Of B₂ s₂, hs₂.symm ▸ e₂'.2⟩ := Subtype.ext hs₂.symm
    rw [he2', ← qS2Of_eq B₂ r s₂ (hs₂.symm ▸ e₂'.2)]
    rfl
  change pageDiff (tensorCoupleOf B₁ B₂) r
      (psiFwd B₁ B₂ r (pageMk C₁ r e₁ ⊗ₜ[K] pageMk C₂ r e₂')) =
    psiFwd B₁ B₂ r
      ((TensorProduct.map (pageDiff C₁ r) (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
        TensorProduct.map (eps1Page B₁ r) (pageDiff C₂ r))
        (pageMk C₁ r e₁ ⊗ₜ[K] pageMk C₂ r e₂'))
  rw [he1_eq, he2_eq]
  have hLHS : pageDiff (tensorCoupleOf B₁ B₂) r
      (psiFwd B₁ B₂ r (pageMk C₁ r ⟨B₁.equiv s₁', hs1'_Z⟩ ⊗ₜ[K]
        pageMk C₂ r ⟨e2Of B₂ s₂', hs2'_Z⟩)) =
      pageMk (tensorCoupleOf B₁ B₂) r
        ⟨etotOf B₁ B₂ (0, fun t =>
          (0, if t.val = r then ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t).1 else 0)),
          (mem_pageZ_exactCoupleOfBar (etotOf B₁ B₂) r _).mpr
            (fun _ _ => by rw [LinearEquiv.symm_apply_apply])⟩ := by
    rw [psiFwd_tmul B₁ B₂ r _ _ (tmul_mem_pageZ B₁ B₂ r _ _),
      pageDiff_exactCoupleOfBar (etotOf B₁ B₂) r _ _]
    refine pageMk_congr (tensorCoupleOf B₁ B₂) r ?_
    change etotOf B₁ B₂ (0, fun a =>
        (0, if a.val = r then
          (((etotOf B₁ B₂).symm (B₁.equiv s₁' ⊗ₜ[K] e2Of B₂ s₂')).2 a).1 else 0)) =
      etotOf B₁ B₂ (0, fun t =>
        (0, if t.val = r then ((tensorToBar (s₁' ⊗ₜ[K] s₂')).2 t).1 else 0))
    rw [etotOf_symm_tmul]
  have hεs1'_Z : B₁.equiv (epsS1Of B₁ s₁') ∈ pageZ C₁ r := by
    rw [← eps1Of_apply]
    exact eps1Of_mem_pageZ B₁ r _ hs1'_Z
  have hd1_Z : B₁.equiv (0, 0, fun a => (0, if a.val = r then (s₁'.2.2 a).1 else 0)) ∈
      pageZ C₁ r := (B₁.mem_pageZ r _).mpr (fun _ _ => rfl)
  have hd2_Z : e2Of B₂ (0, fun b => (0, if b.val = r then (s₂'.2 b).1 else 0)) ∈
      pageZ C₂ r := (e2Of_mem_pageZ B₂ r _).mpr (fun _ _ => rfl)
  have hRHS : psiFwd B₁ B₂ r
      ((TensorProduct.map (pageDiff C₁ r) (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
        TensorProduct.map (eps1Page B₁ r) (pageDiff C₂ r))
        (pageMk C₁ r ⟨B₁.equiv s₁', hs1'_Z⟩ ⊗ₜ[K] pageMk C₂ r ⟨e2Of B₂ s₂', hs2'_Z⟩)) =
      pageMk (tensorCoupleOf B₁ B₂) r
        (⟨B₁.equiv (0, 0, fun a => (0, if a.val = r then (s₁'.2.2 a).1 else 0)) ⊗ₜ[K] e2Of B₂ s₂',
          tmul_mem_pageZ B₁ B₂ r ⟨_, hd1_Z⟩ ⟨_, hs2'_Z⟩⟩ +
         ⟨B₁.equiv (epsS1Of B₁ s₁') ⊗ₜ[K]
            e2Of B₂ (0, fun b => (0, if b.val = r then (s₂'.2 b).1 else 0)),
          tmul_mem_pageZ B₁ B₂ r ⟨_, hεs1'_Z⟩ ⟨_, hd2_Z⟩⟩) := by
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add]
    rw [B₁.pageDiff_equiv r s₁' hs1'_Z, e2Of_pageDiff B₂ r s₂' hs2'_Z,
      eps1Page_mk B₁ r ⟨B₁.equiv s₁', hs1'_Z⟩ ⟨B₁.equiv (epsS1Of B₁ s₁'), hεs1'_Z⟩
        (eps1Of_apply B₁ s₁').symm,
      psiFwd_tmul B₁ B₂ r ⟨_, hd1_Z⟩ ⟨_, hs2'_Z⟩ (tmul_mem_pageZ B₁ B₂ r _ _),
      psiFwd_tmul B₁ B₂ r ⟨_, hεs1'_Z⟩ ⟨_, hd2_Z⟩ (tmul_mem_pageZ B₁ B₂ r _ _),
      ← pageMk_add]
  rw [hLHS, hRHS]
  exact pageMk_congr (tensorCoupleOf B₁ B₂) r (leibniz_E1_E2 B₁ B₂ r s₁ s₂)

lemma psiEquiv_leibniz (r : ℕ) :
    (pageDiff (tensorCoupleOf B₁ B₂) r).comp (psiEquiv B₁ B₂ r).toLinearMap =
      (psiEquiv B₁ B₂ r).toLinearMap.comp
        (TensorProduct.map (pageDiff C₁ r) (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
          TensorProduct.map (eps1Page B₁ r) (pageDiff C₂ r)) :=
  psiFwd_leibniz B₁ B₂ r

end GivenDecomps

lemma main_proof :
    ∀ (K : Type u) [Field K] (C₁ C₂ : ExactCouple K),
      ConvergesInFinitePages C₁ → ConvergesInFinitePages C₂ →
      ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module K D)
        (i : D →ₗ[K] D)
        (j : D →ₗ[K] (C₁.E ⊗[K] C₂.E))
        (k : (C₁.E ⊗[K] C₂.E) →ₗ[K] D)
        (hij : LinearMap.ker j = LinearMap.range i)
        (hjk : LinearMap.ker k = LinearMap.range j)
        (hki : LinearMap.ker i = LinearMap.range k)
        (ε₁ : C₁.E →ₗ[K] C₁.E),
        let C : ExactCouple K := ⟨D, C₁.E ⊗[K] C₂.E, i, j, k, hij, hjk, hki⟩
        ε₁.comp ε₁ = LinearMap.id ∧
        (∀ x : C₁.D, ε₁ (C₁.j x) = C₁.j x) ∧
        (∀ e : C₁.E, C₁.k (ε₁ e) = -(C₁.k e)) ∧
        (∀ R₁ R₂ : ℕ,
          (∀ r : ℕ, R₁ ≤ r → IsPageDiff C₁ r 0) →
          (∀ r : ℕ, R₂ ≤ r → IsPageDiff C₂ r 0) →
          ∀ r : ℕ, max R₁ R₂ ≤ r → IsPageDiff C r 0) ∧
        ∀ r : ℕ,
          ∃ (d₁ : pageE C₁ r →ₗ[K] pageE C₁ r)
            (d₂ : pageE C₂ r →ₗ[K] pageE C₂ r)
            (d : pageE C r →ₗ[K] pageE C r)
            (ε₁r : pageE C₁ r →ₗ[K] pageE C₁ r)
            (Ψ : (pageE C₁ r ⊗[K] pageE C₂ r) ≃ₗ[K] pageE C r),
            IsPageDiff C₁ r d₁ ∧
            IsPageDiff C₂ r d₂ ∧
            IsPageDiff C r d ∧
            (∀ (e e' : pageZ C₁ r), e'.1 = ε₁ e.1 →
              ε₁r (Submodule.Quotient.mk e) = Submodule.Quotient.mk e') ∧
            (∀ (e₁ : pageZ C₁ r) (e₂ : pageZ C₂ r), e₁.1 ⊗ₜ[K] e₂.1 ∈ pageZ C r) ∧
            (∀ (e₁ : pageZ C₁ r) (e₂ : pageZ C₂ r) (h : e₁.1 ⊗ₜ[K] e₂.1 ∈ pageZ C r),
              Ψ (Submodule.Quotient.mk e₁ ⊗ₜ[K] Submodule.Quotient.mk e₂) =
                Submodule.Quotient.mk ⟨e₁.1 ⊗ₜ[K] e₂.1, h⟩) ∧
            d.comp Ψ.toLinearMap =
              Ψ.toLinearMap.comp
                (TensorProduct.map d₁ (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
                  TensorProduct.map ε₁r d₂) := by
  intro K _ C₁ C₂ ⟨R₁_0, hR₁_0⟩ ⟨R₂_0, hR₂_0⟩
  let R : ℕ := max R₁_0 R₂_0
  let B₁ : BarDecomp C₁ R := buildBarDecomp C₁ R (fun r hr => hR₁_0 r ((le_max_left _ _).trans hr))
  let B₂ : BarDecomp C₂ R := buildBarDecomp C₂ R (fun r hr => hR₂_0 r ((le_max_right _ _).trans hr))
  let C : ExactCouple K := tensorCoupleOf B₁ B₂
  have hpage : ∀ r : ℕ,
      ∃ (d₁ : pageE C₁ r →ₗ[K] pageE C₁ r)
        (d₂ : pageE C₂ r →ₗ[K] pageE C₂ r)
        (d : pageE C r →ₗ[K] pageE C r)
        (ε₁r : pageE C₁ r →ₗ[K] pageE C₁ r)
        (Ψ : (pageE C₁ r ⊗[K] pageE C₂ r) ≃ₗ[K] pageE C r),
        IsPageDiff C₁ r d₁ ∧
        IsPageDiff C₂ r d₂ ∧
        IsPageDiff C r d ∧
        (∀ (e e' : pageZ C₁ r), e'.1 = eps1Of B₁ e.1 →
          ε₁r (Submodule.Quotient.mk e) = Submodule.Quotient.mk e') ∧
        (∀ (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r), e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageZ C r) ∧
        (∀ (e₁ : pageZ C₁ r) (e₂' : pageZ C₂ r) (h : e₁.1 ⊗ₜ[K] e₂'.1 ∈ pageZ C r),
          Ψ (Submodule.Quotient.mk e₁ ⊗ₜ[K] Submodule.Quotient.mk e₂') =
            Submodule.Quotient.mk ⟨e₁.1 ⊗ₜ[K] e₂'.1, h⟩) ∧
        d.comp Ψ.toLinearMap =
          Ψ.toLinearMap.comp
            (TensorProduct.map d₁ (LinearMap.id : pageE C₂ r →ₗ[K] pageE C₂ r) +
              TensorProduct.map ε₁r d₂) :=
    fun r => ⟨pageDiff C₁ r, pageDiff C₂ r, pageDiff C r, eps1Page B₁ r, psiEquiv B₁ B₂ r,
      isPageDiff_pageDiff C₁ r, isPageDiff_pageDiff C₂ r, isPageDiff_pageDiff C r,
      eps1Page_mk B₁ r, tmul_mem_pageZ B₁ B₂ r, psiFwd_tmul B₁ B₂ r, psiEquiv_leibniz B₁ B₂ r⟩
  have hconv : ∀ R₁ R₂ : ℕ,
      (∀ r : ℕ, R₁ ≤ r → IsPageDiff C₁ r 0) →
      (∀ r : ℕ, R₂ ≤ r → IsPageDiff C₂ r 0) →
      ∀ r : ℕ, max R₁ R₂ ≤ r → IsPageDiff C r 0 := by
    intro R₁ R₂ hR₁ hR₂ r hr
    obtain ⟨d₁, d₂, d, ε₁r, Ψ, hd₁, hd₂, hd, _, _, _, hleib⟩ := hpage r
    have hd1_0 : d₁ = 0 := isPageDiff_unique hd₁ (hR₁ r ((le_max_left _ _).trans hr))
    have hd2_0 : d₂ = 0 := isPageDiff_unique hd₂ (hR₂ r ((le_max_right _ _).trans hr))
    rw [hd1_0, hd2_0, TensorProduct.map_zero_left, TensorProduct.map_zero_right,
      add_zero, LinearMap.comp_zero] at hleib
    have hd0 : d = 0 := by
      ext q
      have h1 := LinearMap.congr_fun hleib (Ψ.symm q)
      simpa using h1
    rwa [← hd0]
  exact ⟨C.D, C.instAddD, C.instModD, C.i, C.j, C.k,
    C.exact_ij, C.exact_jk, C.exact_ki, eps1Of B₁,
    eps1Of_comp_self B₁, eps1Of_j B₁, eps1Of_k B₁, hconv, hpage⟩

end MainTheorem

end OMA.P_mo_425139

theorem OMA.solution : type_of% @OMA.S_mo_425139.main :=
  OMA.P_mo_425139.main_proof
