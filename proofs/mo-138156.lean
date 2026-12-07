import OMAStatements.S_mo_138156

namespace OMA_mo_138156

open OMA.S_mo_138156
open scoped TensorProduct

/-! ### Part 1: Schur's lemma and Jacobson density for simple modules -/

private lemma end_bijective_of_ne_zero {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [IsSimpleModule A M] (f : Module.End A M) (hf : f ≠ 0) : Function.Bijective f := by
  have hker : LinearMap.ker f = ⊥ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exfalso
      apply hf
      ext m
      exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
  have hrange : LinearMap.range f = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exfalso
      apply hf
      ext m
      have hm : f m ∈ LinearMap.range f := LinearMap.mem_range_self f m
      rw [h, Submodule.mem_bot] at hm
      exact hm
    · exact h
  exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩

private lemma jacobson_annihilator {A M : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [IsSimpleModule A M] (hscal : ScalarEnd A M) :
    ∀ (k : ℕ) (v : Fin k → M) (m0 : M),
      m0 ∉ Submodule.span ℂ (Set.range v) →
      ∃ a : A, a • m0 ≠ 0 ∧ ∀ i : Fin k, a • v i = 0
  | 0, _, m0, hm0 => by
    refine ⟨1, ?_, fun i => Fin.elim0 i⟩
    rw [one_smul]
    intro h0
    apply hm0
    rw [h0]
    exact Submodule.zero_mem _
  | k + 1, v, m0, hm0 => by
    let v' : Fin k → M := fun i => v i.castSucc
    let mk : M := v (Fin.last k)
    have hsub_le : Submodule.span ℂ (Set.range v') ≤ Submodule.span ℂ (Set.range v) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
    by_cases hmk_in : mk ∈ Submodule.span ℂ (Set.range v')
    · obtain ⟨a, ha0, havi⟩ := jacobson_annihilator hscal k v' m0 (fun h => hm0 (hsub_le h))
      refine ⟨a, ha0, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => havi j) i
      change a • mk = 0
      have hker : Submodule.span ℂ (Set.range v') ≤
          LinearMap.ker (DistribSMul.toLinearMap ℂ M a) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact havi j
      exact LinearMap.mem_ker.mp (hker hmk_in)
    · -- mk ∉ span (range v'), so L • mk = M where L = {a | ∀ j, a • v' j = 0}
      let L : Submodule A A :=
        { carrier := {a : A | ∀ j : Fin k, a • v' j = 0}
          add_mem' := fun ha hb j => by rw [add_smul, ha j, hb j, add_zero]
          zero_mem' := fun j => zero_smul A (v' j)
          smul_mem' := fun c a ha j => by
            change (c * a) • v' j = 0
            rw [mul_smul, ha j, smul_zero] }
      let Lm : Submodule A M :=
        { carrier := {x : M | ∃ a ∈ L, a • mk = x}
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, L.add_mem ha hb, add_smul a b mk⟩
          zero_mem' := ⟨0, L.zero_mem, zero_smul A mk⟩
          smul_mem' := by
            rintro c _ ⟨a, ha, rfl⟩
            exact ⟨c * a, L.smul_mem c ha, mul_smul c a mk⟩ }
      obtain ⟨a1, ha1_ne, ha1_v'⟩ := jacobson_annihilator hscal k v' mk hmk_in
      have hLm_top : Lm = ⊤ := by
        rcases IsSimpleOrder.eq_bot_or_eq_top Lm with hbot | htop
        · exfalso
          have hmem : a1 • mk ∈ Lm := ⟨a1, ha1_v', rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact ha1_ne hmem
        · exact htop
      by_contra hnone
      push Not at hnone
      have hwell : ∀ a ∈ L, a • mk = 0 → a • m0 = 0 := by
        intro a ha hmk0
        by_contra ham0
        obtain ⟨i, hi⟩ := hnone a ham0
        exact hi (Fin.lastCases hmk0 (fun j => ha j) i)
      have hsurj : ∀ x : M, ∃ a ∈ L, a • mk = x := fun x => by
        have hx : x ∈ Lm := hLm_top ▸ Submodule.mem_top
        exact hx
      choose liftA hliftL hliftEq using hsurj
      have hwell2 : ∀ (a b : A), a ∈ L → b ∈ L → a • mk = b • mk → a • m0 = b • m0 := by
        intro a b ha hb hab
        have hsub0 : (a - b) • mk = 0 := by rw [sub_smul, hab, sub_self]
        have h0 := hwell (a - b) (L.sub_mem ha hb) hsub0
        rw [sub_smul] at h0
        exact sub_eq_zero.mp h0
      let f : Module.End A M :=
        { toFun := fun x => liftA x • m0
          map_add' := fun x y => by
            have h1 : liftA (x + y) • mk = (liftA x + liftA y) • mk := by
              rw [add_smul, hliftEq x, hliftEq y, hliftEq (x + y)]
            rw [hwell2 _ _ (hliftL (x + y)) (L.add_mem (hliftL x) (hliftL y)) h1, add_smul]
          map_smul' := fun c x => by
            simp only [RingHom.id_apply]
            have h1 : liftA (c • x) • mk = (c * liftA x) • mk := by
              rw [mul_smul, hliftEq x, hliftEq (c • x)]
            rw [hwell2 _ _ (hliftL (c • x)) (L.smul_mem c (hliftL x)) h1, smul_eq_mul, mul_smul] }
      obtain ⟨c, hc⟩ := hscal f
      have hm0_sub : m0 - c • mk ∉ Submodule.span ℂ (Set.range v') := by
        intro hmem
        apply hm0
        have hmk_mem : mk ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.subset_span ⟨Fin.last k, rfl⟩
        have h1 : (m0 - c • mk) + c • mk ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.add_mem _ (hsub_le hmem) (Submodule.smul_mem _ c hmk_mem)
        simpa using h1
      obtain ⟨a, ha_ne, ha_v'⟩ := jacobson_annihilator hscal k v' (m0 - c • mk) hm0_sub
      have hfa : f (a • mk) = a • m0 := by
        exact hwell2 (liftA (a • mk)) a (hliftL (a • mk)) ha_v' (hliftEq (a • mk))
      have hca : a • m0 = c • (a • mk) := hfa.symm.trans (hc (a • mk))
      have hzero : a • (m0 - c • mk) = 0 := by
        rw [smul_sub, smul_comm, hca, sub_self]
      exact ha_ne hzero

/-! ### Part 2: Sufficiency (`ScalarEnd A M → IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N)`) -/

private lemma externalModule_smul_tmul {A B M N : Type*}
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    (a : A) (b : B) (m : M) (n : N) :
    letI := externalModule (A := A) (B := B) (M := M) (N := N)
    (a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n) = (a • m) ⊗ₜ[ℂ] (b • n) := by
  rfl

private lemma isSimple_of_scalarEnd_left {A B M N : Type*}
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    [IsSimpleModule A M] [IsSimpleModule B N]
    (hscal : ScalarEnd A M) :
    letI := externalModule (A := A) (B := B) (M := M) (N := N)
    IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  let : Module (A ⊗[ℂ] B) (M ⊗[ℂ] N) := externalModule
  have hM_nt : Nontrivial M := IsSimpleModule.nontrivial A M
  have hN_nt : Nontrivial N := IsSimpleModule.nontrivial B N
  obtain ⟨m_nt, hm_nt⟩ := exists_ne (0 : M)
  obtain ⟨n_nt, hn_nt⟩ := exists_ne (0 : N)
  have hMN_nt : Nontrivial (M ⊗[ℂ] N) := by
    let bM := Module.Basis.ofVectorSpace ℂ M
    let bN := Module.Basis.ofVectorSpace ℂ N
    have h0 : (m_nt ⊗ₜ[ℂ] n_nt : M ⊗[ℂ] N) ≠ 0 := by
      intro hzero
      have hm_rep : bM.repr m_nt ≠ 0 := fun h => hm_nt (bM.repr.injective (by simpa using h))
      have hn_rep : bN.repr n_nt ≠ 0 := fun h => hn_nt (bN.repr.injective (by simpa using h))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm_rep
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hn_rep
      let α : M →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp bM.repr.toLinearMap
      let β : N →ₗ[ℂ] ℂ := (Finsupp.lapply j).comp bN.repr.toLinearMap
      let ψ : M ⊗[ℂ] N →ₗ[ℂ] ℂ := TensorProduct.lift (LinearMap.lsmul ℂ ℂ |>.compl₂ β |>.comp α)
      have hψ := congr_arg ψ hzero
      simp only [map_zero, ψ, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.compl₂_apply,
        LinearMap.lsmul_apply, smul_eq_mul, α, β, Finsupp.lapply_apply,
        LinearEquiv.coe_coe] at hψ
      exact mul_ne_zero hi hj hψ
    exact ⟨⟨m_nt ⊗ₜ[ℂ] n_nt, 0, h0⟩⟩
  have hSub_nt : Nontrivial (Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := by
    refine ⟨⟨⊤, ⊥, ?_⟩⟩
    intro htop_bot
    obtain ⟨x, y, hxy⟩ := hMN_nt
    have hx : x ∈ (⊥ : Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := htop_bot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := htop_bot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  refine { toIsSimpleOrder := @IsSimpleOrder.mk (Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) _ _ hSub_nt (fun P => ?_) }
  rw [or_iff_not_imp_left]
  intro hP_ne_bot
  obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
  -- Express z in minimal length using a ℂ-basis of M (or direct representation with linearly independent m_i)
  let bM := Module.Basis.ofVectorSpace ℂ M
  let bN := Module.Basis.ofVectorSpace ℂ N
  -- Map z into (M ⊗ N) via bM: every z = ∑ i ∈ s, bM i ⊗ₜ n_i
  have hz_repr : ∃ (k : ℕ) (m : Fin (k + 1) → M) (n : Fin (k + 1) → N),
      LinearIndependent ℂ m ∧ n 0 ≠ 0 ∧ z = ∑ i : Fin (k + 1), m i ⊗ₜ[ℂ] n i := by
    classical
    let e := bM.tensorProduct bN
    let supp := (e.repr z).support
    have hsupp_ne : supp.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hz0
      have hrep0 : e.repr z = 0 := Finsupp.support_eq_empty.mp hemp
      exact e.repr.injective (by simpa using hrep0)
    let suppM := supp.image Prod.fst
    have hsuppM_ne : suppM.Nonempty := hsupp_ne.image Prod.fst
    have hcard_pos : 0 < suppM.card := Finset.card_pos.mpr hsuppM_ne
    let k := suppM.card - 1
    have hcard_eq : suppM.card = k + 1 := by omega
    let eqv : Fin (k + 1) ≃ suppM := (Fintype.equivFinOfCardEq (by simp [hcard_eq])).symm
    let m : Fin (k + 1) → M := fun i => bM (eqv i).1
    let n : Fin (k + 1) → N := fun i =>
      ∑ j ∈ supp.image Prod.snd, (e.repr z ((eqv i).1, j)) • bN j
    have hm_li : LinearIndependent ℂ m :=
      bM.linearIndependent.comp (fun i => (eqv i).1)
        (fun i j hij => eqv.injective (Subtype.ext hij))
    have hn_ne : ∃ i0 : Fin (k + 1), n i0 ≠ 0 := by
      obtain ⟨⟨iM, jN⟩, hij⟩ := hsupp_ne
      have hiM : iM ∈ suppM := Finset.mem_image_of_mem Prod.fst hij
      let i0 := eqv.symm ⟨iM, hiM⟩
      refine ⟨i0, fun h0 => ?_⟩
      have hcoeff0 : bN.repr (n i0) jN = 0 := by rw [h0, map_zero]; rfl
      have hcoeff : bN.repr (n i0) jN = e.repr z (iM, jN) := by
        simp only [n, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
          Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          i0, Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single jN]
        · simp
        · intro j _ hjj; simp [hjj]
        · intro hnot; exact (hnot (Finset.mem_image_of_mem Prod.snd hij)).elim
      rw [hcoeff] at hcoeff0
      exact Finsupp.mem_support_iff.mp hij hcoeff0
    obtain ⟨i0, hi0⟩ := hn_ne
    let sw : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 i0
    refine ⟨k, m ∘ sw, n ∘ sw, hm_li.comp sw sw.injective, by simpa [sw] using hi0, ?_⟩
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp sw (fun i => m i ⊗ₜ[ℂ] n i)]
    have hz_eq : z = ∑ p ∈ supp, (e.repr z p) • (bM p.1 ⊗ₜ[ℂ] bN p.2) := by
      have h1 := (e.linearCombination_repr z).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      refine h1.trans (Finset.sum_congr rfl (fun p _ => ?_))
      rcases p with ⟨p1, p2⟩
      simp only [e, Module.Basis.tensorProduct_apply]
    rw [hz_eq]
    have hsum_eq : ∑ i : Fin (k + 1), m i ⊗ₜ[ℂ] n i =
        ∑ iM ∈ suppM, ∑ jN ∈ supp.image Prod.snd, (e.repr z (iM, jN)) • (bM iM ⊗ₜ[ℂ] bN jN) := by
      have h1 : ∀ i : Fin (k + 1), m i ⊗ₜ[ℂ] n i =
          ∑ jN ∈ supp.image Prod.snd, (e.repr z ((eqv i).1, jN)) • (bM (eqv i).1 ⊗ₜ[ℂ] bN jN) := by
        intro i
        simp only [m, n, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
      simp_rw [h1]
      rw [← Finset.sum_attach suppM (fun iM => ∑ jN ∈ supp.image Prod.snd,
        (e.repr z (iM, jN)) • (bM iM ⊗ₜ[ℂ] bN jN))]
      exact (Equiv.sum_comp eqv (fun iM : suppM => ∑ jN ∈ supp.image Prod.snd,
        (e.repr z (iM.1, jN)) • (bM iM.1 ⊗ₜ[ℂ] bN jN)))
    rw [hsum_eq, ← Finset.sum_product']
    refine Finset.sum_subset (fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩) ?_
    intro p _ hp_not
    have h0 : e.repr z p = 0 := Finsupp.notMem_support_iff.mp hp_not
    rw [h0, zero_smul]
  obtain ⟨k, m, n, hm_li, hn0, hz_sum⟩ := hz_repr
  -- Use Jacobson density to find a ∈ A with a • m 0 ≠ 0 and a • m i = 0 for i ≠ 0
  let v : Fin k → M := fun i => m i.succ
  have hm0_not : m 0 ∉ Submodule.span ℂ (Set.range v) := by
    intro hmem
    have h1 := linearIndependent_iff'.mp hm_li
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let c' : Fin (k + 1) → ℂ := Fin.cons (-1) c
    have hsum0 : ∑ i : Fin (k + 1), c' i • m i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [c', Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul]
      have hvc : ∑ i : Fin k, c i • m i.succ = m 0 := hc
      rw [hvc, neg_add_cancel]
    have h0 : c' 0 = 0 := h1 Finset.univ c' hsum0 0 (Finset.mem_univ 0)
    simp [c'] at h0
  obtain ⟨a, ham0_ne, ha_kill⟩ := jacobson_annihilator hscal k v (m 0) hm0_not
  have hpure_mem : (a • m 0) ⊗ₜ[ℂ] n 0 ∈ P := by
    have hact : (a ⊗ₜ[ℂ] (1 : B)) • z ∈ P := P.smul_mem (a ⊗ₜ[ℂ] 1) hzP
    have hcalc : (a ⊗ₜ[ℂ] (1 : B)) • z = (a • m 0) ⊗ₜ[ℂ] n 0 := by
      rw [hz_sum, Finset.smul_sum, Fin.sum_univ_succ]
      have h0 : (a ⊗ₜ[ℂ] (1 : B)) • (m 0 ⊗ₜ[ℂ] n 0) = (a • m 0) ⊗ₜ[ℂ] n 0 := by
        rw [externalModule_smul_tmul, one_smul]
      have hrest : ∑ i : Fin k, (a ⊗ₜ[ℂ] (1 : B)) • (m i.succ ⊗ₜ[ℂ] n i.succ) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [externalModule_smul_tmul, one_smul, ha_kill i, TensorProduct.zero_tmul]
      rw [h0, hrest, add_zero]
    rwa [← hcalc]
  -- Now P contains every pure tensor x ⊗ₜ y, hence P = ⊤!
  have hP_top : P = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact P.zero_mem
    | tmul x y =>
      have hM_span : Submodule.span A ({a • m 0} : Set M) = ⊤ := by
        rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A ({a • m 0} : Set M)) with hbot | htop
        · exfalso
          have hmem : a • m 0 ∈ Submodule.span A ({a • m 0} : Set M) :=
            Submodule.subset_span (Set.mem_singleton _)
          rw [hbot, Submodule.mem_bot] at hmem
          exact ham0_ne hmem
        · exact htop
      have hN_span : Submodule.span B ({n 0} : Set N) = ⊤ := by
        rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span B ({n 0} : Set N)) with hbot | htop
        · exfalso
          have hmem : n 0 ∈ Submodule.span B ({n 0} : Set N) :=
            Submodule.subset_span (Set.mem_singleton _)
          rw [hbot, Submodule.mem_bot] at hmem
          exact hn0 hmem
        · exact htop
      obtain ⟨a', ha'⟩ := Submodule.mem_span_singleton.mp (hM_span ▸ Submodule.mem_top (x := x))
      obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.mp (hN_span ▸ Submodule.mem_top (x := y))
      have hxy : (a' ⊗ₜ[ℂ] b') • ((a • m 0) ⊗ₜ[ℂ] n 0) = x ⊗ₜ[ℂ] y := by
        rw [externalModule_smul_tmul, ha', hb']
      rw [← hxy]
      exact P.smul_mem (a' ⊗ₜ[ℂ] b') hpure_mem
    | add x y hx hy => exact P.add_mem hx hy
  exact hP_top

private lemma isSimple_of_scalarEnd_right {A B M N : Type*}
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    [IsSimpleModule A M] [IsSimpleModule B N]
    (hscal : ScalarEnd B N) :
    letI := externalModule (A := A) (B := B) (M := M) (N := N)
    IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  let : Module (A ⊗[ℂ] B) (M ⊗[ℂ] N) := externalModule
  let : Module (B ⊗[ℂ] A) (N ⊗[ℂ] M) := externalModule
  have hBA : IsSimpleModule (B ⊗[ℂ] A) (N ⊗[ℂ] M) :=
    isSimple_of_scalarEnd_left (A := B) (B := A) (M := N) (N := M) hscal
  let eM := TensorProduct.comm ℂ M N
  let eR := Algebra.TensorProduct.comm ℂ A B
  have hcomm_smul : ∀ (r : B ⊗[ℂ] A) (y : N ⊗[ℂ] M),
      eM.symm (r • y) = (eR.symm r) • eM.symm y := by
    intro r y
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul b a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul n m =>
        change eM.symm ((b ⊗ₜ[ℂ] a) • (n ⊗ₜ[ℂ] m)) = (a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n)
        rw [externalModule_smul_tmul, externalModule_smul_tmul]
        rfl
      | add y1 y2 hy1 hy2 =>
        rw [smul_add, map_add, hy1, hy2, map_add, smul_add]
    | add r1 r2 hr1 hr2 =>
      rw [add_smul, map_add, hr1, hr2, map_add, add_smul]
  have hSub_nt : Nontrivial (Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := by
    have hNM_nt : Nontrivial (N ⊗[ℂ] M) := IsSimpleModule.nontrivial (B ⊗[ℂ] A) (N ⊗[ℂ] M)
    obtain ⟨y1, y2, hy⟩ := hNM_nt
    refine ⟨⟨⊤, ⊥, ?_⟩⟩
    intro htop_bot
    have h1 : eM.symm y1 ∈ (⊥ : Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := htop_bot ▸ Submodule.mem_top
    have h2 : eM.symm y2 ∈ (⊥ : Submodule (A ⊗[ℂ] B) (M ⊗[ℂ] N)) := htop_bot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1 h2
    exact hy (eM.symm.injective (h1.trans h2.symm))
  exact { toIsSimpleOrder := @IsSimpleOrder.mk _ _ _ hSub_nt (fun P => by
    let Q : Submodule (B ⊗[ℂ] A) (N ⊗[ℂ] M) :=
      { carrier := {y | eM.symm y ∈ P}
        add_mem' := fun hy1 hy2 => by
          show eM.symm (_ + _) ∈ P
          rw [map_add]
          exact P.add_mem hy1 hy2
        zero_mem' := by
          show eM.symm 0 ∈ P
          rw [map_zero]
          exact P.zero_mem
        smul_mem' := fun r y hy => by
          show eM.symm (r • y) ∈ P
          rw [hcomm_smul]
          exact P.smul_mem _ hy }
    rcases IsSimpleOrder.eq_bot_or_eq_top Q with hQbot | hQtop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hy : eM x ∈ Q := by show eM.symm (eM x) ∈ P; simpa using hx
      rw [hQbot, Submodule.mem_bot] at hy
      rw [Submodule.mem_bot]
      exact eM.injective (by simpa using hy)
    · right
      rw [eq_top_iff]
      intro x _
      have hy : eM x ∈ Q := hQtop ▸ Submodule.mem_top
      show x ∈ P
      have : eM.symm (eM x) ∈ P := hy
      simpa using this) }

/-! ### Part 3: Necessity (`¬ ScalarEnd A M ∧ ¬ ScalarEnd B N → ¬ IsSimpleModule`) -/

private lemma exists_ratFunc_functional {A M : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [IsSimpleModule A M] (hnot : ¬ ScalarEnd A M) :
    ∃ (f : Module.End A M) (m0 : M) (α : M →ₗ[ℂ] RatFunc ℂ),
      α m0 = 1 ∧ ∀ m : M, α (f m) = RatFunc.X * α m := by
  have hf_ex : ∃ f : Module.End A M, ∀ c : ℂ, ∃ m : M, f m ≠ c • m := by
    unfold ScalarEnd at hnot
    push Not at hnot
    exact hnot
  obtain ⟨f, hf_not_scal⟩ := hf_ex
  have hf_C_lin : ∀ (c : ℂ) (m : M), f (c • m) = c • f m := fun c m => by
    rw [← algebraMap_smul A c m, map_smul, algebraMap_smul]
  let fC : Module.End ℂ M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c m => hf_C_lin c m }
  -- Polynomial evaluation in Module.End A M (and Module.End ℂ M)
  let evalA : Polynomial ℂ →+* Module.End A M :=
    (Polynomial.aeval (R := ℂ) (A := Module.End A M) f).toRingHom
  have hM_nt : Nontrivial M := IsSimpleModule.nontrivial A M
  have hevalA_bij : ∀ p : Polynomial ℂ, p ≠ 0 → Function.Bijective (evalA p) := by
    intro p
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | h d ih =>
      intro hp0
      by_cases hd0 : d = 0
      · have hp_eq : p = Polynomial.C (p.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (hn.trans hd0)
        have hc0 : p.coeff 0 ≠ 0 := by
          intro h0; apply hp0; rw [hp_eq, h0, map_zero]
        have hev : evalA p ≠ 0 := by
          intro h0
          obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
          have hm : evalA (Polynomial.C (p.coeff 0)) m0 = 0 := by
            rw [← hp_eq, h0]; rfl
          simp only [evalA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at hm
          exact hm0 ((smul_eq_zero.mp hm).resolve_left hc0)
        exact end_bijective_of_ne_zero (evalA p) hev
      · have hdeg_ne : p.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hp0, hn]
          exact_mod_cast hd0
        obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root p hdeg_ne
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hlam
        have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
        have hq_deg : q.natDegree < d := by
          have hlin : (Polynomial.X - Polynomial.C lam).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C lam
          have hsum : p.natDegree = (Polynomial.X - Polynomial.C lam).natDegree + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hq0]
          omega
        have hlin_ne : evalA (Polynomial.X - Polynomial.C lam) ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := hf_not_scal lam
          have h1 : evalA (Polynomial.X - Polynomial.C lam) m = 0 := by
            rw [h0]; rfl
          have h2 : evalA (Polynomial.X - Polynomial.C lam) m = f m - lam • m := by
            simp only [evalA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Polynomial.aeval_X,
              Polynomial.aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
              LinearMap.smul_apply, Module.End.one_apply]
          rw [h2] at h1
          exact hm (sub_eq_zero.mp h1)
        have hlin_bij := end_bijective_of_ne_zero _ hlin_ne
        have hq_bij := ih q.natDegree hq_deg q rfl hq0
        rw [hq, map_mul]
        exact hlin_bij.comp hq_bij
  -- Lift evalC : Polynomial ℂ →+* Module.End ℂ M to RatFunc ℂ →+* Module.End ℂ M
  let evalC : Polynomial ℂ →+* Module.End ℂ M :=
    (Polynomial.aeval (R := ℂ) (A := Module.End ℂ M) fC).toRingHom
  have hpow_eq : ∀ (k : ℕ) (m : M), (fC ^ k) m = (f ^ k) m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ihk =>
      intro m
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk]
      rfl
  have hevalC_eq : ∀ (p : Polynomial ℂ) (m : M), evalC p m = evalA p m := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro m; simp only [map_add, LinearMap.add_apply, hp m, hq m]
    | monomial k c =>
      intro m
      simp only [evalC, evalA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply, hpow_eq]
  have hevalC_bij : ∀ p : Polynomial ℂ, p ≠ 0 → Function.Bijective (evalC p) := by
    intro p hp0
    have heq : (evalC p : M → M) = (evalA p : M → M) := funext (hevalC_eq p)
    rw [heq]
    exact hevalA_bij p hp0
  let invEval : ∀ q : Polynomial ℂ, q ≠ 0 → Module.End ℂ M := fun q hq =>
    (LinearEquiv.ofBijective (evalC q) (hevalC_bij q hq)).symm.toLinearMap
  have hinv_right : ∀ (q : Polynomial ℂ) (hq : q ≠ 0), evalC q * invEval q hq = 1 := by
    intro q hq; ext m; exact (LinearEquiv.ofBijective (evalC q) (hevalC_bij q hq)).apply_symm_apply m
  have hinv_left : ∀ (q : Polynomial ℂ) (hq : q ≠ 0), invEval q hq * evalC q = 1 := by
    intro q hq; ext m; exact (LinearEquiv.ofBijective (evalC q) (hevalC_bij q hq)).symm_apply_apply m
  have heval_comm : ∀ p q : Polynomial ℂ, evalC p * evalC q = evalC q * evalC p := by
    intro p q; rw [← map_mul, mul_comm, map_mul]
  have hcomm_inv : ∀ (p q : Polynomial ℂ) (hq : q ≠ 0),
      evalC p * invEval q hq = invEval q hq * evalC p := by
    intro p q hq
    calc evalC p * invEval q hq
        = invEval q hq * evalC q * (evalC p * invEval q hq) := by rw [hinv_left q hq, one_mul]
      _ = invEval q hq * (evalC q * evalC p) * invEval q hq := by simp only [mul_assoc]
      _ = invEval q hq * (evalC p * evalC q) * invEval q hq := by rw [heval_comm]
      _ = invEval q hq * evalC p * (evalC q * invEval q hq) := by simp only [mul_assoc]
      _ = invEval q hq * evalC p := by rw [hinv_right q hq, mul_one]
  have hinv_comm : ∀ (q1 q2 : Polynomial ℂ) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0),
      invEval q1 hq1 * invEval q2 hq2 = invEval q2 hq2 * invEval q1 hq1 := by
    intro q1 q2 hq1 hq2
    calc invEval q1 hq1 * invEval q2 hq2
        = invEval q2 hq2 * evalC q2 * (invEval q1 hq1 * invEval q2 hq2) := by
          rw [hinv_left q2 hq2, one_mul]
      _ = invEval q2 hq2 * (evalC q2 * invEval q1 hq1) * invEval q2 hq2 := by simp only [mul_assoc]
      _ = invEval q2 hq2 * (invEval q1 hq1 * evalC q2) * invEval q2 hq2 := by
          rw [hcomm_inv q2 q1 hq1]
      _ = invEval q2 hq2 * invEval q1 hq1 * (evalC q2 * invEval q2 hq2) := by simp only [mul_assoc]
      _ = invEval q2 hq2 * invEval q1 hq1 := by rw [hinv_right q2 hq2, mul_one]
  have hfrac_well : ∀ (p1 p2 q1 q2 : Polynomial ℂ) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0),
      p1 * q2 = p2 * q1 → evalC p1 * invEval q1 hq1 = evalC p2 * invEval q2 hq2 := by
    intro p1 p2 q1 q2 hq1 hq2 hcross
    have hev : evalC p1 * evalC q2 = evalC p2 * evalC q1 := by
      rw [← map_mul, hcross, map_mul]
    calc evalC p1 * invEval q1 hq1
        = evalC p1 * (evalC q2 * invEval q2 hq2) * invEval q1 hq1 := by
          rw [hinv_right q2 hq2, mul_one]
      _ = (evalC p1 * evalC q2) * (invEval q2 hq2 * invEval q1 hq1) := by simp only [mul_assoc]
      _ = (evalC p2 * evalC q1) * (invEval q1 hq1 * invEval q2 hq2) := by
          rw [hev, hinv_comm q2 q1 hq2 hq1]
      _ = evalC p2 * (evalC q1 * invEval q1 hq1) * invEval q2 hq2 := by simp only [mul_assoc]
      _ = evalC p2 * invEval q2 hq2 := by rw [hinv_right q1 hq1, mul_one]
  have hact_eq_frac : ∀ (x : RatFunc ℂ) (p q : Polynomial ℂ) (hq : q ≠ 0),
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q →
      evalC x.num * invEval x.denom (RatFunc.denom_ne_zero x) = evalC p * invEval q hq := by
    intro x p q hq hx
    refine hfrac_well _ _ _ _ (RatFunc.denom_ne_zero x) hq ?_
    have hq_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by
      intro h0
      exact hq (RatFunc.algebraMap_injective ℂ (by simpa using h0))
    have hd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero x (RatFunc.algebraMap_injective ℂ (by simpa using h0))
    have hnd : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
      rw [RatFunc.num_div_denom, hx]
    rw [div_eq_div_iff hd_rf hq_rf] at hnd
    apply RatFunc.algebraMap_injective ℂ
    simpa [map_mul] using hnd
  let actRF : RatFunc ℂ →+* Module.End ℂ M :=
    { toFun := fun x => evalC x.num * invEval x.denom (RatFunc.denom_ne_zero x)
      map_one' := by
        have h1 : (1 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by simp
        rw [hact_eq_frac 1 1 1 one_ne_zero h1, hinv_right 1 one_ne_zero]
      map_zero' := by
        have h0 : (0 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) 0 /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by simp
        rw [hact_eq_frac 0 0 1 one_ne_zero h0, map_zero, zero_mul]
      map_mul' := fun x y => by
        have hmul : x * y = algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * y.num) /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.denom * y.denom) := by
          rw [map_mul, map_mul, mul_div_mul_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
        have hq : x.denom * y.denom ≠ 0 :=
          mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)
        rw [hact_eq_frac (x * y) (x.num * y.num) (x.denom * y.denom) hq hmul]
        have hinv_mul : invEval (x.denom * y.denom) hq =
            invEval y.denom (RatFunc.denom_ne_zero y) *
            invEval x.denom (RatFunc.denom_ne_zero x) := by
          calc invEval (x.denom * y.denom) hq
              = (invEval y.denom (RatFunc.denom_ne_zero y) *
                  invEval x.denom (RatFunc.denom_ne_zero x)) *
                (evalC x.denom * evalC y.denom) * invEval (x.denom * y.denom) hq := by
                have h1 : (invEval y.denom (RatFunc.denom_ne_zero y) *
                    invEval x.denom (RatFunc.denom_ne_zero x)) *
                    (evalC x.denom * evalC y.denom) = 1 := by
                  calc _ = invEval y.denom (RatFunc.denom_ne_zero y) *
                        (invEval x.denom (RatFunc.denom_ne_zero x) * evalC x.denom) *
                        evalC y.denom := by simp only [mul_assoc]
                    _ = invEval y.denom (RatFunc.denom_ne_zero y) * evalC y.denom := by
                        rw [hinv_left x.denom (RatFunc.denom_ne_zero x), mul_one]
                    _ = 1 := hinv_left y.denom (RatFunc.denom_ne_zero y)
                rw [h1, one_mul]
            _ = (invEval y.denom (RatFunc.denom_ne_zero y) *
                  invEval x.denom (RatFunc.denom_ne_zero x)) *
                (evalC (x.denom * y.denom) * invEval (x.denom * y.denom) hq) := by
                rw [map_mul]; simp only [mul_assoc]
            _ = invEval y.denom (RatFunc.denom_ne_zero y) *
                invEval x.denom (RatFunc.denom_ne_zero x) := by
                rw [hinv_right (x.denom * y.denom) hq, mul_one]
        rw [map_mul, hinv_mul]
        calc evalC x.num * evalC y.num *
              (invEval y.denom (RatFunc.denom_ne_zero y) *
               invEval x.denom (RatFunc.denom_ne_zero x))
            = evalC x.num * (evalC y.num * invEval y.denom (RatFunc.denom_ne_zero y)) *
              invEval x.denom (RatFunc.denom_ne_zero x) := by simp only [mul_assoc]
          _ = evalC x.num * (invEval x.denom (RatFunc.denom_ne_zero x) *
              (evalC y.num * invEval y.denom (RatFunc.denom_ne_zero y))) := by
              rw [mul_assoc]; congr 1
              calc evalC y.num * invEval y.denom (RatFunc.denom_ne_zero y) *
                    invEval x.denom (RatFunc.denom_ne_zero x)
                  = evalC y.num * (invEval x.denom (RatFunc.denom_ne_zero x) *
                    invEval y.denom (RatFunc.denom_ne_zero y)) := by
                    rw [mul_assoc, hinv_comm y.denom x.denom (RatFunc.denom_ne_zero y) (RatFunc.denom_ne_zero x)]
                _ = (evalC y.num * invEval x.denom (RatFunc.denom_ne_zero x)) *
                    invEval y.denom (RatFunc.denom_ne_zero y) := by rw [mul_assoc]
                _ = (invEval x.denom (RatFunc.denom_ne_zero x) * evalC y.num) *
                    invEval y.denom (RatFunc.denom_ne_zero y) := by
                    rw [hcomm_inv y.num x.denom (RatFunc.denom_ne_zero x)]
                _ = invEval x.denom (RatFunc.denom_ne_zero x) *
                    (evalC y.num * invEval y.denom (RatFunc.denom_ne_zero y)) := by rw [mul_assoc]
          _ = evalC x.num * invEval x.denom (RatFunc.denom_ne_zero x) *
              (evalC y.num * invEval y.denom (RatFunc.denom_ne_zero y)) := by rw [mul_assoc]
      map_add' := fun x y => by
        have hdx : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 := fun h0 =>
          RatFunc.denom_ne_zero x (RatFunc.algebraMap_injective ℂ (by simpa using h0))
        have hdy : algebraMap (Polynomial ℂ) (RatFunc ℂ) y.denom ≠ 0 := fun h0 =>
          RatFunc.denom_ne_zero y (RatFunc.algebraMap_injective ℂ (by simpa using h0))
        have hadd : x + y =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * y.denom + y.num * x.denom) /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.denom * y.denom) := by
          rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y, div_add_div _ _ hdx hdy,
            map_add, map_mul, map_mul, map_mul, RatFunc.num_div_denom, RatFunc.num_div_denom]
          ring
        have hq : x.denom * y.denom ≠ 0 :=
          mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)
        rw [hact_eq_frac (x + y) (x.num * y.denom + y.num * x.denom) (x.denom * y.denom) hq hadd]
        rw [map_add, add_mul]
        congr 1
        · exact hfrac_well _ _ _ _ hq (RatFunc.denom_ne_zero x) (by ring)
        · exact hfrac_well _ _ _ _ hq (RatFunc.denom_ne_zero y) (by ring) }
  let modRF : Module (RatFunc ℂ) M := Module.compHom M actRF
  have hact_poly : ∀ (p : Polynomial ℂ) (m : M),
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) • m = evalC p m := by
    intro p m
    change actRF (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) m = evalC p m
    have hp : algebraMap (Polynomial ℂ) (RatFunc ℂ) p =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
      simp
    have heq : actRF (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = evalC p * invEval 1 one_ne_zero :=
      hact_eq_frac _ p 1 one_ne_zero hp
    rw [heq]
    have hinv1 : invEval 1 one_ne_zero = 1 := by
      have h := hinv_left 1 one_ne_zero
      rwa [map_one, mul_one] at h
    rw [hinv1, mul_one]
  have hact_X : ∀ m : M, (RatFunc.X : RatFunc ℂ) • m = f m := by
    intro m
    have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
    rw [hX, hact_poly]
    simp [evalC, fC]
  have hact_C : ∀ (c : ℂ) (m : M), (algebraMap ℂ (RatFunc ℂ) c) • m = c • m := by
    intro c m
    have hC : algebraMap ℂ (RatFunc ℂ) c =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := rfl
    rw [hC, hact_poly]
    simp [evalC]
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
  let bRF := Module.Basis.ofVectorSpace (RatFunc ℂ) M
  have hrep_ne : bRF.repr m0 ≠ 0 := fun h => hm0 (bRF.repr.injective (by simpa using h))
  obtain ⟨i0, hi0⟩ := Finsupp.ne_iff.mp hrep_ne
  let αRF : M →ₗ[RatFunc ℂ] RatFunc ℂ :=
    ((bRF.repr m0 i0)⁻¹ • (Finsupp.lapply i0)).comp bRF.repr.toLinearMap
  let α : M →ₗ[ℂ] RatFunc ℂ :=
    { toFun := αRF
      map_add' := map_add αRF
      map_smul' := fun c m => by
        simp only [RingHom.id_apply]
        have h1 : c • m = (algebraMap ℂ (RatFunc ℂ) c) • m := (hact_C c m).symm
        rw [h1, map_smul, smul_eq_mul, ← Algebra.smul_def] }
  refine ⟨f, m0, α, ?_, ?_⟩
  · change αRF m0 = 1
    simp only [αRF, LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      LinearEquiv.coe_coe, smul_eq_mul, inv_mul_cancel₀ hi0]
  · intro m
    change αRF (f m) = RatFunc.X * αRF m
    rw [← hact_X m, map_smul, smul_eq_mul]

private lemma not_isSimple_of_not_scalarEnd {A B M N : Type*}
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    [IsSimpleModule A M] [IsSimpleModule B N]
    (hA : ¬ ScalarEnd A M) (hB : ¬ ScalarEnd B N) :
    letI := externalModule (A := A) (B := B) (M := M) (N := N)
    ¬ IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by
  let : Module (A ⊗[ℂ] B) (M ⊗[ℂ] N) := externalModule
  intro hsimp
  obtain ⟨f, m0, α, hα0, hαf⟩ := exists_ratFunc_functional hA
  obtain ⟨g, n0, β, hβ0, hβg⟩ := exists_ratFunc_functional hB
  let fC : Module.End ℂ M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c m => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul A c m, map_smul, algebraMap_smul] }
  let gC : Module.End ℂ N :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun c n => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul B c n, map_smul, algebraMap_smul] }
  let ΦC : Module.End ℂ (M ⊗[ℂ] N) :=
    TensorProduct.map fC LinearMap.id - TensorProduct.map LinearMap.id gC
  let Φ : Module.End (A ⊗[ℂ] B) (M ⊗[ℂ] N) :=
    { toFun := ΦC
      map_add' := map_add ΦC
      map_smul' := fun r z => by
        simp only [RingHom.id_apply]
        induction r using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul m n =>
            change ΦC ((a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n)) = (a ⊗ₜ[ℂ] b) • ΦC (m ⊗ₜ[ℂ] n)
            rw [externalModule_smul_tmul]
            simp only [ΦC, LinearMap.sub_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              smul_sub, externalModule_smul_tmul]
            change f (a • m) ⊗ₜ[ℂ] (b • n) - (a • m) ⊗ₜ[ℂ] g (b • n) =
              (a • f m) ⊗ₜ[ℂ] (b • n) - (a • m) ⊗ₜ[ℂ] (b • g n)
            rw [map_smul, map_smul]
          | add z1 z2 hz1 hz2 =>
            rw [smul_add, map_add, hz1, hz2, map_add, smul_add]
        | add r1 r2 hr1 hr2 =>
          rw [add_smul, map_add, hr1, hr2, add_smul] }
  -- Define Ψ : M ⊗[ℂ] N →ₗ[ℂ] RatFunc ℂ by Ψ(m ⊗ₜ n) = α m * β n
  let bil : M →ₗ[ℂ] N →ₗ[ℂ] RatFunc ℂ :=
    { toFun := fun m => (LinearMap.mul ℂ (RatFunc ℂ) (α m)).comp β
      map_add' := fun m1 m2 => by ext n; simp
      map_smul' := fun c m => by
        ext n
        simp only [LinearMap.comp_apply, LinearMap.mul_apply', map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
  let Ψ : M ⊗[ℂ] N →ₗ[ℂ] RatFunc ℂ := TensorProduct.lift bil
  have hΨ_Φ : ∀ z : M ⊗[ℂ] N, Ψ (Φ z) = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      change Ψ (f m ⊗ₜ[ℂ] n - m ⊗ₜ[ℂ] g n) = 0
      rw [map_sub]
      simp only [Ψ, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.mul_apply', hαf, hβg]
      ring
    | add z1 z2 hz1 hz2 =>
      rw [map_add, map_add, hz1, hz2, add_zero]
  have hΨ_ne : Ψ (m0 ⊗ₜ[ℂ] n0) ≠ 0 := by
    simp only [Ψ, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.mul_apply', hα0, hβ0, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true]
  -- Also Φ ≠ 0 because f is not scalar, so f m0 and m0 are ℂ-linearly independent
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    -- Use α and β' where β' sends g n0 to 0 and n0 to 1? Even simpler:
    -- Since f - 0 ≠ 0, f m0 and m0 cannot be ℂ-linearly dependent unless f is scalar:
    -- Actually, apply Ψ' : (m ⊗ₜ n) ↦ α m * γ n where γ : N →ₗ[ℂ] ℂ with γ n0 = 1!
    -- Wait: α(f m0) = X * 1 = X, while α(m0) = 1!
    -- Apply (α ⊗ γ) where γ : N →ₗ[ℂ] RatFunc ℂ has γ n0 = 1 and γ (g n0) = 0?
    -- No, we know β (g n0) = X, β n0 = 1, and if Φ(m0 ⊗ₜ n0) = 0 then f m0 ⊗ₜ n0 = m0 ⊗ₜ g n0!
    -- Since n0 ≠ 0 and f m0, m0 are ℂ-linearly independent (if f m0 = c • m0 then
    -- α(f m0) = c • α(m0) ⇒ X = c in RatFunc ℂ, impossible!), f m0 ⊗ₜ n0 ≠ m0 ⊗ₜ g n0!
    have hfm0_eq : f m0 ⊗ₜ[ℂ] n0 = m0 ⊗ₜ[ℂ] g n0 := by
      have h1 := LinearMap.congr_fun h0 (m0 ⊗ₜ[ℂ] n0)
      change f m0 ⊗ₜ[ℂ] n0 - m0 ⊗ₜ[ℂ] g n0 = 0 at h1
      exact sub_eq_zero.mp h1
    -- Pick a ℂ-linear functional δ : N →ₗ[ℂ] ℂ with δ n0 = 1 (since n0 ≠ 0 as β n0 = 1)
    have hn0_ne : n0 ≠ 0 := fun hn => by rw [hn, map_zero] at hβ0; exact zero_ne_one hβ0
    let bN := Module.Basis.ofVectorSpace ℂ N
    have hn_rep : bN.repr n0 ≠ 0 := fun h => hn0_ne (bN.repr.injective (by simpa using h))
    obtain ⟨j0, hj0⟩ := Finsupp.ne_iff.mp hn_rep
    let δ : N →ₗ[ℂ] ℂ := ((bN.repr n0 j0)⁻¹ • (Finsupp.lapply j0)).comp bN.repr.toLinearMap
    have hδ0 : δ n0 = 1 := by
      simp only [δ, LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
        LinearEquiv.coe_coe, smul_eq_mul, inv_mul_cancel₀ hj0]
    let bil2 : M →ₗ[ℂ] N →ₗ[ℂ] RatFunc ℂ :=
      { toFun := fun m => (LinearMap.lsmul ℂ (RatFunc ℂ) |>.flip (α m)).comp δ
        map_add' := fun m1 m2 => by ext n; simp [smul_add]
        map_smul' := fun c m => by
          ext n
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.lsmul_apply,
            map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    let Ψ2 : M ⊗[ℂ] N →ₗ[ℂ] RatFunc ℂ := TensorProduct.lift bil2
    have hEq := congr_arg Ψ2 hfm0_eq
    simp only [Ψ2, TensorProduct.lift.tmul, bil2, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.lsmul_apply, hδ0, one_smul,
      hαf, hα0, mul_one] at hEq
    -- hEq : RatFunc.X = (δ (g n0)) • (1 : RatFunc ℂ) = RatFunc.C (δ (g n0))
    have hpoly : (Polynomial.X : Polynomial ℂ) = Polynomial.C (δ (g n0)) := by
      apply RatFunc.algebraMap_injective ℂ
      have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X = RatFunc.X := rfl
      have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (δ (g n0))) =
          (δ (g n0)) • (1 : RatFunc ℂ) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [h1, h2]
      exact hEq
    have hdeg := congr_arg Polynomial.natDegree hpoly
    simp at hdeg
  -- By Schur's lemma on the simple module M ⊗ N, Φ ≠ 0 implies Φ is surjective!
  have hΦ_surj : Function.Surjective Φ := (end_bijective_of_ne_zero Φ hΦ_ne).2
  obtain ⟨z, hz⟩ := hΦ_surj (m0 ⊗ₜ[ℂ] n0)
  have h0 : Ψ (m0 ⊗ₜ[ℂ] n0) = 0 := by rw [← hz, hΨ_Φ z]
  exact hΨ_ne h0

private theorem main_proof : type_of% @OMA.S_mo_138156.main := by
  intro A B M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro hsimp
    by_contra hnot
    push Not at hnot
    exact not_isSimple_of_not_scalarEnd hnot.1 hnot.2 hsimp
  · rintro (hA | hB)
    · exact isSimple_of_scalarEnd_left hA
    · exact isSimple_of_scalarEnd_right hB

end OMA_mo_138156

theorem OMA.solution : type_of% @OMA.S_mo_138156.main := OMA_mo_138156.main_proof
