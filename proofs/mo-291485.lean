import OMAStatements.S_mo_291485

namespace Mo291485Proof

private lemma rightSocle_mul_mem_left {R : Type*} [Ring R] {a x : R}
    (hx : x ∈ OMA.S_mo_291485.rightSocle R) :
    a * x ∈ OMA.S_mo_291485.rightSocle R := by
  let S := OMA.S_mo_291485.rightSocle R
  let L : R →ₗ[Rᵐᵒᵖ] R :=
    { toFun := (a * ·)
      map_add' := mul_add a
      map_smul' := fun r z => (mul_assoc a z r.unop).symm }
  have hle : S ≤ S.comap L := by
    refine sSup_le fun m hm => ?_
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.range_subtype m, ← LinearMap.range_comp]
    have : IsSimpleModule Rᵐᵒᵖ m := isSimpleModule_iff_isAtom.mpr hm
    rcases (L ∘ₗ m.subtype).injective_or_eq_zero with hinj | hzero
    · exact le_sSup (isSimpleModule_iff_isAtom.mp
        (IsSimpleModule.congr (LinearEquiv.ofInjective _ hinj).symm))
    · rw [hzero, LinearMap.range_zero]
      exact bot_le
  exact hle hx

private lemma mem_rightSocleIdeal_iff {R : Type*} [Ring R] {x : R} :
    x ∈ OMA.S_mo_291485.rightSocleIdeal R ↔ x ∈ OMA.S_mo_291485.rightSocle R := by
  let S := OMA.S_mo_291485.rightSocle R
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' (S : Set R)
    (S.zero_mem) (fun hx hy => S.add_mem hx hy) (fun hx => S.neg_mem hx)
    (fun hy => rightSocle_mul_mem_left hy)
    (fun {a b} ha => S.smul_mem (MulOpposite.op b) ha)
  have hI (y : R) : y ∈ I ↔ y ∈ S := by simp [I]
  change x ∈ TwoSidedIdeal.span (S : Set R) ↔ x ∈ S
  have hle : TwoSidedIdeal.span (S : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (fun y hy => (hI y).mpr hy)
  exact ⟨fun hx => (hI x).mp (hle hx), fun hx => TwoSidedIdeal.subset_span hx⟩

private lemma isSemisimpleModule_rightSocle (R : Type*) [Ring R] :
    IsSemisimpleModule Rᵐᵒᵖ (OMA.S_mo_291485.rightSocle R) := by
  unfold OMA.S_mo_291485.rightSocle
  rw [sSup_eq_iSup]
  exact isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun m hm => by
    have : IsSimpleModule Rᵐᵒᵖ m := isSimpleModule_iff_isAtom.mpr hm
    infer_instance

private lemma mem_span_singleton_op_iff {R : Type*} [Ring R] {a y : R} :
    y ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔ ∃ r : R, a * r = y := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c.unop, hc⟩, fun ⟨r, hr⟩ => ⟨MulOpposite.op r, hr⟩⟩

private lemma mem_rightSocle_of_sq_mem {R : Type*} [Ring R]
    (hnil : ∀ x : R, IsNilpotent x → x ∈ OMA.S_mo_291485.rightSocle R)
    {x : R} (hx2 : x ^ 2 ∈ OMA.S_mo_291485.rightSocle R) :
    x ∈ OMA.S_mo_291485.rightSocle R := by
  let S := OMA.S_mo_291485.rightSocle R
  have : IsSemisimpleModule Rᵐᵒᵖ S := isSemisimpleModule_rightSocle R
  let P : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {x ^ 2}
  have hP_le : P ≤ S := Submodule.span_singleton_le_iff_mem _ _ |>.mpr hx2
  have : IsSemisimpleModule Rᵐᵒᵖ P :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hP_le) (Submodule.inclusion_injective hP_le)
  have : Module.Finite Rᵐᵒᵖ P := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (x ^ 2))
  have : IsArtinian Rᵐᵒᵖ P := inferInstance
  have : IsNoetherian Rᵐᵒᵖ P := inferInstance
  let Q : ℕ → Submodule Rᵐᵒᵖ R := fun n => Submodule.span Rᵐᵒᵖ {x ^ (n + 2)}
  have hQ_anti : Antitone Q := by
    intro m n hmn
    refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
    rw [mem_span_singleton_op_iff]
    refine ⟨x ^ (n - m), ?_⟩
    rw [← pow_add, show m + 2 + (n - m) = n + 2 by omega]
  have hQ_le_P : ∀ n, Q n ≤ P := fun n => hQ_anti (Nat.zero_le n)
  let chain : ℕ →o (Submodule Rᵐᵒᵖ P)ᵒᵈ :=
    { toFun := fun n => OrderDual.toDual ((Q n).comap P.subtype)
      monotone' := fun m n hmn => Submodule.comap_mono (hQ_anti hmn) }
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes chain
  have hQ_eq : ∀ m, k ≤ m → Q m = Q k := by
    intro m hkm
    have hcomap : (Q k).comap P.subtype = (Q m).comap P.subtype := hk m hkm
    refine le_antisymm (hQ_anti hkm) fun y hy => ?_
    have hyP : y ∈ P := hQ_le_P k hy
    have hy_in : (⟨y, hyP⟩ : P) ∈ (Q k).comap P.subtype := hy
    rw [hcomap] at hy_in
    exact hy_in
  let N : ℕ := k + 2
  let M : Submodule Rᵐᵒᵖ R := Q k
  have hM_eq_2N : Submodule.span Rᵐᵒᵖ ({x ^ (2 * N)} : Set R) = M := by
    have h2 : Q (2 * k + 2) = Q k := hQ_eq (2 * k + 2) (by omega)
    simpa [Q, M, N, show 2 * (k + 2) = 2 * k + 2 + 2 by omega] using h2
  have : IsNoetherian Rᵐᵒᵖ M := isNoetherian_of_le (hQ_le_P k)
  have hmul_mem : ∀ m : M, x ^ N * m.1 ∈ M := by
    intro m
    obtain ⟨r, hr⟩ := mem_span_singleton_op_iff.mp m.2
    refine hM_eq_2N.le (mem_span_singleton_op_iff.mpr ⟨r, ?_⟩)
    rw [show 2 * N = N + N by omega, pow_add, mul_assoc, hr]
  let φ : M →ₗ[Rᵐᵒᵖ] M :=
    { toFun := fun m => ⟨x ^ N * m.1, hmul_mem m⟩
      map_add' := fun a b => Subtype.ext (mul_add (x ^ N) a.1 b.1)
      map_smul' := fun r a => Subtype.ext (mul_assoc (x ^ N) a.1 r.unop).symm }
  have hφ_surj : Function.Surjective φ := by
    intro y
    have hy : y.1 ∈ Submodule.span Rᵐᵒᵖ ({x ^ (2 * N)} : Set R) := hM_eq_2N.symm ▸ y.2
    obtain ⟨r, hr⟩ := mem_span_singleton_op_iff.mp hy
    refine ⟨⟨x ^ N * r, mem_span_singleton_op_iff.mpr ⟨r, rfl⟩⟩, Subtype.ext ?_⟩
    change x ^ N * (x ^ N * r) = y.1
    rw [← mul_assoc, ← pow_add, ← two_mul, hr]
  have hφ_inj : Function.Injective φ :=
    IsNoetherian.injective_of_surjective_endomorphism φ hφ_surj
  have hxN_mem : x ^ N ∈ M := Submodule.subset_span (Set.mem_singleton (x ^ N))
  obtain ⟨e, he⟩ := hφ_surj ⟨x ^ N, hxN_mem⟩
  have hxe : x ^ N * e.1 = x ^ N := congrArg Subtype.val he
  have he2_mem : e.1 * e.1 ∈ M := M.smul_mem (MulOpposite.op e.1) e.2
  have he_idem : IsIdempotentElem e.1 := by
    have hEq : φ ⟨e.1 * e.1, he2_mem⟩ = φ e := by
      apply Subtype.ext
      change x ^ N * (e.1 * e.1) = x ^ N * e.1
      rw [← mul_assoc, hxe, hxe]
    exact congrArg Subtype.val (hφ_inj hEq)
  have hex_mem : e.1 * x ∈ M := M.smul_mem (MulOpposite.op x) e.2
  have hxe_mem : x * e.1 ∈ M := by
    obtain ⟨r, hr⟩ := mem_span_singleton_op_iff.mp e.2
    rw [mem_span_singleton_op_iff]
    refine ⟨x * r, ?_⟩
    rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc, hr]
  have hcomm_ex : Commute x e.1 := by
    have hEq : φ ⟨x * e.1, hxe_mem⟩ = φ ⟨e.1 * x, hex_mem⟩ := by
      apply Subtype.ext
      change x ^ N * (x * e.1) = x ^ N * (e.1 * x)
      rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc, hxe, ← mul_assoc, hxe,
        ← pow_succ', pow_succ]
    exact congrArg Subtype.val (hφ_inj hEq)
  have hnil_x1e : IsNilpotent (x * (1 - e.1)) := by
    refine ⟨N, ?_⟩
    have hcomm_1e : Commute x (1 - e.1) := (Commute.one_right x).sub_right hcomm_ex
    have h1e_idem : IsIdempotentElem (1 - e.1) := he_idem.one_sub
    have h1e_pow : (1 - e.1) ^ N = 1 - e.1 := by
      have hN : N = (k + 1) + 1 := rfl
      rw [hN]
      exact h1e_idem.pow_succ_eq (k + 1)
    rw [hcomm_1e.mul_pow, h1e_pow, mul_sub, mul_one, hxe, sub_self]
  have hx1e_mem : x * (1 - e.1) ∈ S := hnil _ hnil_x1e
  have hxe_S : x * e.1 ∈ S := hP_le (hQ_le_P k hxe_mem)
  have hx_eq : x = x * (1 - e.1) + x * e.1 := by
    rw [mul_sub, mul_one, sub_add_cancel]
  rw [hx_eq]
  exact S.add_mem hx1e_mem hxe_S

private lemma eq_zero_of_mul_self_eq_zero {R : Type*} [Ring R]
    (hnil : ∀ x : R, IsNilpotent x → x ∈ OMA.S_mo_291485.rightSocle R)
    {a : (OMA.S_mo_291485.rightSocleIdeal R).ringCon.Quotient} (ha : a * a = 0) : a = 0 := by
  let S := OMA.S_mo_291485.rightSocleIdeal R
  obtain ⟨x, rfl⟩ := S.ringCon.mk'_surjective a
  have hsq : S.ringCon.mk' (x ^ 2) = 0 := by
    simpa [pow_two, map_mul] using ha
  have hx2 : x ^ 2 ∈ OMA.S_mo_291485.rightSocle R := by
    rw [← mem_rightSocleIdeal_iff, TwoSidedIdeal.mem_iff, ← RingCon.eq]
    exact hsq
  have hx : x ∈ OMA.S_mo_291485.rightSocle R :=
    mem_rightSocle_of_sq_mem hnil hx2
  rw [← mem_rightSocleIdeal_iff, TwoSidedIdeal.mem_iff, ← RingCon.eq] at hx
  exact hx

end Mo291485Proof

theorem OMA.solution : type_of% @OMA.S_mo_291485.main := by
  intro R _ hnil e he r
  have ha0 : e * r * (1 - e) = 0 := by
    apply Mo291485Proof.eq_zero_of_mul_self_eq_zero hnil
    calc
      e * r * (1 - e) * (e * r * (1 - e))
          = e * r * ((1 - e) * e) * r * (1 - e) := by simp [mul_assoc]
      _ = 0 := by simp [he.one_sub_mul_self]
  have hb0 : (1 - e) * r * e = 0 := by
    apply Mo291485Proof.eq_zero_of_mul_self_eq_zero hnil
    calc
      (1 - e) * r * e * ((1 - e) * r * e)
          = (1 - e) * r * (e * (1 - e)) * r * e := by simp [mul_assoc]
      _ = 0 := by simp [he.mul_one_sub_self]
  have h1 : e * r = e * r * e := by
    have : e * r - e * r * e = 0 := by simpa [mul_sub, mul_one, mul_assoc] using ha0
    exact sub_eq_zero.mp this
  have h2 : r * e = e * r * e := by
    have : r * e - e * r * e = 0 := by simpa [sub_mul, one_mul, mul_assoc] using hb0
    exact sub_eq_zero.mp this
  exact h1.trans h2.symm
