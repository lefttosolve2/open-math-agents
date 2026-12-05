import OMAStatements.S_mo_201516

namespace MO201516Proof

open scoped BigOperators Classical
open OMA.S_mo_201516

section EndAlgebra

variable {F : Type} [Field F]

private lemma mulVecLin_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) F) (k : ℕ) :
    M.mulVecLin ^ k = (M ^ k).mulVecLin := by
  induction k with
  | zero =>
    apply LinearMap.ext
    intro v
    simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    apply LinearMap.ext
    intro v
    change M.mulVec ((M ^ k).mulVec v) = (M * M ^ k).mulVec v
    exact Matrix.mulVec_mulVec v M (M ^ k)

private lemma linearIndependent_unit {V : Type*} [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : LinearIndependent F (fun _ : Unit => v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  cases u
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hg
  exact (smul_eq_zero.mp hg).resolve_right hv

private noncomputable def projOfIsCompl {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V) (h : IsCompl U W) : V →ₗ[F] U :=
  (LinearMap.fst F U W).comp (Submodule.prodEquivOfIsCompl U W h).symm.toLinearMap

private lemma projOfIsCompl_apply_left {V : Type*} [AddCommGroup V] [Module F V]
    {U W : Submodule F V} (h : IsCompl U W) (u : U) :
    projOfIsCompl U W h (u : V) = u := by
  have h1 : (Submodule.prodEquivOfIsCompl U W h).symm (u : V) = (u, 0) := by
    apply (Submodule.prodEquivOfIsCompl U W h).injective
    simp
  simp [projOfIsCompl, h1]

private lemma projOfIsCompl_apply_right {V : Type*} [AddCommGroup V] [Module F V]
    {U W : Submodule F V} (h : IsCompl U W) (w : W) :
    projOfIsCompl U W h (w : V) = 0 := by
  have h1 : (Submodule.prodEquivOfIsCompl U W h).symm (w : V) = (0, w) := by
    apply (Submodule.prodEquivOfIsCompl U W h).injective
    simp
  simp [projOfIsCompl, h1]

private lemma ker_projOfIsCompl {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V) (h : IsCompl U W) :
    LinearMap.ker (projOfIsCompl U W h) = W := by
  ext v
  simp only [LinearMap.mem_ker, projOfIsCompl, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.fst_apply]
  constructor
  · intro hv
    set p := (Submodule.prodEquivOfIsCompl U W h).symm v
    have hp1 : p.1 = 0 := hv
    have hv_eq : v = (p.1 : V) + (p.2 : V) := by
      have := (Submodule.prodEquivOfIsCompl U W h).apply_symm_apply v
      simpa [p] using this.symm
    rw [hv_eq, hp1, ZeroMemClass.coe_zero, zero_add]
    exact p.2.2
  · intro hv
    have h1 := projOfIsCompl_apply_right h ⟨v, hv⟩
    simpa [projOfIsCompl] using h1

private lemma ker_pow_mono {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) : Monotone (fun k : ℕ => LinearMap.ker (T ^ k)) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]

private lemma ker_pow_eq_of_eq_succ {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {k : ℕ} (hk : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1))) :
    ∀ j : ℕ, LinearMap.ker (T ^ (k + j)) = LinearMap.ker (T ^ k) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have h1 : T x ∈ LinearMap.ker (T ^ (k + j)) := by
        rw [LinearMap.mem_ker]
        have heq : T ^ (k + (j + 1)) = (T ^ (k + j)) * T := by
          rw [← Nat.add_assoc, pow_succ]
        rw [heq, Module.End.mul_apply] at hx
        exact hx
      rw [ih, LinearMap.mem_ker] at h1
      have h2 : x ∈ LinearMap.ker (T ^ (k + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
        exact h1
      rwa [← hk] at h2
    · exact ker_pow_mono T (Nat.le_add_right k (j + 1))

private lemma nilpotent_pow_finrank {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) {N : ℕ} (hN : T ^ N = 0) :
    T ^ (Module.finrank F V) = 0 := by
  set d := Module.finrank F V
  by_cases hstab : ∃ k ≤ d, LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1))
  · rcases hstab with ⟨k, hkd, hk⟩
    have htop : LinearMap.ker (T ^ k) = ⊤ := by
      rw [← ker_pow_eq_of_eq_succ T hk N]
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      rw [pow_add, Module.End.mul_apply, hN, LinearMap.zero_apply, map_zero]
    have htopd : LinearMap.ker (T ^ d) = ⊤ :=
      top_unique (htop ▸ ker_pow_mono T hkd)
    ext x
    have hx : x ∈ LinearMap.ker (T ^ d) := htopd.symm ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hx
  · push Not at hstab
    have hinc : ∀ k ≤ d, k ≤ Module.finrank F (LinearMap.ker (T ^ k)) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) :=
          lt_of_le_of_ne (ker_pow_mono T (Nat.le_succ k)) (hstab k (Nat.le_of_succ_le hk))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (Nat.le_of_succ_le hk)
        omega
    have hge : d ≤ Module.finrank F (LinearMap.ker (T ^ d)) := hinc d le_rfl
    have hle : Module.finrank F (LinearMap.ker (T ^ d)) ≤ d := Submodule.finrank_le _
    have htopd : LinearMap.ker (T ^ d) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm hle hge)
    ext x
    have hx : x ∈ LinearMap.ker (T ^ d) := htopd.symm ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hx

private lemma pow_add_eq_of_stabilize {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {N : ℕ} (hN : T ^ (N + 1) = T ^ N) :
    ∀ j : ℕ, T ^ (N + j) = T ^ N := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', ih, ← pow_succ', hN]

private lemma apply_pow_mem_ker_sub {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {N : ℕ} (hN : T ^ (N + 1) = T ^ N) (v : V) :
    (T ^ N) v ∈ LinearMap.ker (LinearMap.id - T) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have := LinearMap.congr_fun hN v
  rw [pow_succ', Module.End.mul_apply] at this
  exact this.symm

private lemma sub_pow_mem_ker_pow {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {N : ℕ} (hN : T ^ (N + 1) = T ^ N) (v : V) :
    v - (T ^ N) v ∈ LinearMap.ker (T ^ N) := by
  rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add,
    pow_add_eq_of_stabilize T hN N, sub_self]

private lemma isCompl_ker_sub_ker_pow {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {N : ℕ} (hN : T ^ (N + 1) = T ^ N) :
    IsCompl (LinearMap.ker (LinearMap.id - T)) (LinearMap.ker (T ^ N)) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv1
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hv2
    have hfix : ∀ m : ℕ, (T ^ m) v = v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hv1.symm]
    rw [hfix N] at hv2
    exact hv2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    exact ⟨(T ^ N) v, apply_pow_mem_ker_sub T hN v,
      v - (T ^ N) v, sub_pow_mem_ker_pow T hN v, add_sub_cancel _ _⟩

private lemma stabilize_pow_eq_finrank {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) {N : ℕ} (hN : T ^ (N + 1) = T ^ N) :
    T ^ (Module.finrank F V) = T ^ N := by
  set d := Module.finrank F V
  set K := LinearMap.ker (T ^ N)
  have hKinv : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
  let TK : Module.End F K := T.restrict hKinv
  have hTKpow : ∀ m (x : K), ((TK ^ m) x : V) = (T ^ m) (x : V) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      exact congrArg T (ih x)
  have hTKN : TK ^ N = 0 := by
    ext x
    have hx := x.2
    rw [LinearMap.mem_ker] at hx
    simp [hTKpow N x, hx]
  have hTKd : TK ^ (Module.finrank F K) = 0 := nilpotent_pow_finrank TK hTKN
  have hKd : Module.finrank F K ≤ d := Submodule.finrank_le K
  have hTd_on_K : ∀ x ∈ K, (T ^ d) x = 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hKd
    rw [hc, add_comm, pow_add, Module.End.mul_apply]
    have h0 : (T ^ Module.finrank F K) x = 0 := by
      have := LinearMap.congr_fun hTKd ⟨x, hx⟩
      simpa [hTKpow (Module.finrank F K) ⟨x, hx⟩] using congrArg Subtype.val this
    rw [h0, map_zero]
  ext v
  have hv : v = (T ^ N) v + (v - (T ^ N) v) := (add_sub_cancel _ _).symm
  have hfix : ∀ m : ℕ, (T ^ m) ((T ^ N) v) = (T ^ N) v := by
    intro m
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add_eq_of_stabilize T hN m]
  conv_lhs => rw [hv]
  rw [map_add, hfix d, hTd_on_K _ (sub_pow_mem_ker_pow T hN v), add_zero]

private lemma stabilize_iff_finrank {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) {m : ℕ} (hm : Module.finrank F V ≤ m) :
    T ^ (m + 1) = T ^ m ↔ T ^ (Module.finrank F V + 1) = T ^ (Module.finrank F V) := by
  constructor
  · intro h
    have h1 := stabilize_pow_eq_finrank T h
    rw [pow_succ', h1, ← pow_succ', h, ← h1]
  · intro h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := pow_add_eq_of_stabilize T h c
    have h2 := pow_add_eq_of_stabilize T h (c + 1)
    rw [← Nat.add_assoc] at h2
    exact h2.trans h1.symm

end EndAlgebra

section PsiKernel

variable {F : Type} [Field F] [Fintype F]

private noncomputable def psiEnd {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) : ℤ := by
  classical
  let r := Module.finrank F V
  exact if T ^ (r + 1) = T ^ r then
    let k := Module.finrank F (LinearMap.ker (LinearMap.id - T))
    (-1 : ℤ) ^ (r - k) * ((Fintype.card F : ℤ) ^ Nat.choose k 2)
  else 0

private lemma psiEnd_conj {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (e : V ≃ₗ[F] W) (T : Module.End F V) :
    psiEnd (F := F) (e.conj T) = psiEnd (F := F) T := by
  classical
  have hfr : Module.finrank F W = Module.finrank F V := e.symm.finrank_eq
  have hpow : ∀ m : ℕ, (e.conj T) ^ m = e.conj (T ^ m) := by
    intro m
    induction m with
    | zero =>
      apply LinearMap.ext
      intro w
      change w = e (e.symm w)
      exact (e.apply_symm_apply w).symm
    | succ m ih =>
      rw [pow_succ', pow_succ', ih]
      apply LinearMap.ext
      intro w
      change e (T (e.symm (e ((T ^ m) (e.symm w))))) = e (T ((T ^ m) (e.symm w)))
      rw [e.symm_apply_apply]
  have hstab : (e.conj T) ^ (Module.finrank F W + 1) = (e.conj T) ^ (Module.finrank F W) ↔
      T ^ (Module.finrank F V + 1) = T ^ (Module.finrank F V) := by
    rw [hfr, hpow, hpow]
    exact e.conj.injective.eq_iff
  have hker : Module.finrank F (LinearMap.ker (LinearMap.id - e.conj T)) =
      Module.finrank F (LinearMap.ker (LinearMap.id - T)) := by
    have hmap : LinearMap.ker (LinearMap.id - e.conj T) =
        (LinearMap.ker (LinearMap.id - T)).map e.toLinearMap := by
      ext w
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have h1 : e.conj T w = e (T (e.symm w)) := rfl
        rw [h1, sub_eq_zero] at hw
        have h2 := congrArg e.symm hw
        simp only [LinearEquiv.symm_apply_apply] at h2
        exact sub_eq_zero.mpr h2
      · rintro ⟨v, hv, rfl⟩
        rw [sub_eq_zero] at hv ⊢
        change e v = e (T (e.symm (e v)))
        rw [e.symm_apply_apply, ← hv]
    rw [hmap]
    exact LinearEquiv.finrank_map_eq e _
  unfold psiEnd
  rw [hfr, hker]
  by_cases h : T ^ (Module.finrank F V + 1) = T ^ (Module.finrank F V)
  · have h' : (e.conj T) ^ (Module.finrank F V + 1) = (e.conj T) ^ (Module.finrank F V) := by
      rw [← hfr]
      exact hstab.mpr h
    simp [h, h']
  · have h' : ¬ (e.conj T) ^ (Module.finrank F V + 1) = (e.conj T) ^ (Module.finrank F V) := by
      rw [← hfr]
      exact mt hstab.mp h
    simp [h, h']

private lemma psiEnd_id {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    psiEnd (F := F) (LinearMap.id : Module.End F V) =
      (Fintype.card F : ℤ) ^ Nat.choose (Module.finrank F V) 2 := by
  classical
  unfold psiEnd
  have h1 : (LinearMap.id : Module.End F V) ^ (Module.finrank F V + 1) =
      (LinearMap.id : Module.End F V) ^ (Module.finrank F V) := by
    simp
  have hker : LinearMap.ker (LinearMap.id - (LinearMap.id : Module.End F V)) = ⊤ := by
    simp
  rw [if_pos h1]
  dsimp only
  rw [hker, finrank_top]
  simp

private lemma psiEnd_of_bijective_ne_id {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) (hbij : Function.Bijective T)
    (hne : T ≠ LinearMap.id) : psiEnd (F := F) T = 0 := by
  classical
  unfold psiEnd
  rw [if_neg]
  intro hstab
  apply hne
  apply LinearMap.ext
  intro x
  have hpow : Function.Injective (T ^ (Module.finrank F V)) := by
    have : ∀ m : ℕ, Function.Injective (T ^ m) := by
      intro m
      induction m with
      | zero => exact Function.injective_id
      | succ m ih =>
        rw [pow_succ']
        exact hbij.1.comp ih
    exact this _
  apply hpow
  have := LinearMap.congr_fun hstab x
  rw [pow_succ, Module.End.mul_apply] at this
  exact this

end PsiKernel

section CharpolyAndFibers

variable {F : Type} [Field F]

private lemma submatrix_pow_of_col_zero {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (hcol : ∀ i : Fin (d + 1), M i 0 = 0) :
    ∀ k : ℕ, (M ^ k).submatrix Fin.succ Fin.succ = (M.submatrix Fin.succ Fin.succ) ^ k := by
  intro k
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : M 0 j.succ = M 0 j.succ := rfl
    have hmk : (M ^ k) i.succ 0 = 0 := by
      cases k with
      | zero =>
        simp [Fin.succ_ne_zero]
      | succ k' =>
        rw [pow_succ, Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [hcol l, mul_zero]
    rw [hmk, zero_mul, zero_add]

private lemma charpoly_of_nilpotent :
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) F), M ^ d = 0 →
      M.charpoly = Polynomial.X ^ d := by
  intro d
  induction d with
  | zero =>
    intro M _
    have hdeg := M.charpoly_natDegree_eq_dim
    have hmon := M.charpoly_monic
    simp only [Fintype.card_fin] at hdeg
    exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  | succ d ih =>
    intro M hMd
    have hnotinj : ¬ Function.Injective M.mulVec := by
      intro hinj
      have hpow : ∀ k, Function.Injective (M ^ k).mulVec := by
        intro k
        induction k with
        | zero =>
          intro x y h
          simpa using h
        | succ k ihk =>
          intro x y h
          apply ihk
          apply hinj
          simpa [pow_succ', Matrix.mulVec_mulVec] using h
      have h0 : (M ^ (d + 1)).mulVec (Pi.single 0 1) = (M ^ (d + 1)).mulVec 0 := by
        rw [hMd, Matrix.zero_mulVec, Matrix.zero_mulVec]
      have h1 := hpow (d + 1) h0
      have h2 := congrFun h1 0
      simp at h2
    obtain ⟨v, hv_ne, hv0⟩ : ∃ v : Fin (d + 1) → F, v ≠ 0 ∧ M.mulVec v = 0 := by
      by_contra hall
      push Not at hall
      apply hnotinj
      intro x y hxy
      by_contra hne
      have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
      have hmv : M.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      exact hall (x - y) hdiff hmv
    let L : Submodule F (Fin (d + 1) → F) := Submodule.span F {v}
    have hfrL : Module.finrank F L = 1 := finrank_span_singleton hv_ne
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
    have hfrW : Module.finrank F W = d := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L W
      rw [hW.codisjoint.eq_top, hW.disjoint.eq_bot, finrank_top, finrank_bot,
        add_zero, hfrL, Module.finrank_fin_fun] at hsum
      omega
    have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
    have hvL_ne : (⟨v, hvL⟩ : L) ≠ 0 := fun h => hv_ne (congrArg Subtype.val h)
    let b1 : Module.Basis Unit F L :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_unit hvL_ne) (by simp [hfrL])
    let b0 : Module.Basis (Fin d) F W := (Module.finBasis F W).reindex (finCongr hfrW)
    let bprod : Module.Basis (Unit ⊕ Fin d) F (L × W) := b1.prod b0
    let eprod : (L × W) ≃ₗ[F] (Fin (d + 1) → F) := Submodule.prodEquivOfIsCompl L W hW
    let eidx : Fin (d + 1) ≃ Unit ⊕ Fin d :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun s => by cases s with | inl u => cases u; rfl | inr j => rfl }
    let b : Module.Basis (Fin (d + 1)) F (Fin (d + 1) → F) := (bprod.map eprod).reindex eidx.symm
    have hb0 : b 0 = v := by
      simp [b, bprod, b1, eprod, eidx]
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
      LinearMap.toMatrix (Pi.basisFun F (Fin (d + 1))) b LinearMap.id
    let P : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
      LinearMap.toMatrix b (Pi.basisFun F (Fin (d + 1))) LinearMap.id
    have hPQ : P * Q = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hQP : Q * P = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    let N : Matrix (Fin (d + 1)) (Fin (d + 1)) F := LinearMap.toMatrix b b M.mulVecLin
    have htoMat : LinearMap.toMatrix (Pi.basisFun F (Fin (d + 1)))
        (Pi.basisFun F (Fin (d + 1))) M.mulVecLin = M := by
      ext i j
      simp [Matrix.mulVec_single]
    have hN_eq : N = Q * M * P := by
      calc N = LinearMap.toMatrix b b (LinearMap.id.comp (M.mulVecLin.comp LinearMap.id)) := rfl
        _ = Q * LinearMap.toMatrix b (Pi.basisFun F (Fin (d + 1))) (M.mulVecLin.comp LinearMap.id) := by
          rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d + 1)))]
        _ = Q * (LinearMap.toMatrix (Pi.basisFun F (Fin (d + 1))) (Pi.basisFun F (Fin (d + 1))) M.mulVecLin * P) := by
          rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d + 1)))]
        _ = Q * M * P := by
          rw [htoMat, Matrix.mul_assoc]
    have hchar : M.charpoly = N.charpoly := by
      rw [hN_eq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have hNcol0 : ∀ i : Fin (d + 1), N i 0 = 0 := by
      intro i
      have hMv : M.mulVecLin (b 0) = 0 := by simpa [hb0] using hv0
      simp only [N, LinearMap.toMatrix_apply, hMv, map_zero, Finsupp.zero_apply]
    have hNd : N ^ (d + 1) = 0 := by
      have hpow : ∀ k, N ^ k = Q * M ^ k * P := by
        intro k
        induction k with
        | zero => simp [hQP]
        | succ k ihk =>
          rw [pow_succ, ihk, hN_eq, pow_succ]
          calc Q * M ^ k * P * (Q * M * P)
              = Q * M ^ k * (P * Q) * M * P := by simp only [Matrix.mul_assoc]
            _ = Q * (M ^ k * M) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hpow (d + 1), hMd, Matrix.mul_zero, Matrix.zero_mul]
    let N' : Matrix (Fin d) (Fin d) F := N.submatrix Fin.succ Fin.succ
    have hN'd : N' ^ d = 0 := by
      have hN'pow : N' ^ (d + 1) = 0 := by
        rw [← submatrix_pow_of_col_zero N hNcol0 (d + 1), hNd]
        rfl
      have hlinpow : N'.mulVecLin ^ (d + 1) = 0 := by
        rw [mulVecLin_pow, hN'pow]
        simp
      have hlinfin : N'.mulVecLin ^ d = 0 := by
        have := nilpotent_pow_finrank N'.mulVecLin hlinpow
        simpa using this
      have hmat : (N' ^ d).mulVecLin = 0 := by
        simpa [← mulVecLin_pow] using hlinfin
      ext i j
      have := congrFun (LinearMap.congr_fun hmat (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    have hN'char : N'.charpoly = Polynomial.X ^ d := ih N' hN'd
    rw [hchar, Matrix.charpoly, Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin d, (-1 : Polynomial F) ^ (i.succ : ℕ) *
        N.charmatrix i.succ 0 * (N.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hij : i.succ ≠ 0 := Fin.succ_ne_zero i
      have hcm : N.charmatrix i.succ 0 = 0 := by
        simp [Matrix.charmatrix, Matrix.scalar_apply, hij, hNcol0 i.succ]
      rw [hcm, mul_zero, zero_mul]
    rw [hrest, add_zero]
    have hcm00 : N.charmatrix 0 0 = Polynomial.X := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, hNcol0 0]
    have hsub : N.charmatrix.submatrix (Fin.succAbove 0) Fin.succ = N'.charmatrix := by
      apply Matrix.ext
      intro i j
      simp [N', Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succAbove_zero]
    rw [hcm00, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [← Matrix.charpoly, hN'char, pow_succ']

private lemma charpoly_of_typeB {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) F)
    (hstab : M.mulVecLin ^ (d + 1) = M.mulVecLin ^ d)
    (hker1 : Module.finrank F (LinearMap.ker (LinearMap.id - M.mulVecLin)) = 1) :
    M.charpoly = Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hcomp := isCompl_ker_sub_ker_pow M.mulVecLin hstab
    set K1 := LinearMap.ker (LinearMap.id - M.mulVecLin)
    set K0 := LinearMap.ker (M.mulVecLin ^ (d' + 1))
    have hfr0 : Module.finrank F K0 = d' := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq K1 K0
      rw [hcomp.codisjoint.eq_top, hcomp.disjoint.eq_bot, finrank_top, finrank_bot,
        add_zero, hker1, Module.finrank_fin_fun] at hsum
      omega
    have hK1_pos : 0 < Module.finrank F K1 := by omega
    obtain ⟨⟨z, hzK1⟩, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK1_pos
    have hz_ne' : z ≠ 0 := fun h => hz_ne (Subtype.ext h)
    have hz_fix : M.mulVec z = z := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hzK1
      exact hzK1.symm
    let b0 : Module.Basis (Fin d') F K0 :=
      (Module.finBasis F K0).reindex (finCongr hfr0)
    let b1 : Module.Basis Unit F K1 := by
      have hlin : LinearIndependent F (fun _ : Unit => (⟨z, hzK1⟩ : K1)) :=
        linearIndependent_unit hz_ne
      have hcard : Fintype.card Unit = Module.finrank F K1 := by simp [hker1]
      exact basisOfLinearIndependentOfCardEqFinrank hlin hcard
    let bprod : Module.Basis (Unit ⊕ Fin d') F (K1 × K0) := b1.prod b0
    let eprod : (K1 × K0) ≃ₗ[F] (Fin (d' + 1) → F) := Submodule.prodEquivOfIsCompl K1 K0 hcomp
    let eidx : Fin (d' + 1) ≃ Unit ⊕ Fin d' :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun s => by cases s with | inl u => cases u; rfl | inr j => rfl }
    let b : Module.Basis (Fin (d' + 1)) F (Fin (d' + 1) → F) := (bprod.map eprod).reindex eidx.symm
    have hb0 : b 0 = z := by
      simp [b, bprod, b1, eprod, eidx]
    have hbsucc : ∀ j : Fin d', b j.succ = (b0 j : Fin (d' + 1) → F) := by
      intro j
      simp [b, bprod, eprod, eidx]
    let Q : Matrix (Fin (d' + 1)) (Fin (d' + 1)) F :=
      LinearMap.toMatrix (Pi.basisFun F (Fin (d' + 1))) b LinearMap.id
    let P : Matrix (Fin (d' + 1)) (Fin (d' + 1)) F :=
      LinearMap.toMatrix b (Pi.basisFun F (Fin (d' + 1))) LinearMap.id
    have hPQ : P * Q = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hQP : Q * P = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    let N : Matrix (Fin (d' + 1)) (Fin (d' + 1)) F := LinearMap.toMatrix b b M.mulVecLin
    have htoMat : ∀ X : Matrix (Fin (d' + 1)) (Fin (d' + 1)) F,
        LinearMap.toMatrix (Pi.basisFun F (Fin (d' + 1)))
          (Pi.basisFun F (Fin (d' + 1))) X.mulVecLin = X := by
      intro X
      ext i j
      simp [Matrix.mulVec_single]
    have hN_eq : N = Q * M * P := by
      calc N = LinearMap.toMatrix b b (LinearMap.id.comp (M.mulVecLin.comp LinearMap.id)) := rfl
        _ = Q * LinearMap.toMatrix b (Pi.basisFun F (Fin (d' + 1))) (M.mulVecLin.comp LinearMap.id) := by
          rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d' + 1)))]
        _ = Q * (LinearMap.toMatrix (Pi.basisFun F (Fin (d' + 1))) (Pi.basisFun F (Fin (d' + 1))) M.mulVecLin * P) := by
          rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d' + 1)))]
        _ = Q * M * P := by
          rw [htoMat M, Matrix.mul_assoc]
    have hchar : M.charpoly = N.charpoly := by
      rw [hN_eq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have hNcol0 : ∀ i : Fin (d' + 1), N i 0 = if i = 0 then 1 else 0 := by
      intro i
      have hMz : M.mulVecLin (b 0) = b 0 := by simpa [hb0] using hz_fix
      simp only [N, LinearMap.toMatrix_apply]
      rw [hMz, b.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    have hNrow0 : ∀ j : Fin d', N 0 j.succ = 0 := by
      intro j
      have hK0_mem : M.mulVecLin (b j.succ) ∈ K0 := by
        rw [hbsucc j]
        have hx := (b0 j).2
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
      have hrepr : b.repr (M.mulVecLin (b j.succ)) 0 = 0 := by
        let y : K0 := ⟨M.mulVecLin (b j.succ), hK0_mem⟩
        have hy_eq : M.mulVecLin (b j.succ) = ∑ k : Fin d', (b0.repr y k) • b k.succ := by
          have hsum := congrArg Subtype.val (b0.sum_repr y)
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
          change (y : Fin (d' + 1) → F) = _
          rw [← hsum]
          apply Finset.sum_congr rfl
          intro k _
          rw [hbsucc k]
        rw [hy_eq, map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro k _
        rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm,
          smul_zero]
      simpa [N, LinearMap.toMatrix_apply] using hrepr
    let N' : Matrix (Fin d') (Fin d') F := N.submatrix Fin.succ Fin.succ
    have hN'pow_eq : ∀ k : ℕ, (N ^ k).submatrix Fin.succ Fin.succ = N' ^ k := by
      intro k
      induction k with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        rw [hNrow0 j, mul_zero, zero_add]
        rfl
    have hN'nil : N' ^ (d' + 1) = 0 := by
      rw [← hN'pow_eq (d' + 1)]
      ext i j
      have hpow : ∀ k, N ^ k = Q * M ^ k * P := by
        intro k
        induction k with
        | zero => simp [hQP]
        | succ k ihk =>
          rw [pow_succ, ihk, hN_eq, pow_succ]
          calc Q * M ^ k * P * (Q * M * P)
              = Q * M ^ k * (P * Q) * M * P := by simp only [Matrix.mul_assoc]
            _ = Q * (M ^ k * M) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hNpow : N ^ (d' + 1) = LinearMap.toMatrix b b (M.mulVecLin ^ (d' + 1)) := by
        rw [mulVecLin_pow, hpow (d' + 1)]
        symm
        calc LinearMap.toMatrix b b (LinearMap.id.comp ((M ^ (d' + 1)).mulVecLin.comp LinearMap.id))
            = Q * LinearMap.toMatrix b (Pi.basisFun F (Fin (d' + 1))) ((M ^ (d' + 1)).mulVecLin.comp LinearMap.id) := by
              rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d' + 1)))]
          _ = Q * (LinearMap.toMatrix (Pi.basisFun F (Fin (d' + 1))) (Pi.basisFun F (Fin (d' + 1)))
                (M ^ (d' + 1)).mulVecLin * P) := by
              rw [LinearMap.toMatrix_comp _ (Pi.basisFun F (Fin (d' + 1)))]
          _ = Q * M ^ (d' + 1) * P := by
              rw [htoMat (M ^ (d' + 1)), Matrix.mul_assoc]
      simp only [Matrix.submatrix_apply, hNpow, LinearMap.toMatrix_apply, Matrix.zero_apply]
      have hzero : (M.mulVecLin ^ (d' + 1)) (b j.succ) = 0 := by
        rw [hbsucc j]
        exact (b0 j).2
      rw [hzero, map_zero, Finsupp.zero_apply]
    have hN'd : N' ^ d' = 0 := by
      have hlinpow : N'.mulVecLin ^ (d' + 1) = 0 := by
        rw [mulVecLin_pow, hN'nil]
        simp
      have hlinfin : N'.mulVecLin ^ d' = 0 := by
        have := nilpotent_pow_finrank N'.mulVecLin hlinpow
        simpa using this
      have hmat : (N' ^ d').mulVecLin = 0 := by
        simpa [← mulVecLin_pow] using hlinfin
      ext i j
      have := congrFun (LinearMap.congr_fun hmat (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    have hN'char : N'.charpoly = Polynomial.X ^ d' := charpoly_of_nilpotent d' N' hN'd
    rw [hchar, Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin d', (-1 : Polynomial F) ^ (i.succ : ℕ) *
        N.charmatrix i.succ 0 * (N.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hij : i.succ ≠ 0 := Fin.succ_ne_zero i
      have hcm : N.charmatrix i.succ 0 = 0 := by
        simp [Matrix.charmatrix, Matrix.scalar_apply, hij, hNcol0 i.succ]
      rw [hcm, mul_zero, zero_mul]
    rw [hrest, add_zero]
    have hcm00 : N.charmatrix 0 0 = Polynomial.X - 1 := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, hNcol0 0]
    have hsub : N.charmatrix.submatrix (Fin.succAbove 0) Fin.succ = N'.charmatrix := by
      apply Matrix.ext
      intro i j
      simp [N', Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succAbove_zero]
    rw [hcm00, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel]
    rw [← Matrix.charpoly, hN'char, mul_comm]

private def matOfCol {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) F)
    (w : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  fun i j => if j = ⟨d - 1, by omega⟩ then w i else A i j

private lemma charpoly_matOfCol_linear {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) F) (_hAlast : ∀ i, A i ⟨d - 1, by omega⟩ = 0) :
    ∃ L : (Fin d → F) →ₗ[F] Polynomial F,
      ∀ w : Fin d → F, (matOfCol hd A w).charpoly = (matOfCol hd A 0).charpoly - L w := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let C0 : Matrix (Fin d) (Fin d) (Polynomial F) := (matOfCol hd A 0).charmatrix
  let Q : Fin d → Polynomial F := fun i =>
    ∑ σ : Equiv.Perm (Fin d),
      if σ last = i then
        (Equiv.Perm.sign σ : ℤ) • ∏ j ∈ Finset.univ.erase last, C0 (σ j) j
      else 0
  let L : (Fin d → F) →ₗ[F] Polynomial F :=
    { toFun := fun w => ∑ i : Fin d, Polynomial.C (w i) * Q i
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
          Algebra.smul_def, Polynomial.algebraMap_eq, Finset.mul_sum, mul_assoc] }
  refine ⟨L, fun w => ?_⟩
  have hcm_ne : ∀ i j, j ≠ last → (matOfCol hd A w).charmatrix i j = C0 i j := by
    intro i j hj
    simp [C0, matOfCol, last, Matrix.charmatrix, Matrix.scalar_apply, hj]
  have hcm_last : ∀ i, (matOfCol hd A w).charmatrix i last = C0 i last - Polynomial.C (w i) := by
    intro i
    simp [C0, matOfCol, last, Matrix.charmatrix, Matrix.scalar_apply]
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_apply, Matrix.det_apply]
  have hL : L w = ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℤ) •
        (Polynomial.C (w (σ last)) * ∏ j ∈ Finset.univ.erase last, C0 (σ j) j) := by
    change ∑ i : Fin d, Polynomial.C (w i) * Q i = _
    simp only [Q, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (σ last)]
    · simp only [if_true, zsmul_eq_mul]
      ring
    · intro i _ hi
      simp [hi.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hL, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod_w : ∏ j : Fin d, (matOfCol hd A w).charmatrix (σ j) j =
      (C0 (σ last) last - Polynomial.C (w (σ last))) *
        ∏ j ∈ Finset.univ.erase last, C0 (σ j) j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last), hcm_last]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact hcm_ne (σ j) j (Finset.ne_of_mem_erase hj)
  have hprod_0 : ∏ j : Fin d, C0 (σ j) j =
      C0 (σ last) last * ∏ j ∈ Finset.univ.erase last, C0 (σ j) j :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)).symm
  rw [hprod_w, hprod_0]
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

private lemma card_fiber_eq_of_nonempty [Fintype F] {E P : Type*} [AddCommGroup E] [Module F E]
    [Fintype E] [DecidableEq E] [AddCommGroup P] [Module F P] [DecidableEq P]
    (L : E →ₗ[F] P) {y₁ y₂ : P}
    (h1 : ∃ w, L w = y₁) (h2 : ∃ w, L w = y₂) :
    (Finset.univ.filter fun w : E => L w = y₁).card =
      (Finset.univ.filter fun w : E => L w = y₂).card := by
  rcases h1 with ⟨w₁, hw₁⟩
  rcases h2 with ⟨w₂, hw₂⟩
  apply Finset.card_bij (fun w _ => w + (w₂ - w₁))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [map_add, map_sub, hw, hw₁, hw₂, add_sub_cancel]
  · intro a _ b _ hab
    exact add_right_cancel hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨w - (w₂ - w₁), ?_, sub_add_cancel w (w₂ - w₁)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, map_sub, hw, hw₁, hw₂]
    abel

private lemma exists_dual_vector_of_nilpotent {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) F) (hMd : M ^ d = 0) :
    ∃ v : Fin d → F, v ⟨d - 1, by omega⟩ = 1 ∧
      ∀ k : ℕ, 1 ≤ k → ((M ^ k).mulVec v) ⟨d - 1, by omega⟩ = 0 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let Φ : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun v j => ((M ^ (j : ℕ)).mulVec v) last
      map_add' := fun u v => by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext j; simp [Matrix.mulVec_smul] }
  let e0 : Fin d → F := Pi.single ⟨0, by omega⟩ 1
  have he0_mem : e0 ∈ LinearMap.range Φ := by
    by_contra hnot
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    let pK : (Fin d → F) →ₗ[F] K := projOfIsCompl K (LinearMap.range Φ) hK.symm
    have hpe0 : pK e0 ≠ 0 := by
      intro h0
      apply hnot
      have hker : LinearMap.ker pK = LinearMap.range Φ :=
        ker_projOfIsCompl K (LinearMap.range Φ) hK.symm
      rw [← hker, LinearMap.mem_ker]
      exact h0
    let bK : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
    obtain ⟨idx, hidx⟩ : ∃ idx, bK.repr (pK e0) idx ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hpe0
      apply bK.repr.injective
      ext idx
      simp [hall idx]
    let ℓ : (Fin d → F) →ₗ[F] F :=
      ((bK.repr (pK e0) idx)⁻¹ • (bK.coord idx).comp pK)
    have hℓ_e0 : ℓ e0 = 1 := by
      simp [ℓ, Module.Basis.coord_apply, inv_mul_cancel₀ hidx]
    have hℓ_range : ∀ v : Fin d → F, ℓ (Φ v) = 0 := by
      intro v
      have hp0 : pK (Φ v) = 0 := by
        have hker : LinearMap.ker pK = LinearMap.range Φ :=
          ker_projOfIsCompl K (LinearMap.range Φ) hK.symm
        rw [← LinearMap.mem_ker, hker]
        exact ⟨v, rfl⟩
      simp [ℓ, hp0]
    let c : Fin d → F := fun j => ℓ (Pi.single j 1)
    have hc0 : c ⟨0, by omega⟩ = 1 := hℓ_e0
    have hℓ_eq : ∀ y : Fin d → F, ℓ y = ∑ j : Fin d, c j * y j := by
      intro y
      have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : F) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    let N : Matrix (Fin d) (Fin d) F :=
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, c j • M ^ (j : ℕ)
    let S : Matrix (Fin d) (Fin d) F := 1 + N
    have hS_eq : S = ∑ j : Fin d, c j • M ^ (j : ℕ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
      simp [S, N, hc0]
    have hS_row : ∀ v : Fin d → F, (S.mulVec v) last = 0 := by
      intro v
      have h1 := hℓ_range v
      rw [hℓ_eq (Φ v)] at h1
      rw [hS_eq]
      have hmul : (∑ j : Fin d, c j • M ^ (j : ℕ)).mulVec v =
          ∑ j : Fin d, c j • (M ^ (j : ℕ)).mulVec v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hmul, Finset.sum_apply]
      simpa [Φ, smul_eq_mul] using h1
    have hN_factor : ∃ P : Matrix (Fin d) (Fin d) F, N = M * P ∧ M * P = P * M := by
      let P : Matrix (Fin d) (Fin d) F :=
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, c j • M ^ ((j : ℕ) - 1)
      refine ⟨P, ?_, ?_⟩
      · simp only [N, P, Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj0 : (j : ℕ) ≠ 0 := by
          intro h0
          apply Finset.ne_of_mem_erase hj
          exact Fin.ext h0
        rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      · simp only [P, Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
    rcases hN_factor with ⟨P, hNP, hMP⟩
    have hNd : N ^ d = 0 := by
      have hpow : ∀ k, (M * P) ^ k = M ^ k * P ^ k :=
        fun k => Commute.mul_pow (a := M) (b := P) hMP k
      rw [hNP, hpow d, hMd, Matrix.zero_mul]
    let Tinv : Matrix (Fin d) (Fin d) F := ∑ m ∈ Finset.range d, (-N) ^ (d - 1 - m)
    have hST : S * Tinv = 1 := by
      have h1 : (1 - (-N)) * Tinv = 1 - (-N) ^ d := by
        simpa [Tinv] using (Commute.one_left (-N)).mul_geom_sum₂ d
      have hneg : (-N) ^ d = 0 := by
        rw [neg_pow, hNd, mul_zero]
      have h1' : S * Tinv = 1 - (-N) ^ d := by
        simpa [S, sub_neg_eq_add] using h1
      rw [h1', hneg, sub_zero]
    have hcontra := hS_row (Tinv.mulVec (Pi.single last 1))
    rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec, Pi.single_eq_same] at hcontra
    exact one_ne_zero hcontra
  rcases he0_mem with ⟨v, hv⟩
  refine ⟨v, ?_, ?_⟩
  · have h0 := congrFun hv ⟨0, by omega⟩
    simpa [Φ, e0] using h0
  · intro k hk
    by_cases hkd : k < d
    · have hk' := congrFun hv ⟨k, hkd⟩
      have hne : (⟨k, hkd⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
        intro heq
        have : k = 0 := congrArg Fin.val heq
        omega
      simpa [Φ, e0, Pi.single_eq_of_ne hne] using hk'
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkd)
      rw [pow_add, hMd, Matrix.zero_mul, Matrix.zero_mulVec]
      rfl

private lemma finrank_ker_sub_le_one {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) F)
    (hnofix : ∀ h' : Fin d → F, h' ⟨d - 1, by omega⟩ = 0 →
      (matOfCol hd A 0).mulVec h' = h' → h' = 0) (w : Fin d → F) :
    Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) ≤ 1 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let H' : Submodule F (Fin d → F) :=
    LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin d => F) last)
  have hdisj : LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin) ⊓ H' = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hy1, hy2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy1
    have hylast : y last = 0 := by simpa [H'] using hy2
    have hsame : (matOfCol hd A w).mulVec y = (matOfCol hd A 0).mulVec y := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = last
      · subst hj; simp [hylast]
      · simp [matOfCol, last, hj]
    exact hnofix y hylast (hsame.symm.trans hy1.symm)
  have hfrH' : Module.finrank F H' = d - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := F) (φ := fun _ : Fin d => F) last)
    have hsurj : LinearMap.range (LinearMap.proj (R := F) (φ := fun _ : Fin d => F) last) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      exact ⟨fun j => if j = last then c else 0, by simp [LinearMap.proj]⟩
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank F H' = d at hrk
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) H'
  rw [hdisj, finrank_bot, add_zero, hfrH'] at hsum
  have hle := Submodule.finrank_le
    (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin) ⊔ H')
  rw [Module.finrank_fin_fun] at hle
  omega

private lemma nonempty_typeA_iff_typeB {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) F) (_hAlast : ∀ i, A i ⟨d - 1, by omega⟩ = 0)
    (hnofix : ∀ h' : Fin d → F, h' ⟨d - 1, by omega⟩ = 0 →
      (matOfCol hd A 0).mulVec h' = h' → h' = 0) :
    (∃ w : Fin d → F, (matOfCol hd A w) ^ d = 0) ↔
    (∃ w : Fin d → F, (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
      Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1) := by
  let last : Fin d := ⟨d - 1, by omega⟩
  have hcol_diff : ∀ (w₁ w₂ y : Fin d → F),
      (matOfCol hd A w₂).mulVec y = (matOfCol hd A w₁).mulVec y + y last • (w₂ - w₁) := by
    intro w₁ w₂ y
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    rw [← Finset.add_sum_erase Finset.univ (fun j => matOfCol hd A w₁ i j * y j) (Finset.mem_univ last)]
    have hrest : ∑ j ∈ Finset.univ.erase last, matOfCol hd A w₂ i j * y j =
        ∑ j ∈ Finset.univ.erase last, matOfCol hd A w₁ i j * y j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [matOfCol, last, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [matOfCol, last, ite_true]
    ring
  constructor
  · rintro ⟨w₁, hw₁⟩
    set M₁ := matOfCol hd A w₁
    obtain ⟨v, hv_last, hv_orth⟩ := exists_dual_vector_of_nilpotent hd M₁ hw₁
    set w₂ := w₁ + v
    set M₂ := matOfCol hd A w₂
    have hM₂_step : ∀ y : Fin d → F, M₂.mulVec y = M₁.mulVec y + y last • v := by
      intro y
      have := hcol_diff w₁ w₂ y
      simpa [M₁, M₂, w₂] using this
    set z : Fin d → F := ∑ k ∈ Finset.range d, (M₁ ^ k).mulVec v
    have hz_last : z last = 1 := by
      simp only [z, Finset.sum_apply]
      rw [Finset.sum_eq_single 0]
      · simpa using hv_last
      · intro k _ hk0
        exact hv_orth k (Nat.pos_of_ne_zero hk0)
      · intro h0
        exact (h0 (Finset.mem_range.mpr (by omega))).elim
    have hz_fix : M₂.mulVec z = z := by
      rw [hM₂_step z, hz_last, one_smul]
      have hM₁z : M₁.mulVec z = ∑ k ∈ Finset.range d, (M₁ ^ (k + 1)).mulVec v := by
        simp only [z, Matrix.mulVec_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hM₁z]
      have hsum_shift : (∑ k ∈ Finset.range d, (M₁ ^ (k + 1)).mulVec v) + v =
          ∑ k ∈ Finset.range (d + 1), (M₁ ^ k).mulVec v := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
      rw [hsum_shift, Finset.sum_range_succ, hw₁, Matrix.zero_mulVec, add_zero]
    have hM₂_pow : ∀ m : ℕ, 1 ≤ m → ∀ y : Fin d → F,
        (M₂ ^ m).mulVec y = (M₁ ^ m).mulVec y +
          ∑ j ∈ Finset.range m, (((M₁ ^ j).mulVec y) last) •
            (∑ i ∈ Finset.range (m - j), (M₁ ^ i).mulVec v) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          intro y
          simp [hM₂_step]
        | succ m' =>
          intro y
          have hm' : 1 ≤ m' + 1 := Nat.succ_pos m'
          have hprev := ih hm' y
          rw [pow_succ', ← Matrix.mulVec_mulVec, hM₂_step, hprev]
          have hM₁_apply : M₁.mulVec ((M₁ ^ (m' + 1)).mulVec y +
              ∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) •
                ∑ i ∈ Finset.range (m' + 1 - j), (M₁ ^ i).mulVec v) =
              (M₁ ^ (m' + 2)).mulVec y +
                ∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) •
                  ∑ i ∈ Finset.range (m' + 1 - j), (M₁ ^ (i + 1)).mulVec v := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ', Matrix.mulVec_mulVec]
          have hlast_apply : ((M₁ ^ (m' + 1)).mulVec y +
              ∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) •
                ∑ i ∈ Finset.range (m' + 1 - j), (M₁ ^ i).mulVec v) last =
              ((M₁ ^ (m' + 1)).mulVec y) last +
                ∑ j ∈ Finset.range (m' + 1), ((M₁ ^ j).mulVec y) last := by
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            have hpos : 0 < m' + 1 - j := by
              have := Finset.mem_range.mp hj
              omega
            have hinner : (∑ i ∈ Finset.range (m' + 1 - j), ((M₁ ^ i).mulVec v) last) = 1 := by
              rw [Finset.sum_eq_single 0]
              · simpa using hv_last
              · intro i _ hi0
                exact hv_orth i (Nat.pos_of_ne_zero hi0)
              · intro h0
                exact (h0 (Finset.mem_range.mpr hpos)).elim
            rw [hinner, mul_one]
          rw [hM₁_apply, hlast_apply, add_smul, Finset.sum_smul]
          rw [Finset.sum_range_succ (n := m' + 1)]
          have hsub0 : m' + 2 - (m' + 1) = 1 := by omega
          rw [hsub0, Finset.sum_range_one, pow_zero, Matrix.one_mulVec]
          have hcombine : (∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) •
                ∑ i ∈ Finset.range (m' + 1 - j), (M₁ ^ (i + 1)).mulVec v) +
              ∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) • v =
              ∑ j ∈ Finset.range (m' + 1), (((M₁ ^ j).mulVec y) last) •
                ∑ i ∈ Finset.range (m' + 2 - j), (M₁ ^ i).mulVec v := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            have hjlt := Finset.mem_range.mp hj
            have hsub : m' + 2 - j = (m' + 1 - j) + 1 := by omega
            rw [← smul_add, hsub, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
          rw [← hcombine]
          abel
    have hM₂_2d : ∀ y : Fin d → F,
        (M₂ ^ (2 * d)).mulVec y = (∑ j ∈ Finset.range d, ((M₁ ^ j).mulVec y) last) • z := by
      intro y
      rw [hM₂_pow (2 * d) (by omega) y]
      have h1 : M₁ ^ (2 * d) = 0 := by
        have : 2 * d = d + d := by omega
        rw [this, pow_add, hw₁, Matrix.zero_mul]
      rw [h1, Matrix.zero_mulVec, zero_add]
      rw [Finset.sum_smul]
      have hsplit : ∑ j ∈ Finset.range (2 * d), (((M₁ ^ j).mulVec y) last) •
            (∑ i ∈ Finset.range (2 * d - j), (M₁ ^ i).mulVec v) =
          ∑ j ∈ Finset.range d, (((M₁ ^ j).mulVec y) last) • z := by
        rw [show 2 * d = d + d by omega, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range d, (((M₁ ^ (d + x)).mulVec y) last) •
            ∑ i ∈ Finset.range (d + d - (d + x)), (M₁ ^ i).mulVec v = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [pow_add, hw₁, Matrix.zero_mul, Matrix.zero_mulVec]
          simp
        rw [htail, add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        congr 1
        have hlen : d + d - j = d + (d - j) := by omega
        rw [hlen, Finset.sum_range_add]
        have htail2 : ∑ x ∈ Finset.range (d - j), (M₁ ^ (d + x)).mulVec v = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [pow_add, hw₁, Matrix.zero_mul, Matrix.zero_mulVec]
        rw [htail2, add_zero]
      exact hsplit
    have hstab2d : M₂.mulVecLin ^ (2 * d + 1) = M₂.mulVecLin ^ (2 * d) := by
      apply LinearMap.ext
      intro y
      have hpow1 : (M₂.mulVecLin ^ (2 * d + 1)) y = M₂.mulVec ((M₂ ^ (2 * d)).mulVec y) := by
        rw [pow_succ', Module.End.mul_apply, mulVecLin_pow]
        rfl
      have hpow0 : (M₂.mulVecLin ^ (2 * d)) y = (M₂ ^ (2 * d)).mulVec y := by
        rw [mulVecLin_pow]
        rfl
      rw [hpow1, hpow0, hM₂_2d y, Matrix.mulVec_smul, hz_fix]
    have hstabd : M₂.mulVecLin ^ (d + 1) = M₂.mulVecLin ^ d := by
      have := (stabilize_iff_finrank M₂.mulVecLin (m := 2 * d) (by simp; omega)).mp hstab2d
      simpa using this
    have hker_le : Module.finrank F (LinearMap.ker (LinearMap.id - M₂.mulVecLin)) ≤ 1 :=
      finrank_ker_sub_le_one hd A hnofix w₂
    have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker (LinearMap.id - M₂.mulVecLin)) := by
      have hzmem : z ∈ LinearMap.ker (LinearMap.id - M₂.mulVecLin) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        exact hz_fix.symm
      have hzne : (⟨z, hzmem⟩ : LinearMap.ker (LinearMap.id - M₂.mulVecLin)) ≠ 0 := by
        intro h0
        have := congrFun (congrArg Subtype.val h0) last
        simp [hz_last] at this
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, hzmem⟩, hzne⟩
    exact ⟨w₂, hstabd, le_antisymm hker_le hker_pos⟩
  · rintro ⟨w₂, hstab, hker1⟩
    set M₂ := matOfCol hd A w₂
    have hpos : 0 < Module.finrank F (LinearMap.ker (LinearMap.id - M₂.mulVecLin)) := by omega
    obtain ⟨⟨z₀, hz₀mem⟩, hz₀ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hz₀_fix : M₂.mulVec z₀ = z₀ := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hz₀mem
      exact hz₀mem.symm
    have hz₀_last : z₀ last ≠ 0 := by
      intro h0
      have hM0 : (matOfCol hd A 0).mulVec z₀ = z₀ := by
        have := hcol_diff 0 w₂ z₀
        rw [h0, zero_smul, add_zero] at this
        exact this.symm.trans hz₀_fix
      have hz0 := hnofix z₀ h0 hM0
      exact hz₀ne (Subtype.ext hz0)
    set z : Fin d → F := (z₀ last)⁻¹ • z₀
    have hz_last : z last = 1 := by
      simp [z, inv_mul_cancel₀ hz₀_last]
    have hz_fix : M₂.mulVec z = z := by
      simp [z, Matrix.mulVec_smul, hz₀_fix]
    set w₁ := w₂ - z
    set M₁ := matOfCol hd A w₁
    have hM₁_step : ∀ y : Fin d → F, M₁.mulVec y = M₂.mulVec y - y last • z := by
      intro y
      have := hcol_diff w₂ w₁ y
      have hsub : w₁ - w₂ = -z := by simp [w₁]
      rw [hsub, smul_neg, ← sub_eq_add_neg] at this
      exact this
    have hM₁z : M₁.mulVec z = 0 := by
      rw [hM₁_step z, hz_fix, hz_last, one_smul, sub_self]
    have hmod_z : ∀ k : ℕ, ∀ y : Fin d → F,
        ∃ c : F, (M₁ ^ k).mulVec y = (M₂ ^ k).mulVec y + c • z := by
      intro k
      induction k with
      | zero => intro y; exact ⟨0, by simp⟩
      | succ k ih =>
        intro y
        rcases ih y with ⟨c, hc⟩
        rw [pow_succ', ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_add, Matrix.mulVec_smul, hM₁z,
          smul_zero, add_zero, hM₁_step, Matrix.mulVec_mulVec, ← pow_succ']
        exact ⟨-(((M₂ ^ k).mulVec y) last), by rw [neg_smul, sub_eq_add_neg]⟩
    have hM₁_pow : M₁.mulVecLin ^ (d + 1) = 0 := by
      apply LinearMap.ext
      intro y
      have hy_K0 : y - (M₂.mulVecLin ^ d) y ∈ LinearMap.ker (M₂.mulVecLin ^ d) :=
        sub_pow_mem_ker_pow M₂.mulVecLin hstab y
      have hy_K1 : (M₂.mulVecLin ^ d) y ∈ LinearMap.ker (LinearMap.id - M₂.mulVecLin) :=
        apply_pow_mem_ker_sub M₂.mulVecLin hstab y
      have hspan_z : ∃ a : F, (M₂.mulVecLin ^ d) y = a • z := by
        have hlin : LinearIndependent F (fun _ : Unit => (⟨z, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            exact hz_fix.symm⟩ : LinearMap.ker (LinearMap.id - M₂.mulVecLin))) := by
          apply linearIndependent_unit
          intro h0
          have := congrFun (congrArg Subtype.val h0) last
          simp [hz_last] at this
        have hcard : Fintype.card Unit = Module.finrank F (LinearMap.ker (LinearMap.id - M₂.mulVecLin)) := by
          simp [hker1]
        let bz := basisOfLinearIndependentOfCardEqFinrank hlin hcard
        have hrepr := bz.sum_repr ⟨(M₂.mulVecLin ^ d) y, hy_K1⟩
        refine ⟨bz.repr ⟨(M₂.mulVecLin ^ d) y, hy_K1⟩ (), ?_⟩
        have h1 := congrArg Subtype.val hrepr
        simpa [bz] using h1.symm
      rcases hspan_z with ⟨a, ha⟩
      have hpart1 : (M₁ ^ (d + 1)).mulVec ((M₂.mulVecLin ^ d) y) = 0 := by
        rw [ha, Matrix.mulVec_smul, pow_succ, ← Matrix.mulVec_mulVec, hM₁z, Matrix.mulVec_zero, smul_zero]
      have hpart0 : (M₁ ^ (d + 1)).mulVec (y - (M₂.mulVecLin ^ d) y) = 0 := by
        rcases hmod_z d (y - (M₂.mulVecLin ^ d) y) with ⟨c, hc⟩
        have hM₂0 : (M₂ ^ d).mulVec (y - (M₂.mulVecLin ^ d) y) = 0 := by
          change (M₂ ^ d).mulVecLin (y - (M₂.mulVecLin ^ d) y) = 0
          rw [← mulVecLin_pow]
          exact hy_K0
        rw [pow_succ', ← Matrix.mulVec_mulVec, hc, hM₂0, zero_add, Matrix.mulVec_smul, hM₁z, smul_zero]
      have hy_split : y = (M₂.mulVecLin ^ d) y + (y - (M₂.mulVecLin ^ d) y) :=
        (add_sub_cancel _ _).symm
      change (M₁.mulVecLin ^ (d + 1)) y = 0
      rw [mulVecLin_pow]
      change (M₁ ^ (d + 1)).mulVec y = 0
      conv_lhs => rw [hy_split]
      rw [Matrix.mulVec_add, hpart1, hpart0, add_zero]
    have hM₁_d : M₁.mulVecLin ^ d = 0 := by
      have := nilpotent_pow_finrank M₁.mulVecLin hM₁_pow
      simpa using this
    refine ⟨w₁, ?_⟩
    ext i j
    have h1 := congrFun (LinearMap.congr_fun hM₁_d (Pi.single j 1)) i
    rw [mulVecLin_pow] at h1
    simpa [Matrix.mulVec_single] using h1

private lemma card_typeA_eq_card_typeB [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) F) (hAlast : ∀ i, A i ⟨d - 1, by omega⟩ = 0)
    (hnofix : ∀ h' : Fin d → F, h' ⟨d - 1, by omega⟩ = 0 →
      (matOfCol hd A 0).mulVec h' = h' → h' = 0) :
    (Finset.univ.filter fun w : Fin d → F => (matOfCol hd A w) ^ d = 0).card =
      (Finset.univ.filter fun w : Fin d → F =>
        (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
        Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1).card := by
  classical
  obtain ⟨L, hL⟩ := charpoly_matOfCol_linear hd A hAlast
  let P0 := (matOfCol hd A 0).charpoly
  have hcharA : ∀ w : Fin d → F,
      (matOfCol hd A w) ^ d = 0 ↔ L w = P0 - Polynomial.X ^ d := by
    intro w
    constructor
    · intro h0
      have hc := charpoly_of_nilpotent d (matOfCol hd A w) h0
      have hw := hL w
      rw [hc] at hw
      exact eq_sub_of_add_eq (eq_add_of_sub_eq' hw.symm).symm
    · intro hLw
      have hc : (matOfCol hd A w).charpoly = Polynomial.X ^ d := by
        rw [hL w, hLw, sub_sub_cancel]
      have hch := Matrix.aeval_self_charpoly (matOfCol hd A w)
      rw [hc, map_pow, Polynomial.aeval_X] at hch
      exact hch
  have hcharB : ∀ w : Fin d → F,
      ((matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
        Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1) ↔
      L w = P0 - Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
    intro w
    constructor
    · rintro ⟨hstab, hker1⟩
      have hc := charpoly_of_typeB hd (matOfCol hd A w) hstab hker1
      have hw := hL w
      rw [hc] at hw
      exact eq_sub_of_add_eq (eq_add_of_sub_eq' hw.symm).symm
    · intro hLw
      have hc : (matOfCol hd A w).charpoly = Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
        rw [hL w, hLw, sub_sub_cancel]
      have hch := Matrix.aeval_self_charpoly (matOfCol hd A w)
      rw [hc, map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one] at hch
      have hMstab : (matOfCol hd A w) ^ d = (matOfCol hd A w) ^ (d - 1) := by
        have h1 : (matOfCol hd A w) ^ (d - 1) * (matOfCol hd A w) - (matOfCol hd A w) ^ (d - 1) = 0 := by
          simpa [mul_sub, mul_one] using hch
        have h2 := sub_eq_zero.mp h1
        rwa [← pow_succ, Nat.sub_add_cancel hd] at h2
      have hstab : (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d := by
        rw [mulVecLin_pow, mulVecLin_pow]
        congr 1
        conv_lhs => rw [pow_succ, hMstab, ← pow_succ, Nat.sub_add_cancel hd]
      have hnotnil : (matOfCol hd A w) ^ d ≠ 0 := by
        intro h0
        have hc0 := charpoly_of_nilpotent d (matOfCol hd A w) h0
        rw [hc] at hc0
        have heval := congrArg (Polynomial.eval (1 : F)) hc0
        simp at heval
      have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) := by
        by_contra h0
        have hfr0 : Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 0 := by omega
        have hbot : LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin) = ⊥ :=
          Submodule.finrank_eq_zero.mp hfr0
        apply hnotnil
        ext i j
        have hmem := apply_pow_mem_ker_sub (matOfCol hd A w).mulVecLin hstab (Pi.single j 1)
        rw [hbot, Submodule.mem_bot, mulVecLin_pow] at hmem
        have h2 := congrFun hmem i
        simpa [Matrix.mulVec_single] using h2
      have hker_le : Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) ≤ 1 :=
        finrank_ker_sub_le_one hd A hnofix w
      exact ⟨hstab, le_antisymm hker_le hker_pos⟩
  have hiff := nonempty_typeA_iff_typeB hd A hAlast hnofix
  by_cases hne : ∃ w : Fin d → F, (matOfCol hd A w) ^ d = 0
  · have hneB := hiff.mp hne
    have h1 : ∃ w, L w = P0 - Polynomial.X ^ d := by
      rcases hne with ⟨w, hw⟩; exact ⟨w, (hcharA w).mp hw⟩
    have h2 : ∃ w, L w = P0 - Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
      rcases hneB with ⟨w, hw⟩; exact ⟨w, (hcharB w).mp hw⟩
    have hfiltA : (Finset.univ.filter fun w : Fin d → F => (matOfCol hd A w) ^ d = 0) =
        (Finset.univ.filter fun w : Fin d → F => L w = P0 - Polynomial.X ^ d) := by
      ext w; simp [hcharA w]
    have hfiltB : (Finset.univ.filter fun w : Fin d → F =>
        (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
        Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1) =
        (Finset.univ.filter fun w : Fin d → F =>
          L w = P0 - Polynomial.X ^ (d - 1) * (Polynomial.X - 1)) := by
      ext w; simp [hcharB w]
    rw [hfiltA, hfiltB]
    exact card_fiber_eq_of_nonempty L h1 h2
  · have hneB : ¬ ∃ w : Fin d → F,
        (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
        Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1 :=
      mt hiff.mpr hne
    have hA0 : (Finset.univ.filter fun w : Fin d → F => (matOfCol hd A w) ^ d = 0) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw
      exact hne ⟨w, hw⟩
    have hB0 : (Finset.univ.filter fun w : Fin d → F =>
        (matOfCol hd A w).mulVecLin ^ (d + 1) = (matOfCol hd A w).mulVecLin ^ d ∧
        Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw
      exact hneB ⟨w, hw⟩
    rw [hA0, hB0]

end CharpolyAndFibers

section HyperplaneSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def blockEnd {k₀ d₀ : ℕ} (hd : 1 ≤ d₀)
    (B₀ : (Fin d₀ → F) →ₗ[F] (Fin k₀ → F))
    (A : Matrix (Fin d₀) (Fin d₀) F)
    (b : Fin k₀ → F) (w : Fin d₀ → F) :
    Module.End F ((Fin k₀ → F) × (Fin d₀ → F)) :=
  { toFun := fun p => (p.1 + B₀ p.2 + p.2 ⟨d₀ - 1, by omega⟩ • b, (matOfCol hd A w).mulVec p.2)
    map_add' := fun p q => by
      apply Prod.ext
      · ext i; simp [map_add, add_smul]; ring
      · exact Matrix.mulVec_add (matOfCol hd A w) p.2 q.2
    map_smul' := fun c p => by
      apply Prod.ext
      · ext i; simp [map_smul, mul_smul]
      · exact Matrix.mulVec_smul (matOfCol hd A w) c p.2 }

omit [Fintype F] [DecidableEq F] in
private lemma blockEnd_pow {k₀ d₀ : ℕ} (hd : 1 ≤ d₀)
    (B₀ : (Fin d₀ → F) →ₗ[F] (Fin k₀ → F))
    (A : Matrix (Fin d₀) (Fin d₀) F)
    (b : Fin k₀ → F) (w : Fin d₀ → F) :
    ∀ m : ℕ, ∀ p : (Fin k₀ → F) × (Fin d₀ → F),
      ((blockEnd hd B₀ A b w) ^ m) p =
        (p.1 + ∑ j ∈ Finset.range m,
            (B₀ (((matOfCol hd A w).mulVecLin ^ j) p.2) +
              (((matOfCol hd A w).mulVecLin ^ j) p.2) ⟨d₀ - 1, by omega⟩ • b),
         ((matOfCol hd A w).mulVecLin ^ m) p.2) := by
  intro m
  induction m with
  | zero => intro p; simp
  | succ m ih =>
    intro p
    rw [pow_succ', Module.End.mul_apply, ih p]
    simp only [blockEnd, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ,
      pow_succ', Module.End.mul_apply]
    apply Prod.ext
    · abel
    · rfl

omit [Fintype F] [DecidableEq F] in
private lemma blockEnd_stabilize_iff {k₀ d₀ : ℕ} (hd : 1 ≤ d₀)
    (B₀ : (Fin d₀ → F) →ₗ[F] (Fin k₀ → F))
    (A : Matrix (Fin d₀) (Fin d₀) F)
    (b : Fin k₀ → F) (w : Fin d₀ → F) (m : ℕ) :
    (blockEnd hd B₀ A b w) ^ (m + 1) = (blockEnd hd B₀ A b w) ^ m ↔
      (matOfCol hd A w).mulVecLin ^ (m + 1) = (matOfCol hd A w).mulVecLin ^ m ∧
      ∀ y : Fin d₀ → F,
        B₀ (((matOfCol hd A w).mulVecLin ^ m) y) +
          (((matOfCol hd A w).mulVecLin ^ m) y) ⟨d₀ - 1, by omega⟩ • b = 0 := by
  constructor
  · intro h
    constructor
    · apply LinearMap.ext
      intro y
      have := congrArg Prod.snd (LinearMap.congr_fun h (0, y))
      simpa [blockEnd_pow] using this
    · intro y
      have := congrArg Prod.fst (LinearMap.congr_fun h (0, y))
      simp only [blockEnd_pow, Finset.sum_range_succ, zero_add] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
  · rintro ⟨h1, h2⟩
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · simp only [blockEnd_pow, Finset.sum_range_succ, h2 p.2, add_zero]
    · simp only [blockEnd_pow, LinearMap.congr_fun h1 p.2]

private lemma sum_psiEnd_block_eq_zero {k₀ d₀ : ℕ} (hd : 1 ≤ d₀)
    (B₀ : (Fin d₀ → F) →ₗ[F] (Fin k₀ → F))
    (_hB₀last : B₀ (Pi.single ⟨d₀ - 1, by omega⟩ 1) = 0)
    (A : Matrix (Fin d₀) (Fin d₀) F)
    (hAlast : ∀ i, A i ⟨d₀ - 1, by omega⟩ = 0)
    (hK0 : ∀ h' : Fin d₀ → F, h' ⟨d₀ - 1, by omega⟩ = 0 →
      (matOfCol hd A 0).mulVec h' = h' → B₀ h' = 0 → h' = 0) :
    ∑ p : (Fin k₀ → F) × (Fin d₀ → F), psiEnd (F := F) (blockEnd hd B₀ A p.1 p.2) = 0 := by
  classical
  let last : Fin d₀ := ⟨d₀ - 1, by omega⟩
  have hfr : Module.finrank F ((Fin k₀ → F) × (Fin d₀ → F)) = k₀ + d₀ := by
    simp [Module.finrank_prod]
  have hcol_same : ∀ (w y : Fin d₀ → F), y last = 0 →
      (matOfCol hd A w).mulVec y = (matOfCol hd A 0).mulVec y := by
    intro w y hy
    ext i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = last
    · subst hj; simp [hy]
    · simp [matOfCol, last, hj]
  by_cases hbad : ∃ h' : Fin d₀ → F, h' last = 0 ∧ (matOfCol hd A 0).mulVec h' = h' ∧ B₀ h' ≠ 0
  · rcases hbad with ⟨h', hh'last, hh'fix, hB0ne⟩
    apply Finset.sum_eq_zero
    intro ⟨b, w⟩ _
    unfold psiEnd
    rw [if_neg]
    intro hstab
    rw [hfr, blockEnd_stabilize_iff] at hstab
    have hfix_w : (matOfCol hd A w).mulVecLin h' = h' := by
      change (matOfCol hd A w).mulVec h' = h'
      rw [hcol_same w h' hh'last, hh'fix]
    have hpow_h' : ∀ m : ℕ, ((matOfCol hd A w).mulVecLin ^ m) h' = h' := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hfix_w]
    have h0 := hstab.2 h'
    rw [hpow_h', hh'last, zero_smul, add_zero] at h0
    exact hB0ne h0
  · push Not at hbad
    have hnofix : ∀ h' : Fin d₀ → F, h' last = 0 →
        (matOfCol hd A 0).mulVec h' = h' → h' = 0 :=
      fun h' h1 h2 => hK0 h' h1 h2 (hbad h' h1 h2)
    rw [Fintype.sum_prod_type_right]
    set q : ℤ := (Fintype.card F : ℤ)
    set Wval : ℤ := (-1 : ℤ) ^ d₀ * q ^ Nat.choose (k₀ + 1) 2
    have hchoose : Nat.choose (k₀ + 1) 2 = Nat.choose k₀ 2 + k₀ := by
      have := Nat.choose_succ_succ k₀ 1
      simpa [Nat.choose_one_right, add_comm] using this
    have hinner : ∀ w : Fin d₀ → F,
        (∑ b : Fin k₀ → F, psiEnd (F := F) (blockEnd hd B₀ A b w)) =
          (if (matOfCol hd A w) ^ d₀ = 0 then Wval else 0) +
          (if (matOfCol hd A w).mulVecLin ^ (d₀ + 1) = (matOfCol hd A w).mulVecLin ^ d₀ ∧
              Module.finrank F (LinearMap.ker (LinearMap.id - (matOfCol hd A w).mulVecLin)) = 1
            then -Wval else 0) := by
      intro w
      set Mbar := matOfCol hd A w
      have hker_le : Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) ≤ 1 :=
        finrank_ker_sub_le_one hd A hnofix w
      by_cases hstab_bar : Mbar.mulVecLin ^ (d₀ + 1) = Mbar.mulVecLin ^ d₀
      · have hstab_r : Mbar.mulVecLin ^ (k₀ + d₀ + 1) = Mbar.mulVecLin ^ (k₀ + d₀) :=
          (stabilize_iff_finrank Mbar.mulVecLin (m := k₀ + d₀) (by simp)).mpr (by simpa using hstab_bar)
        have hpow_eq : Mbar.mulVecLin ^ (k₀ + d₀) = Mbar.mulVecLin ^ d₀ := by
          have := stabilize_pow_eq_finrank Mbar.mulVecLin hstab_r
          simpa using this.symm
        by_cases hnil : Mbar ^ d₀ = 0
        · have hker0 : LinearMap.ker (LinearMap.id - Mbar.mulVecLin) = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hy
            have hfix : ∀ m, (Mbar.mulVecLin ^ m) y = y := by
              intro m
              induction m with
              | zero => simp
              | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hy.symm]
            have h0 : (Mbar.mulVecLin ^ d₀) y = 0 := by
              rw [mulVecLin_pow, hnil]
              simp
            rw [hfix d₀] at h0
            exact h0
          have hker_ne1 : Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) ≠ 1 := by
            rw [hker0, finrank_bot]; omega
          rw [if_pos hnil, if_neg (fun h => hker_ne1 h.2), add_zero]
          have hterm : ∀ b : Fin k₀ → F,
              psiEnd (F := F) (blockEnd hd B₀ A b w) = (-1 : ℤ) ^ d₀ * q ^ Nat.choose k₀ 2 := by
            intro b
            have hMstab : (blockEnd hd B₀ A b w) ^ (k₀ + d₀ + 1) = (blockEnd hd B₀ A b w) ^ (k₀ + d₀) := by
              rw [blockEnd_stabilize_iff]
              refine ⟨hstab_r, fun y => ?_⟩
              have h0 : (Mbar.mulVecLin ^ (k₀ + d₀)) y = 0 := by
                rw [hpow_eq, mulVecLin_pow, hnil]; simp
              rw [h0, map_zero]
              simp
            have hMker : Module.finrank F (LinearMap.ker (LinearMap.id - blockEnd hd B₀ A b w)) = k₀ := by
              have hkeq : LinearMap.ker (LinearMap.id - blockEnd hd B₀ A b w) =
                  LinearMap.ker (LinearMap.snd F (Fin k₀ → F) (Fin d₀ → F)) := by
                ext ⟨x, y⟩
                simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
                  LinearMap.snd_apply, blockEnd, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
                constructor
                · intro hxy
                  have hy : y = Mbar.mulVec y := congrArg Prod.snd hxy
                  have hymem : y ∈ LinearMap.ker (LinearMap.id - Mbar.mulVecLin) := by
                    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
                    exact hy
                  rw [hker0, Submodule.mem_bot] at hymem
                  exact hymem
                · intro hy
                  subst hy
                  apply Prod.ext
                  · simp
                  · simp
              rw [hkeq]
              have hfr_snd := LinearMap.finrank_range_add_finrank_ker
                (LinearMap.snd F (Fin k₀ → F) (Fin d₀ → F))
              have hsurj : LinearMap.range (LinearMap.snd F (Fin k₀ → F) (Fin d₀ → F)) = ⊤ := by
                rw [LinearMap.range_eq_top]
                intro y
                exact ⟨(0, y), rfl⟩
              rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_fin_fun,
                Module.finrank_fin_fun] at hfr_snd
              omega
            unfold psiEnd
            rw [hfr, if_pos hMstab, hMker]
            dsimp only
            rw [Nat.add_sub_cancel_left]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin]
          change ((Fintype.card F) ^ k₀ : ℕ) • ((-1 : ℤ) ^ d₀ * q ^ Nat.choose k₀ 2) = Wval
          rw [nsmul_eq_mul, Nat.cast_pow]
          change q ^ k₀ * ((-1 : ℤ) ^ d₀ * q ^ Nat.choose k₀ 2) = Wval
          dsimp only [Wval]
          rw [hchoose, pow_add]
          ring
        · have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) := by
            by_contra h0
            have hfr0 : Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) = 0 := by omega
            have hbot : LinearMap.ker (LinearMap.id - Mbar.mulVecLin) = ⊥ :=
              Submodule.finrank_eq_zero.mp hfr0
            apply hnil
            ext i j
            have hmem := apply_pow_mem_ker_sub Mbar.mulVecLin hstab_bar (Pi.single j 1)
            rw [hbot, Submodule.mem_bot, mulVecLin_pow] at hmem
            have h2 := congrFun hmem i
            simpa [Matrix.mulVec_single] using h2
          have hker1 : Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) = 1 :=
            le_antisymm hker_le hker_pos
          rw [if_neg hnil, if_pos ⟨hstab_bar, hker1⟩, zero_add]
          have hker_gt0 : 0 < Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) := by omega
          obtain ⟨⟨z₀, hz₀mem⟩, hz₀ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_gt0
          have hz₀_fix : Mbar.mulVec z₀ = z₀ := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hz₀mem
            exact hz₀mem.symm
          have hz₀_last : z₀ last ≠ 0 := by
            intro h0
            exact hz₀ne (Subtype.ext (hnofix z₀ h0 ((hcol_same w z₀ h0).symm.trans hz₀_fix)))
          set z : Fin d₀ → F := (z₀ last)⁻¹ • z₀
          have hz_last : z last = 1 := by simp [z, inv_mul_cancel₀ hz₀_last]
          have hz_fix : Mbar.mulVec z = z := by simp [z, Matrix.mulVec_smul, hz₀_fix]
          have hz_mem : z ∈ LinearMap.ker (LinearMap.id - Mbar.mulVecLin) := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            exact hz_fix.symm
          have hz_span : ∀ y ∈ LinearMap.ker (LinearMap.id - Mbar.mulVecLin), ∃ a : F, y = a • z := by
            have hlin : LinearIndependent F (fun _ : Unit => (⟨z, hz_mem⟩ : LinearMap.ker (LinearMap.id - Mbar.mulVecLin))) := by
              apply linearIndependent_unit
              intro h0
              have := congrFun (congrArg Subtype.val h0) last
              simp [hz_last] at this
            have hcard : Fintype.card Unit = Module.finrank F (LinearMap.ker (LinearMap.id - Mbar.mulVecLin)) := by
              simp [hker1]
            let bz := basisOfLinearIndependentOfCardEqFinrank hlin hcard
            intro y hy
            refine ⟨bz.repr ⟨y, hy⟩ (), ?_⟩
            have h1 := congrArg Subtype.val (bz.sum_repr ⟨y, hy⟩)
            simpa [bz] using h1.symm
          set b_star : Fin k₀ → F := -B₀ z
          have hstab_b : ∀ b : Fin k₀ → F,
              ((blockEnd hd B₀ A b w) ^ (k₀ + d₀ + 1) = (blockEnd hd B₀ A b w) ^ (k₀ + d₀)) ↔
                b = b_star := by
            intro b
            rw [blockEnd_stabilize_iff]
            constructor
            · rintro ⟨_, h2⟩
              have hzpow : (Mbar.mulVecLin ^ (k₀ + d₀)) z = z := by
                have hfix : ∀ m, (Mbar.mulVecLin ^ m) z = z := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hz_fix
                exact hfix _
              have h0 := h2 z
              rw [hzpow, hz_last, one_smul] at h0
              exact eq_neg_of_add_eq_zero_right h0
            · rintro rfl
              refine ⟨hstab_r, fun y => ?_⟩
              rw [hpow_eq]
              have hymem := apply_pow_mem_ker_sub Mbar.mulVecLin hstab_bar y
              rcases hz_span _ hymem with ⟨a, ha⟩
              have hzl : z ⟨d₀ - 1, by omega⟩ = 1 := hz_last
              rw [ha, map_smul, Pi.smul_apply, smul_eq_mul, hzl, mul_one]
              dsimp only [b_star]
              rw [smul_neg, add_neg_cancel]
          rw [Finset.sum_eq_single b_star]
          · have hMstab : (blockEnd hd B₀ A b_star w) ^ (k₀ + d₀ + 1) =
                (blockEnd hd B₀ A b_star w) ^ (k₀ + d₀) := (hstab_b b_star).mpr rfl
            have hMker : Module.finrank F (LinearMap.ker (LinearMap.id - blockEnd hd B₀ A b_star w)) =
                k₀ + 1 := by
              let φ : (Fin k₀ → F) × F →ₗ[F] (Fin k₀ → F) × (Fin d₀ → F) :=
                { toFun := fun p => (p.1, p.2 • z)
                  map_add' := fun p q => by simp [add_smul]
                  map_smul' := fun c p => by simp [mul_smul] }
              have hφ_inj : Function.Injective φ := by
                intro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h
                have hx : x₁ = x₂ := congrArg Prod.fst h
                have ha : a₁ • z = a₂ • z := congrArg Prod.snd h
                have ha' := congrFun ha last
                simp [hz_last] at ha'
                exact Prod.ext hx ha'
              have hφ_range : LinearMap.range φ =
                  LinearMap.ker (LinearMap.id - blockEnd hd B₀ A b_star w) := by
                ext ⟨x, y⟩
                simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply,
                  LinearMap.id_apply, blockEnd, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
                constructor
                · rintro ⟨⟨x', a⟩, h⟩
                  have hx : x' = x := congrArg Prod.fst h
                  have hy : a • z = y := congrArg Prod.snd h
                  subst hx; subst hy
                  apply Prod.ext
                  · have hzl : z ⟨d₀ - 1, by omega⟩ = 1 := hz_last
                    simp [map_smul, b_star, hzl]
                  · rw [Matrix.mulVec_smul]
                    exact congrArg (a • ·) hz_fix.symm
                · intro hxy
                  have hy : y = Mbar.mulVec y := congrArg Prod.snd hxy
                  have hymem : y ∈ LinearMap.ker (LinearMap.id - Mbar.mulVecLin) := by
                    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
                    exact hy
                  rcases hz_span y hymem with ⟨a, rfl⟩
                  exact ⟨(x, a), rfl⟩
              rw [← hφ_range, LinearMap.finrank_range_of_inj hφ_inj,
                Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
            unfold psiEnd
            rw [hfr, if_pos hMstab, hMker]
            dsimp only
            have hsub : k₀ + d₀ - (k₀ + 1) = d₀ - 1 := by omega
            rw [hsub]
            have hsign : (-1 : ℤ) ^ (d₀ - 1) = -((-1 : ℤ) ^ d₀) := by
              have h1 : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel hd).symm
              conv_rhs => rw [h1, pow_succ]
              ring
            rw [hsign]
            change -((-1 : ℤ) ^ d₀) * q ^ Nat.choose (k₀ + 1) 2 = -Wval
            dsimp only [Wval]
            ring
          · intro b _ hb
            unfold psiEnd
            rw [hfr, if_neg (mt (hstab_b b).mp hb)]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hnotnil : Mbar ^ d₀ ≠ 0 := by
          intro h0
          apply hstab_bar
          rw [mulVecLin_pow, mulVecLin_pow, pow_succ, h0, Matrix.zero_mul]
        rw [if_neg hnotnil, if_neg (fun h => hstab_bar h.1), add_zero]
        apply Finset.sum_eq_zero
        intro b _
        unfold psiEnd
        rw [hfr, if_neg]
        intro hstab
        rw [blockEnd_stabilize_iff] at hstab
        have hbar := (stabilize_iff_finrank Mbar.mulVecLin (m := k₀ + d₀) (by simp)).mp hstab.1
        exact hstab_bar (by simpa using hbar)
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const]
    rw [card_typeA_eq_card_typeB hd A hAlast hnofix]
    simp only [nsmul_eq_mul]
    ring

omit [Fintype F] [DecidableEq F] in
private lemma toMatrix'_mulVecLin {r : ℕ} (T : Module.End F (Fin r → F)) :
    (LinearMap.toMatrix' T).mulVecLin = T :=
  Matrix.toLin'_toMatrix' T

private lemma sum_psiEnd_hyperplane_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (H : Submodule F (Fin r → F)) (hH : Module.finrank F H = r - 1)
    (σ : H →ₗ[F] (Fin r → F)) :
    ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F =>
        M.mulVecLin.comp H.subtype = σ),
      psiEnd (F := F) M.mulVecLin = 0 := by
  classical
  let K0 : Submodule F H := LinearMap.ker (H.subtype - σ)
  set k₀ := Module.finrank F K0
  have hk₀_le : k₀ ≤ r - 1 := by
    have := Submodule.finrank_le K0
    omega
  set d₀ := r - k₀
  have hd₀ : 1 ≤ d₀ := by omega
  have hk₀d₀ : k₀ + d₀ = r := by omega
  obtain ⟨H', hH'compl⟩ := Submodule.exists_isCompl K0
  have hfrH' : Module.finrank F H' = d₀ - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K0 H'
    rw [hH'compl.codisjoint.eq_top, hH'compl.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, hH] at hsum
    omega
  obtain ⟨L, hLcompr⟩ := Submodule.exists_isCompl H
  have hfrL : Module.finrank F L = 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H L
    rw [hLcompr.codisjoint.eq_top, hLcompr.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, hH, Module.finrank_fin_fun] at hsum
    omega
  let last : Fin d₀ := ⟨d₀ - 1, by omega⟩
  obtain ⟨e, he_H, he_K0, he_K0_snd⟩ :
      ∃ e : (Fin r → F) ≃ₗ[F] (Fin k₀ → F) × (Fin d₀ → F),
        (∀ v : Fin r → F, v ∈ H ↔ (e v).2 last = 0) ∧
        (∀ x : Fin k₀ → F, ∃ h : H, h ∈ K0 ∧ e.symm (x, 0) = h) ∧
        (∀ h : H, h ∈ K0 → (e (h : Fin r → F)).2 = 0) := by
    have : Module.Free F K0 := Module.Free.of_divisionRing F K0
    have : Module.Free F H' := Module.Free.of_divisionRing F H'
    let eK0 : K0 ≃ₗ[F] (Fin k₀ → F) := (Module.finBasis F K0).equivFun
    let eH' : H' ≃ₗ[F] (Fin (d₀ - 1) → F) :=
      ((Module.finBasis F H').reindex (finCongr hfrH')).equivFun
    let eL : L ≃ₗ[F] F :=
      (((Module.finBasis F L).reindex (finCongr hfrL)).equivFun).trans (LinearEquiv.funUnique (Fin 1) F F)
    let eH_prod : H ≃ₗ[F] (Fin k₀ → F) × (Fin (d₀ - 1) → F) :=
      (Submodule.prodEquivOfIsCompl K0 H' hH'compl).symm.trans (eK0.prodCongr eH')
    let eD0 : ((Fin (d₀ - 1) → F) × F) ≃ₗ[F] (Fin d₀ → F) :=
      { toFun := fun p i =>
          if h : (i : ℕ) < d₀ - 1 then p.1 ⟨i, h⟩ else p.2
        invFun := fun y => (fun j => y ⟨j, by omega⟩, y ⟨d₀ - 1, by omega⟩)
        map_add' := fun p q => by ext i; simp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun c p => by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
        left_inv := fun ⟨y', c⟩ => by
          apply Prod.ext
          · ext j; simp [j.isLt]
          · simp
        right_inv := fun y => by
          ext i
          by_cases h : (i : ℕ) < d₀ - 1
          · simp [h]
          · have hilt := i.isLt
            have hi : i = ⟨d₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi]
            simp }
    let e : (Fin r → F) ≃ₗ[F] (Fin k₀ → F) × (Fin d₀ → F) :=
      (Submodule.prodEquivOfIsCompl H L hLcompr).symm.trans
        ((eH_prod.prodCongr eL).trans
          { toFun := fun p => (p.1.1, eD0 (p.1.2, p.2))
            invFun := fun q => ((q.1, (eD0.symm q.2).1), (eD0.symm q.2).2)
            map_add' := fun p q => by
              apply Prod.ext
              · rfl
              · exact eD0.map_add (p.1.2, p.2) (q.1.2, q.2)
            map_smul' := fun c p => by
              apply Prod.ext
              · rfl
              · exact eD0.map_smul c (p.1.2, p.2)
            left_inv := fun ⟨⟨x, y'⟩, c⟩ => by simp
            right_inv := fun ⟨x, y⟩ => by simp })
    have hHL_symm : ∀ v : Fin r → F, (hv : v ∈ H) →
        (Submodule.prodEquivOfIsCompl H L hLcompr).symm v = (⟨v, hv⟩, 0) := by
      intro v hv
      apply (Submodule.prodEquivOfIsCompl H L hLcompr).injective
      rw [LinearEquiv.apply_symm_apply]
      change v = v + 0
      rw [add_zero]
    have hK0_symm : ∀ h : H, (hh : h ∈ K0) →
        (Submodule.prodEquivOfIsCompl K0 H' hH'compl).symm h = (⟨h, hh⟩, 0) := by
      intro h hh
      apply (Submodule.prodEquivOfIsCompl K0 H' hH'compl).injective
      rw [LinearEquiv.apply_symm_apply]
      change h = h + 0
      rw [add_zero]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro v
      constructor
      · intro hv
        have h1 := hHL_symm v hv
        simp [e, h1, eD0, last]
      · intro h0
        set p := (Submodule.prodEquivOfIsCompl H L hLcompr).symm v
        have hL0 : eL p.2 = 0 := by
          have : (e v).2 last = eL p.2 := by simp [e, p, eD0, last]
          rw [← this, h0]
        have hp2 : p.2 = 0 := eL.injective (hL0.trans (map_zero eL).symm)
        have hv_eq : v = (p.1 : Fin r → F) + (p.2 : Fin r → F) := by
          have := (Submodule.prodEquivOfIsCompl H L hLcompr).apply_symm_apply v
          simpa [p] using this.symm
        rw [hv_eq, hp2, ZeroMemClass.coe_zero, add_zero]
        exact p.1.2
    · intro x
      let k : K0 := eK0.symm x
      refine ⟨(k : H), k.2, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply]
      have h1 := hHL_symm (k : Fin r → F) (k : H).2
      have h2 := hK0_symm (k : H) k.2
      apply Prod.ext
      · simp [e, h1, eH_prod, h2, k]
      · ext i
        simp [e, h1, eH_prod, h2, eD0]
    · intro h hh
      have h1 := hHL_symm (h : Fin r → F) h.2
      have h2 := hK0_symm h hh
      ext i
      simp [e, h1, eH_prod, h2, eD0]
  let inclH : (Fin d₀ → F) →ₗ[F] H :=
    { toFun := fun y =>
        let y' : Fin d₀ → F := fun i => if i = last then 0 else y i
        ⟨e.symm (0, y'), (he_H _).mpr (by simp [y'])⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        change e.symm (0, _) = e.symm (0, _) + e.symm (0, _)
        rw [← map_add]
        congr 1
        apply Prod.ext
        · simp
        · ext i; simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c y => by
        apply Subtype.ext
        change e.symm (0, _) = c • e.symm (0, _)
        rw [← map_smul]
        congr 1
        apply Prod.ext
        · simp
        · ext i; simp only [Prod.smul_snd, Pi.smul_apply]; split_ifs <;> simp }
  let B₀ : (Fin d₀ → F) →ₗ[F] (Fin k₀ → F) :=
    (LinearMap.fst F (Fin k₀ → F) (Fin d₀ → F)).comp ((e.toLinearMap.comp σ).comp inclH)
  let σbar : (Fin d₀ → F) →ₗ[F] (Fin d₀ → F) :=
    (LinearMap.snd F (Fin k₀ → F) (Fin d₀ → F)).comp ((e.toLinearMap.comp σ).comp inclH)
  let A : Matrix (Fin d₀) (Fin d₀) F := LinearMap.toMatrix' σbar
  have hincl_last : inclH (Pi.single (M := fun _ : Fin d₀ => F) last 1) = 0 := by
    apply Subtype.ext
    change e.symm (0, _) = 0
    have hy : (fun j : Fin d₀ =>
        if j = last then (0 : F) else Pi.single (M := fun _ : Fin d₀ => F) last (1 : F) j) = 0 := by
      ext j
      by_cases hj : j = last
      · simp [hj]
      · simp [hj]
    rw [hy]
    exact map_zero e.symm
  have hAlast : ∀ i, A i last = 0 := by
    intro i
    have h1 : σbar (Pi.single (M := fun _ : Fin d₀ => F) last 1) = 0 := by
      simp [σbar, hincl_last]
    have h2 : A.mulVec (Pi.single (M := fun _ : Fin d₀ => F) last 1) = 0 := by
      rw [← h1]
      exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' σbar) _
    have h3 := congrFun h2 i
    simpa [Matrix.mulVec_single] using h3
  have hB₀last : B₀ (Pi.single last 1) = 0 := by
    simp [B₀, hincl_last]
  have hA_apply : ∀ y : Fin d₀ → F, (matOfCol hd₀ A 0).mulVec y = σbar y := by
    intro y
    have hmat : matOfCol hd₀ A 0 = A := by
      ext i j
      by_cases hj : j = last
      · subst hj; simp [matOfCol, last, hAlast i]
      · simp [matOfCol, last, hj]
    rw [hmat]
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' σbar) y
  have hK0_cond : ∀ h' : Fin d₀ → F, h' last = 0 →
      (matOfCol hd₀ A 0).mulVec h' = h' → B₀ h' = 0 → h' = 0 := by
    intro h' hh'last hfix hB0
    have hy_eq : (fun i : Fin d₀ => if i = last then (0 : F) else h' i) = h' := by
      ext i; by_cases hi : i = last <;> simp [hi, hh'last]
    have hincl : (inclH h' : Fin r → F) = e.symm (0, h') := by
      change e.symm (0, _) = e.symm (0, h')
      rw [hy_eq]
    have hσ_fix : σ (inclH h') = (inclH h' : Fin r → F) := by
      apply e.injective
      rw [hincl, e.apply_symm_apply]
      apply Prod.ext
      · exact hB0
      · change σbar h' = h'
        rw [← hA_apply h']
        exact hfix
    have hmemK0 : inclH h' ∈ K0 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Submodule.coe_subtype, hσ_fix, sub_self]
    have h0_fst : (e (inclH h')).1 = 0 := by
      rw [hincl, e.apply_symm_apply]
    have hK0_zero : (inclH h' : Fin r → F) = 0 := by
      have h2_snd : (e (inclH h' : Fin r → F)).2 = 0 := he_K0_snd (inclH h') hmemK0
      apply e.injective
      rw [map_zero]
      exact Prod.ext h0_fst h2_snd
    have hzero : e.symm (0, h') = 0 := by rw [← hincl, hK0_zero]
    exact congrArg Prod.snd (e.symm.injective (hzero.trans (map_zero e.symm).symm))
  have hsum0 := sum_psiEnd_block_eq_zero hd₀ B₀ hB₀last A hAlast hK0_cond
  rw [← hsum0]
  symm
  apply Finset.sum_bij (fun p _ => LinearMap.toMatrix' (e.symm.conj (blockEnd hd₀ B₀ A p.1 p.2)))
  · intro ⟨b, w⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    change Matrix.toLin' (LinearMap.toMatrix' (e.symm.conj (blockEnd hd₀ B₀ A b w))) v = σ ⟨v, hv⟩
    rw [Matrix.toLin'_toMatrix']
    apply e.injective
    change e (e.symm (blockEnd hd₀ B₀ A b w (e v))) = e (σ ⟨v, hv⟩)
    rw [e.apply_symm_apply]
    have hv_last : (e v).2 last = 0 := (he_H v).mp hv
    have hv_decomp : v = e.symm ((e v).1, 0) + (inclH (e v).2 : Fin r → F) := by
      apply e.injective
      rw [map_add, e.apply_symm_apply]
      have hy : (fun i : Fin d₀ => if i = last then (0 : F) else (e v).2 i) = (e v).2 := by
        ext i; by_cases hi : i = last <;> simp [hi, hv_last]
      change e v = ((e v).1, 0) + e (e.symm (0, _))
      rw [hy, e.apply_symm_apply]
      apply Prod.ext <;> simp
    rcases he_K0 (e v).1 with ⟨hk, hkK0, hkeq⟩
    have hσ_hk : σ hk = (hk : Fin r → F) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Submodule.coe_subtype, sub_eq_zero] at hkK0
      exact hkK0.symm
    have hvH_eq : (⟨v, hv⟩ : H) = hk + inclH (e v).2 := by
      apply Subtype.ext
      change v = (hk : Fin r → F) + (inclH (e v).2 : Fin r → F)
      rw [← hkeq]
      exact hv_decomp
    rw [hvH_eq, map_add, hσ_hk, map_add, ← hkeq, e.apply_symm_apply]
    apply Prod.ext
    · simp only [blockEnd, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add]
      change (e v).1 + B₀ (e v).2 + (e v).2 last • b = (e v).1 + B₀ (e v).2
      rw [hv_last, zero_smul, add_zero]
    · simp only [blockEnd, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, zero_add]
      have hsame : (matOfCol hd₀ A w).mulVec (e v).2 = (matOfCol hd₀ A 0).mulVec (e v).2 := by
        ext i
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = last
        · subst hj; simp [hv_last]
        · simp [matOfCol, last, hj]
      rw [hsame, hA_apply]
      rfl
  · intro ⟨b₁, w₁⟩ _ ⟨b₂, w₂⟩ _ heq
    have hlin : blockEnd hd₀ B₀ A b₁ w₁ = blockEnd hd₀ B₀ A b₂ w₂ := by
      have h1 := congrArg Matrix.toLin' heq
      rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix'] at h1
      exact e.symm.conj.injective h1
    have hval := LinearMap.congr_fun hlin (0, Pi.single last 1)
    have hb : b₁ = b₂ := by
      have := congrArg Prod.fst hval
      simpa [blockEnd, hB₀last, last, Pi.single_eq_same] using this
    have hw : w₁ = w₂ := by
      have := congrArg Prod.snd hval
      ext i
      have hi := congrFun this i
      simpa [blockEnd, Matrix.mulVec_single, matOfCol, last] using hi
    exact Prod.ext hb hw
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    let T := e.conj M.mulVecLin
    let b : Fin k₀ → F := (T (0, Pi.single last 1)).1
    let w : Fin d₀ → F := (T (0, Pi.single last 1)).2
    refine ⟨(b, w), Finset.mem_univ _, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply e.conj.injective
    have hcancel : e.conj (e.symm.conj (blockEnd hd₀ B₀ A b w)) = blockEnd hd₀ B₀ A b w := by
      apply LinearMap.ext
      intro p
      change e (e.symm (blockEnd hd₀ B₀ A b w (e (e.symm p)))) = blockEnd hd₀ B₀ A b w p
      simp
    rw [hcancel]
    change blockEnd hd₀ B₀ A b w = T
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hdecomp : (x, y) = (x, 0) + (0, fun i => if i = last then 0 else y i) +
        y last • (0, Pi.single last 1) := by
      apply Prod.ext
      · simp
      · ext i
        by_cases hi : i = last
        · subst hi; simp
        · simp [hi]
    have hT_K0 : T (x, 0) = (x, 0) := by
      rcases he_K0 x with ⟨hk, hkK0, hkeq⟩
      have hσ_hk : σ hk = (hk : Fin r → F) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Submodule.coe_subtype, sub_eq_zero] at hkK0
        exact hkK0.symm
      change e (M.mulVecLin (e.symm (x, 0))) = (x, 0)
      rw [hkeq]
      have hMhk := LinearMap.congr_fun hM hk
      rw [LinearMap.comp_apply, Submodule.coe_subtype, hσ_hk] at hMhk
      rw [hMhk, ← hkeq, e.apply_symm_apply]
    have hT_H' : T (0, fun i => if i = last then 0 else y i) = (B₀ y, σbar y) := by
      change e (M.mulVecLin (inclH y : Fin r → F)) = (B₀ y, σbar y)
      have hMy := LinearMap.congr_fun hM (inclH y)
      rw [LinearMap.comp_apply, Submodule.coe_subtype] at hMy
      rw [hMy]
      rfl
    apply Prod.ext
    · conv_rhs => rw [hdecomp, map_add, map_add, map_smul, hT_K0, hT_H']
      simp [blockEnd, b, last]
    · conv_rhs => rw [hdecomp, map_add, map_add, map_smul, hT_K0, hT_H']
      simp only [blockEnd, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd,
        zero_add, w, last]
      have hmat_split : (matOfCol hd₀ A w).mulVec y =
          (matOfCol hd₀ A 0).mulVec y + y last • w := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
        rw [← Finset.add_sum_erase Finset.univ (fun j => matOfCol hd₀ A 0 i j * y j) (Finset.mem_univ last)]
        have hrest : ∑ j ∈ Finset.univ.erase last, matOfCol hd₀ A w i j * y j =
            ∑ j ∈ Finset.univ.erase last, matOfCol hd₀ A 0 i j * y j := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [matOfCol, last, Finset.ne_of_mem_erase hj]
        rw [hrest]
        simp only [matOfCol, last, ite_true, Pi.zero_apply]
        ring
      rw [hmat_split, hA_apply]
  · intro ⟨b, w⟩ _
    rw [toMatrix'_mulVecLin]
    exact (psiEnd_conj e.symm (blockEnd hd₀ B₀ A b w)).symm

private lemma sum_psiEnd_proper_subspace_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (V : Submodule F (Fin r → F)) (hV : V < ⊤)
    (τ : V →ₗ[F] (Fin r → F)) :
    ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F =>
        M.mulVecLin.comp V.subtype = τ),
      psiEnd (F := F) M.mulVecLin = 0 := by
  classical
  have hfrV : Module.finrank F V < r := by
    have := Submodule.finrank_lt_finrank_of_lt hV
    simpa [finrank_top, Module.finrank_fin_fun] using this
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl V
  have hfrU : 1 ≤ Module.finrank F U := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hU.codisjoint.eq_top, hU.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, Module.finrank_fin_fun] at hsum
    omega
  let bU := Module.finBasis F U
  let U0 : Submodule F U := Submodule.span F {bU ⟨0, hfrU⟩}
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U0
  have hfrU0 : Module.finrank F U0 = 1 := by
    have hne : bU ⟨0, hfrU⟩ ≠ 0 := bU.ne_zero _
    exact finrank_span_singleton hne
  have hfrU' : Module.finrank F U' = Module.finrank F U - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U0 U'
    rw [hU'.codisjoint.eq_top, hU'.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, hfrU0] at hsum
    omega
  let H : Submodule F (Fin r → F) := V ⊔ U'.map U.subtype
  have hVH : V ≤ H := le_sup_left
  have hfrH : Module.finrank F H = r - 1 := by
    have hdisj : V ⊓ U'.map U.subtype = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxV, hxU'⟩
      have hxU : x ∈ U := by
        rcases Submodule.mem_map.mp hxU' with ⟨u, _, rfl⟩
        exact u.2
      have : x ∈ V ⊓ U := ⟨hxV, hxU⟩
      rwa [hU.disjoint.eq_bot] at this
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (U'.map U.subtype)
    rw [hdisj, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq U U', hfrU'] at hsum
    have hVU := Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hU.codisjoint.eq_top, hU.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, Module.finrank_fin_fun] at hVU
    change Module.finrank F ↥(V ⊔ U'.map U.subtype) = r - 1
    omega
  let S := Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F =>
    M.mulVecLin.comp V.subtype = τ)
  let f : Matrix (Fin r) (Fin r) F → (H →ₗ[F] (Fin r → F)) :=
    fun M => M.mulVecLin.comp H.subtype
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
    (fun M hM => Finset.mem_image_of_mem f hM)]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hcompat : σ.comp (Submodule.inclusion hVH) = τ
  · have hfib : S.filter (fun M => f M = σ) =
        Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F =>
          M.mulVecLin.comp H.subtype = σ) := by
      ext M
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hMH
      rw [← hcompat, ← hMH]
      rfl
    rw [hfib]
    exact sum_psiEnd_hyperplane_eq_zero hr H hfrH σ
  · have hfib : S.filter (fun M => f M = σ) = ∅ := by
      ext M
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hMV, hMH⟩
      apply hcompat
      rw [← hMH, ← hMV]
      rfl
    rw [hfib, Finset.sum_empty]

end HyperplaneSum

section MainProof

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
private lemma exists_gl_with_topRows {n r : ℕ} (hrn : r ≤ n)
    (R : Matrix (Fin r) (Fin n) F) (hsurj : Function.Surjective R.mulVec) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
      ∀ (i : Fin r) (j : Fin n), (g : Matrix (Fin n) (Fin n) F) (Fin.castLE hrn i) j = R i j := by
  classical
  have hlin : LinearIndependent F (fun i : Fin r => R i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
    have hdot : ∑ k : Fin r, c k * (R.mulVec v) k = 0 := by
      calc ∑ k : Fin r, c k * (R.mulVec v) k
          = ∑ k : Fin r, c k * ∑ j : Fin n, R k j * v j := rfl
        _ = ∑ j : Fin n, (∑ k : Fin r, c k * R k j) * v j := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ j : Fin n, 0 * v j := by
            apply Finset.sum_congr rfl
            intro j _
            have hj := congrFun hc j
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· * v j) hj
        _ = 0 := by simp
    rw [hv] at hdot
    rw [Finset.sum_eq_single i] at hdot
    · simpa using hdot
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hmem
      exact (hmem (Finset.mem_univ i)).elim
  let U : Submodule F (Fin n → F) := Submodule.span F (Set.range fun i : Fin r => R i)
  have hfrU : Module.finrank F U = r := by
    have := finrank_span_eq_card hlin
    simpa [U] using this
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  have hfrW : Module.finrank F W = n - r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hW.codisjoint.eq_top, hW.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero, hfrU, Module.finrank_fin_fun] at hsum
    omega
  let bW : Module.Basis (Fin (n - r)) F W := (Module.finBasis F W).reindex (finCongr hfrW)
  let rows : Fin n → (Fin n → F) := fun i =>
    if h : (i : ℕ) < r then R ⟨i, h⟩ else (bW ⟨(i : ℕ) - r, by omega⟩ : Fin n → F)
  have hrows_lin : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : Fin n → F := ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r), c i • rows i
    let w : Fin n → F := ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < r), c i • rows i
    have huU : u ∈ U := by
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      have hlt : (i : ℕ) < r := (Finset.mem_filter.mp hi).2
      simp only [rows, hlt, dif_pos]
      exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩
    have hwW : w ∈ W := by
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      have hge : ¬ (i : ℕ) < r := (Finset.mem_filter.mp hi).2
      simp only [rows, hge, dif_neg, not_false_eq_true]
      exact (bW ⟨(i : ℕ) - r, by omega⟩).2
    have huw : u + w = 0 := by
      simpa [u, w] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => (i : ℕ) < r) (fun i => c i • rows i)).trans hc
    have hu0 : u = 0 := by
      have hmem : u ∈ U ⊓ W := by
        refine ⟨huU, ?_⟩
        have : u = -w := eq_neg_of_add_eq_zero_left huw
        rw [this]
        exact W.neg_mem hwW
      rwa [hW.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hw0 : w = 0 := by
      rw [hu0, zero_add] at huw
      exact huw
    intro i
    by_cases hi : (i : ℕ) < r
    · have hcR : ∑ k : Fin r, c (Fin.castLE hrn k) • R k = 0 := by
        rw [← hu0]
        symm
        change ∑ j ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r), c j • rows j =
          ∑ k : Fin r, c (Fin.castLE hrn k) • R k
        apply Finset.sum_bij (fun (j : Fin n) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          have hval : (a : ℕ) = (b : ℕ) := congrArg (Fin.val : Fin r → ℕ) hab
          exact Fin.ext hval
        · intro k _
          refine ⟨Fin.castLE hrn k, ?_, by ext; rfl⟩
          simp [Fin.castLE]
        · intro j hj
          have hlt : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
          have hcast : Fin.castLE hrn ⟨j.1, hlt⟩ = j := Fin.ext rfl
          simp [rows, hlt, hcast]
      have := (Fintype.linearIndependent_iff.mp hlin) (fun k => c (Fin.castLE hrn k)) hcR ⟨i.1, hi⟩
      have hcast : Fin.castLE hrn ⟨i.1, hi⟩ = i := Fin.ext rfl
      simpa [hcast] using this
    · have hi_lt : (i : ℕ) < n := i.isLt
      have hcW : ∑ k : Fin (n - r), c ⟨r + k, by omega⟩ • bW k = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, ← hw0]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        symm
        change ∑ j ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < r), c j • rows j =
          ∑ k : Fin (n - r), c ⟨r + k, by omega⟩ • (bW k : Fin n → F)
        apply Finset.sum_bij (fun (j : Fin n) hj =>
            (⟨j.1 - r, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩ : Fin (n - r)))
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : ¬ (a : ℕ) < r := (Finset.mem_filter.mp ha).2
          have hb' : ¬ (b : ℕ) < r := (Finset.mem_filter.mp hb).2
          have hval : (a : ℕ) - r = (b : ℕ) - r := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨r + k.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; simp
        · intro j hj
          have hge : ¬ (j : ℕ) < r := (Finset.mem_filter.mp hj).2
          have hjlt : (j : ℕ) < n := j.isLt
          have hidx : (⟨r + ((j : ℕ) - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          simp [rows, hge, hidx]
      have := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
        (fun k => c ⟨r + k.1, by omega⟩) hcW ⟨(i : ℕ) - r, by omega⟩
      have hidx : (⟨r + ((i : ℕ) - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      simpa [hidx] using this
  let M : Matrix (Fin n) (Fin n) F := fun i j => rows i j
  have hM_inj : Function.Injective M.transpose.mulVec := by
    intro c₁ c₂ h
    have hdiff : M.transpose.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hcomb : ∑ i : Fin n, (c₁ i - c₂ i) • rows i = 0 := by
      ext j
      have hj := congrFun hdiff j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply,
        Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hj' : ∑ x : Fin n, rows x j * (c₁ x - c₂ x) = 0 := hj
      simpa [mul_comm] using hj'
    ext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hrows_lin) _ hcomb i)
  have hM_unit : IsUnit M.det := by
    have hdetT : M.transpose.det ≠ 0 := by
      intro h0
      have hlin : LinearMap.ker M.transpose.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hM_inj
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have : v ∈ LinearMap.ker M.transpose.mulVecLin := hv0
      rw [hlin, Submodule.mem_bot] at this
      exact hvne this
    rw [Matrix.det_transpose] at hdetT
    exact isUnit_iff_ne_zero.mpr hdetT
  let g : Matrix.GeneralLinearGroup (Fin n) F := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_unit.ne_zero
  refine ⟨g, fun i j => ?_⟩
  change rows (Fin.castLE hrn i) j = R i j
  simp [rows, Fin.castLE, i.isLt]

private lemma sum_over_right_inv_eq_zero {n r : ℕ} (hrn : r ≤ n)
    (W : Submodule ℂ (FullRankMat F n r → ℂ))
    (hW_inv : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, actVec g f ∈ W)
    (hW_ker : W ≤ LinearMap.ker (mapT hrn))
    {f : FullRankMat F n r → ℂ} (hf : f ∈ W) (R : Matrix (Fin r) (Fin n) F) :
    ∑ B : FullRankMat F n r, (if R * B.1 = 1 then f B else 0) = 0 := by
  classical
  by_cases hex : ∃ B : FullRankMat F n r, R * B.1 = 1
  · rcases hex with ⟨B₁, hRB₁⟩
    have hsurj : Function.Surjective R.mulVec := fun y =>
      ⟨B₁.1.mulVec y, by rw [Matrix.mulVec_mulVec, hRB₁, Matrix.one_mulVec]⟩
    obtain ⟨g, hg⟩ := exists_gl_with_topRows hrn R hsurj
    have hgf : actVec g f ∈ W := hW_inv g f hf
    have hT0 : mapT hrn (actVec g f) 1 = 0 := by
      have hmem : actVec g f ∈ LinearMap.ker (mapT hrn) := hW_ker hgf
      rw [LinearMap.mem_ker] at hmem
      exact congrFun hmem 1
    trans (mapT hrn (actVec g f) 1)
    swap
    · exact hT0
    change ∑ B : FullRankMat F n r, (if R * B.1 = 1 then f B else 0) =
      ∑ A : FullRankMat F n r,
        if topRows hrn A.1 = (1 : Matrix (Fin r) (Fin r) F) then f (actMat g⁻¹ A) else 0
    apply Finset.sum_bij (fun B _ => actMat g B)
    · intro _ _; exact Finset.mem_univ _
    · intro B₁ _ B₂ _ h
      have h1 := congrArg (actMat g⁻¹) h
      have hcancel : ∀ B : FullRankMat F n r, actMat g⁻¹ (actMat g B) = B := by
        intro B
        apply Subtype.ext
        change (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * ((g : Matrix (Fin n) (Fin n) F) * B.1) = B.1
        rw [← Matrix.mul_assoc]
        have : (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) = 1 := by simp
        rw [this, Matrix.one_mul]
      simpa [hcancel] using h1
    · intro A _
      refine ⟨actMat g⁻¹ A, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change (g : Matrix (Fin n) (Fin n) F) * ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * A.1) = A.1
      rw [← Matrix.mul_assoc]
      have : (g : Matrix (Fin n) (Fin n) F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) = 1 := by simp
      rw [this, Matrix.one_mul]
    · intro B _
      have hcancel : actMat g⁻¹ (actMat g B) = B := by
        apply Subtype.ext
        change (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * ((g : Matrix (Fin n) (Fin n) F) * B.1) = B.1
        rw [← Matrix.mul_assoc]
        have : (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) = 1 := by simp
        rw [this, Matrix.one_mul]
      have htop : topRows hrn (actMat g B).1 = R * B.1 := by
        ext i j
        simp only [topRows, actMat, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [hg i k]
      rw [hcancel, htop]
  · push Not at hex
    apply Finset.sum_eq_zero
    intro B _
    rw [if_neg (hex B)]

omit [Fintype F] [DecidableEq F] in
private lemma exists_left_inv_of_fullRank {n r : ℕ} (B : FullRankMat F n r) :
    ∃ R₁ : Matrix (Fin r) (Fin n) F, R₁ * B.1 = 1 := by
  classical
  let ImB : Submodule F (Fin n → F) := LinearMap.range B.1.mulVecLin
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl ImB
  let pB : (Fin n → F) →ₗ[F] ImB := projOfIsCompl ImB U hU
  let eB : (Fin r → F) ≃ₗ[F] ImB := LinearEquiv.ofInjective B.1.mulVecLin B.2
  let L : (Fin n → F) →ₗ[F] (Fin r → F) := eB.symm.toLinearMap.comp pB
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (LinearMap.toMatrix' L * B.1).mulVec v = (1 : Matrix (Fin r) (Fin r) F).mulVec v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hLapp : (LinearMap.toMatrix' L).mulVec (B.1.mulVec v) = L (B.1.mulVec v) :=
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) (B.1.mulVec v)
  rw [hLapp]
  have hmem : B.1.mulVec v ∈ ImB := ⟨v, rfl⟩
  have hp : pB (B.1.mulVec v) = ⟨B.1.mulVec v, hmem⟩ :=
    projOfIsCompl_apply_left hU ⟨B.1.mulVec v, hmem⟩
  change eB.symm (pB (B.1.mulVec v)) = v
  rw [hp]
  exact eB.symm_apply_apply v

private lemma kernel_sum_eq {n r : ℕ} (hr1 : 1 ≤ r) (B B₀ : FullRankMat F n r) :
    (∑ R : Matrix (Fin r) (Fin n) F,
        if R * B.1 = 1 then psiEnd (F := F) (R * B₀.1).mulVecLin else 0) =
      if B = B₀ then
        ((Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0)).card : ℤ) *
          (Fintype.card F : ℤ) ^ Nat.choose r 2
      else 0 := by
  classical
  obtain ⟨R₁, hR₁⟩ := exists_left_inv_of_fullRank B
  have hshift :
      (∑ R : Matrix (Fin r) (Fin n) F,
          if R * B.1 = 1 then psiEnd (F := F) (R * B₀.1).mulVecLin else 0) =
      ∑ Z ∈ Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0),
        psiEnd (F := F) ((R₁ + Z) * B₀.1).mulVecLin := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun Z _ => R₁ + Z)
    · intro Z hZ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      rw [Matrix.add_mul, hR₁, hZ, add_zero]
    · intro Z₁ _ Z₂ _ h
      exact add_left_cancel h
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      refine ⟨R - R₁, ?_, add_sub_cancel R₁ R⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Matrix.sub_mul, hR, hR₁, sub_self]
    · intro _ _; rfl
  rw [hshift]
  let ImB : Submodule F (Fin n → F) := LinearMap.range B.1.mulVecLin
  let V : Submodule F (Fin r → F) := ImB.comap B₀.1.mulVecLin
  by_cases hV : V = ⊤
  · set U : Matrix (Fin r) (Fin r) F := R₁ * B₀.1
    have hBU : B.1 * U = B₀.1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : v ∈ V := hV.symm ▸ Submodule.mem_top
      rcases hv with ⟨w, hw⟩
      change B.1.mulVec w = B₀.1.mulVec v at hw
      change (B.1 * (R₁ * B₀.1)).mulVec v = B₀.1.mulVec v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw,
        Matrix.mulVec_mulVec w R₁ B.1, hR₁, Matrix.one_mulVec]
    have hZ0 : ∀ Z : Matrix (Fin r) (Fin n) F, Z * B.1 = 0 → (R₁ + Z) * B₀.1 = U := by
      intro Z hZ
      rw [Matrix.add_mul, ← hBU, ← Matrix.mul_assoc Z B.1 U, hZ, Matrix.zero_mul, add_zero,
        ← Matrix.mul_assoc, hR₁, Matrix.one_mul]
    have hsum_const :
        ∑ Z ∈ Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0),
          psiEnd (F := F) ((R₁ + Z) * B₀.1).mulVecLin =
        ((Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0)).card : ℤ) *
          psiEnd (F := F) U.mulVecLin := by
      rw [Finset.sum_congr rfl (fun Z hZ => by
        rw [hZ0 Z (Finset.mem_filter.mp hZ).2])]
      simp
    rw [hsum_const]
    by_cases hBB0 : B = B₀
    · subst hBB0
      rw [if_pos rfl]
      have hU1 : U = 1 := hR₁
      rw [hU1]
      have h1 : (1 : Matrix (Fin r) (Fin r) F).mulVecLin = LinearMap.id := by
        apply LinearMap.ext; intro v; simp
      rw [h1, psiEnd_id, Module.finrank_fin_fun]
    · rw [if_neg hBB0]
      have hU_ne1 : U.mulVecLin ≠ LinearMap.id := by
        intro h1
        apply hBB0
        apply Subtype.ext
        have hU1 : U = 1 := by
          apply Matrix.toLin'.injective
          apply LinearMap.ext
          intro v
          simpa using LinearMap.congr_fun h1 v
        rw [← hBU, hU1, Matrix.mul_one]
      have hU_inj : Function.Injective U.mulVecLin := by
        intro x y hxy
        apply B₀.2
        have : B.1.mulVec (U.mulVec x) = B.1.mulVec (U.mulVec y) := congrArg B.1.mulVec hxy
        simpa [Matrix.mulVec_mulVec, hBU] using this
      have hU_bij : Function.Bijective U.mulVecLin := Finite.injective_iff_bijective.mp hU_inj
      rw [psiEnd_of_bijective_ne_id U.mulVecLin hU_bij hU_ne1, mul_zero]
  · have hVlt : V < ⊤ := lt_top_iff_ne_top.mpr hV
    have hBB0 : B ≠ B₀ := by
      intro heq
      subst heq
      apply hV
      rw [eq_top_iff]
      intro v _
      exact ⟨v, rfl⟩
    rw [if_neg hBB0]
    let Zspace : Submodule F (Matrix (Fin r) (Fin n) F) :=
      { carrier := {Z | Z * B.1 = 0}
        add_mem' := fun {a b} ha hb => by
          change (a + b) * B.1 = 0
          rw [Matrix.add_mul, ha, hb, add_zero]
        zero_mem' := by
          change (0 : Matrix (Fin r) (Fin n) F) * B.1 = 0
          exact Matrix.zero_mul _
        smul_mem' := fun c {a} ha => by
          change (c • a) * B.1 = 0
          rw [Matrix.smul_mul, ha, smul_zero] }
    let Mspace : Submodule F (Matrix (Fin r) (Fin r) F) :=
      { carrier := {M | M.mulVecLin.comp V.subtype = 0}
        add_mem' := fun {a b} ha hb => by
          change (a + b).mulVecLin.comp V.subtype = 0
          apply LinearMap.ext
          intro v
          change (a + b).mulVec v.1 = 0
          rw [Matrix.add_mulVec]
          have ha' := LinearMap.congr_fun ha v
          have hb' := LinearMap.congr_fun hb v
          change a.mulVec v.1 = 0 at ha'
          change b.mulVec v.1 = 0 at hb'
          rw [ha', hb', add_zero]
        zero_mem' := by
          change (0 : Matrix (Fin r) (Fin r) F).mulVecLin.comp V.subtype = 0
          apply LinearMap.ext; intro v; simp
        smul_mem' := fun c {a} ha => by
          change (c • a).mulVecLin.comp V.subtype = 0
          apply LinearMap.ext
          intro v
          change (c • a).mulVec v.1 = 0
          rw [Matrix.smul_mulVec]
          have ha' := LinearMap.congr_fun ha v
          change a.mulVec v.1 = 0 at ha'
          rw [ha', smul_zero] }
    let Ψ : Zspace →ₗ[F] Mspace :=
      { toFun := fun Z => ⟨Z.1 * B₀.1, by
          change (Z.1 * B₀.1).mulVecLin.comp V.subtype = 0
          apply LinearMap.ext
          rintro ⟨v, hv⟩
          rcases hv with ⟨w, hw⟩
          change B.1.mulVec w = B₀.1.mulVec v at hw
          change (Z.1 * B₀.1).mulVec v = 0
          rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Z.2, Matrix.zero_mulVec]⟩
        map_add' := fun Z₁ Z₂ => by apply Subtype.ext; exact Matrix.add_mul _ _ _
        map_smul' := fun c Z => by apply Subtype.ext; exact Matrix.smul_mul _ _ _ }
    have hΨ_surj : Function.Surjective Ψ := by
      rintro ⟨M, hM⟩
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl V
      let ImW' : Submodule F (Fin n → F) := W'.map B₀.1.mulVecLin
      have hdisj : Disjoint ImB ImW' := by
        rw [Submodule.disjoint_def]
        intro x hxB hxW'
        rcases Submodule.mem_map.mp hxW' with ⟨w', hw'W', rfl⟩
        have hw'V : w' ∈ V := hxB
        have : w' ∈ V ⊓ W' := ⟨hw'V, hw'W'⟩
        rw [hW'.disjoint.eq_bot, Submodule.mem_bot] at this
        simp [this]
      obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (ImB ⊔ ImW')
      let pBW : (Fin n → F) →ₗ[F] (ImB ⊔ ImW' : Submodule F (Fin n → F)) :=
        projOfIsCompl (ImB ⊔ ImW') U' hU'
      have hcomp_inner : IsCompl (ImB.comap (ImB ⊔ ImW').subtype) (ImW'.comap (ImB ⊔ ImW').subtype) := by
        rw [isCompl_iff]
        constructor
        · rw [Submodule.disjoint_def]
          intro x hx1 hx2
          apply Subtype.ext
          exact Submodule.disjoint_def.mp hdisj x.1 hx1 hx2
        · rw [codisjoint_iff, eq_top_iff]
          intro ⟨x, hx⟩ _
          rw [Submodule.mem_sup] at hx ⊢
          rcases hx with ⟨a, ha, b, hb, hab⟩
          refine ⟨⟨a, Submodule.mem_sup_left ha⟩, ha, ⟨b, Submodule.mem_sup_right hb⟩, hb, Subtype.ext hab⟩
      let pW : (ImB ⊔ ImW' : Submodule F (Fin n → F)) →ₗ[F]
          (ImW'.comap (ImB ⊔ ImW').subtype) :=
        projOfIsCompl _ _ hcomp_inner.symm
      let eW' : W' ≃ₗ[F] ImW' :=
        (LinearEquiv.ofInjective (B₀.1.mulVecLin.comp W'.subtype)
          (B₀.2.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ _ (by ext x; simp [ImW']))
      let eW'2 : (ImW'.comap (ImB ⊔ ImW').subtype) ≃ₗ[F] ImW' :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, Submodule.mem_sup_right y.2⟩, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let L : (Fin n → F) →ₗ[F] (Fin r → F) :=
        (M.mulVecLin.comp W'.subtype).comp (eW'.symm.toLinearMap.comp (eW'2.toLinearMap.comp (pW.comp pBW)))
      let Z : Matrix (Fin r) (Fin n) F := LinearMap.toMatrix' L
      have hZB : Z * B.1 = 0 := by
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro v
        simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec]
        have hZapp : Z.mulVec (B.1.mulVec v) = L (B.1.mulVec v) :=
          LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) (B.1.mulVec v)
        rw [hZapp]
        have hmemB : B.1.mulVec v ∈ ImB := ⟨v, rfl⟩
        have hmemBW : B.1.mulVec v ∈ ImB ⊔ ImW' := Submodule.mem_sup_left hmemB
        have hp1 : pBW (B.1.mulVec v) = ⟨B.1.mulVec v, hmemBW⟩ :=
          projOfIsCompl_apply_left hU' ⟨B.1.mulVec v, hmemBW⟩
        have hp2 : pW ⟨B.1.mulVec v, hmemBW⟩ = 0 :=
          projOfIsCompl_apply_right hcomp_inner.symm ⟨⟨B.1.mulVec v, hmemBW⟩, hmemB⟩
        simp [L, hp1, hp2]
      refine ⟨⟨Z, hZB⟩, Subtype.ext ?_⟩
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv_split : v ∈ V ⊔ W' := hW'.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hv_split
      rcases hv_split with ⟨a, haV, b, hbW', rfl⟩
      simp only [Matrix.toLin'_apply]
      change (Z * B₀.1).mulVec (a + b) = M.mulVec (a + b)
      rw [← Matrix.mulVec_mulVec]
      have hZapp : Z.mulVec (B₀.1.mulVec (a + b)) = L (B₀.1.mulVec (a + b)) :=
        LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) (B₀.1.mulVec (a + b))
      rw [hZapp, Matrix.mulVec_add, Matrix.mulVec_add, map_add]
      have hLa : L (B₀.1.mulVec a) = 0 := by
        rcases haV with ⟨w, hw⟩
        have h1 : B₀.1.mulVec a = B.1.mulVec w := hw.symm
        rw [h1]
        have := LinearMap.congr_fun (congrArg Matrix.toLin' hZB) w
        have hZapp' : Z.mulVec (B.1.mulVec w) = L (B.1.mulVec w) :=
          LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) (B.1.mulVec w)
        simpa [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hZapp'] using this
      have hMa : M.mulVec a = 0 := by
        have := LinearMap.congr_fun hM ⟨a, haV⟩
        simpa using this
      have hLb : L (B₀.1.mulVec b) = M.mulVec b := by
        have hmemW : B₀.1.mulVec b ∈ ImW' := Submodule.mem_map.mpr ⟨b, hbW', rfl⟩
        have hmemBW : B₀.1.mulVec b ∈ ImB ⊔ ImW' := Submodule.mem_sup_right hmemW
        have hp1 : pBW (B₀.1.mulVec b) = ⟨B₀.1.mulVec b, hmemBW⟩ :=
          projOfIsCompl_apply_left hU' ⟨B₀.1.mulVec b, hmemBW⟩
        have hp2 : pW ⟨B₀.1.mulVec b, hmemBW⟩ = ⟨⟨B₀.1.mulVec b, hmemBW⟩, hmemW⟩ :=
          projOfIsCompl_apply_left hcomp_inner.symm ⟨⟨B₀.1.mulVec b, hmemBW⟩, hmemW⟩
        have he2 : eW'2 ⟨⟨B₀.1.mulVec b, hmemBW⟩, hmemW⟩ = eW' ⟨b, hbW'⟩ := rfl
        simp [L, hp1, hp2, he2]
      rw [hLa, hMa, hLb]
    let τ : V →ₗ[F] (Fin r → F) := (R₁ * B₀.1).mulVecLin.comp V.subtype
    let fiber : Finset (Matrix (Fin r) (Fin r) F) :=
      Finset.univ.filter (fun M : Matrix (Fin r) (Fin r) F => M.mulVecLin.comp V.subtype = τ)
    have hmaps : ∀ Z ∈ Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0),
        (R₁ + Z) * B₀.1 ∈ fiber := by
      intro Z hZ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hZ0 : Z * B.1 = 0 := (Finset.mem_filter.mp hZ).2
      apply LinearMap.ext
      rintro ⟨v, hv⟩
      change ((R₁ + Z) * B₀.1).mulVec v = (R₁ * B₀.1).mulVec v
      rcases hv with ⟨w, hw⟩
      change B.1.mulVec w = B₀.1.mulVec v at hw
      have hZ0v : (Z * B₀.1).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hZ0, Matrix.zero_mulVec]
      rw [Matrix.add_mul, Matrix.add_mulVec, hZ0v, add_zero]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    set kcard : ℤ := ((Finset.univ.filter (fun Z : Zspace => Ψ Z = 0)).card : ℤ)
    have hfib_card : ∀ M ∈ fiber,
        ((Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0)).filter
          (fun Z => (R₁ + Z) * B₀.1 = M)).card =
        (Finset.univ.filter (fun Z : Zspace => Ψ Z = 0)).card := by
      intro M hM
      have hMdiff : M - R₁ * B₀.1 ∈ Mspace := by
        have hMτ : M.mulVecLin.comp V.subtype = τ := (Finset.mem_filter.mp hM).2
        change (M - R₁ * B₀.1).mulVecLin.comp V.subtype = 0
        apply LinearMap.ext
        rintro ⟨v, hv⟩
        have h1 := LinearMap.congr_fun hMτ ⟨v, hv⟩
        change (M - R₁ * B₀.1).mulVec v = 0
        rw [Matrix.sub_mulVec]
        exact sub_eq_zero.mpr h1
      obtain ⟨Z₀, hZ₀⟩ := hΨ_surj ⟨M - R₁ * B₀.1, hMdiff⟩
      have hZ₀_eq : Z₀.1 * B₀.1 = M - R₁ * B₀.1 := congrArg Subtype.val hZ₀
      apply Finset.card_bij
        (s := (Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0)).filter
          (fun Z => (R₁ + Z) * B₀.1 = M))
        (fun Z hZ => (⟨Z - Z₀.1, Zspace.sub_mem
          (show Z ∈ Zspace from (Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).2) Z₀.2⟩ : Zspace))
      · intro Z hZ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
        apply Subtype.ext
        change (Z - Z₀.1) * B₀.1 = 0
        rw [Matrix.sub_mul, hZ₀_eq]
        have h1 : R₁ * B₀.1 + Z * B₀.1 = M := by simpa [Matrix.add_mul] using hZ.2
        have h2 : Z * B₀.1 = M - R₁ * B₀.1 := eq_sub_of_add_eq' h1
        rw [h2, sub_self]
      · intro Z₁ _ Z₂ _ h
        exact sub_left_inj.mp (congrArg Subtype.val h)
      · intro Z hZ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        have hZmul : Z.1 * B₀.1 = 0 := congrArg Subtype.val hZ
        refine ⟨Z.1 + Z₀.1, ?_, Subtype.ext (add_sub_cancel_right Z.1 Z₀.1)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Zspace.add_mem Z.2 Z₀.2, ?_⟩
        rw [Matrix.add_mul, Matrix.add_mul, hZmul, zero_add, hZ₀_eq, add_sub_cancel]
    have hrewrite :
        ∑ M ∈ fiber,
          ∑ Z ∈ (Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B.1 = 0)).filter
            (fun Z => (R₁ + Z) * B₀.1 = M),
            psiEnd (F := F) ((R₁ + Z) * B₀.1).mulVecLin =
        kcard * ∑ M ∈ fiber, psiEnd (F := F) M.mulVecLin := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M hM
      rw [Finset.sum_congr rfl (fun Z hZ => by rw [(Finset.mem_filter.mp hZ).2])]
      simp [Finset.sum_const, hfib_card M hM, kcard]
    rw [hrewrite, sum_psiEnd_proper_subspace_eq_zero hr1 V hVlt τ, mul_zero]

private lemma main_proof {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (W : Submodule ℂ (FullRankMat F n r → ℂ))
    (hW_inv : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, actVec g f ∈ W)
    (hW_ker : W ≤ LinearMap.ker (mapT hrn)) :
    W = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext B₀
  have hsum0 : ∑ R : Matrix (Fin r) (Fin n) F,
      ((psiEnd (F := F) (R * B₀.1).mulVecLin : ℤ) : ℂ) *
        (∑ B : FullRankMat F n r, if R * B.1 = 1 then f B else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro R _
    rw [sum_over_right_inv_eq_zero hrn W hW_inv hW_ker hf R, mul_zero]
  have hswap :
      (∑ R : Matrix (Fin r) (Fin n) F,
        ((psiEnd (F := F) (R * B₀.1).mulVecLin : ℤ) : ℂ) *
          (∑ B : FullRankMat F n r, if R * B.1 = 1 then f B else 0)) =
      ∑ B : FullRankMat F n r, f B *
        (((∑ R : Matrix (Fin r) (Fin n) F,
          if R * B.1 = 1 then psiEnd (F := F) (R * B₀.1).mulVecLin else 0) : ℤ) : ℂ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B _
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R _
    split_ifs <;> simp [mul_comm]
  rw [hswap] at hsum0
  simp only [kernel_sum_eq hr1 _ B₀] at hsum0
  rw [Finset.sum_eq_single B₀] at hsum0
  · simp only [if_true] at hsum0
    have hcard_pos : 0 < (Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B₀.1 = 0)).card := by
      refine Finset.card_pos.mpr ⟨0, ?_⟩
      simp
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    have hcoeff_pos : (0 : ℤ) <
        ((Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B₀.1 = 0)).card : ℤ) *
          (Fintype.card F : ℤ) ^ Nat.choose r 2 := by
      positivity
    have hcoeff_ne :
        ((((Finset.univ.filter (fun Z : Matrix (Fin r) (Fin n) F => Z * B₀.1 = 0)).card : ℤ) *
          (Fintype.card F : ℤ) ^ Nat.choose r 2 : ℤ) : ℂ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (ne_of_gt hcoeff_pos)
    exact (mul_eq_zero.mp hsum0).resolve_right hcoeff_ne
  · intro B _ hB
    simp [hB]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

end MainProof

end MO201516Proof

theorem OMA.solution : type_of% @OMA.S_mo_201516.main :=
  fun hr1 hrn W hW_inv hW_ker => MO201516Proof.main_proof hr1 hrn W hW_inv hW_ker
