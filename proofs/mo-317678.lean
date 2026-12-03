import OMAStatements.S_mo_317678
namespace OMA.X_mo_317678

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement

section StageTheory

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
variable {K : Type} [Field K]

private abbrev SL := Matrix.SpecialLinearGroup I K

private lemma diag_as_transvections {i j : I} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    diag2n hij a ha =
      transvection hij (a - 1) * transvection hij.symm 1 *
        transvection hij (a⁻¹ - 1) * transvection hij.symm (-a) := by
  apply Subtype.ext
  simp only [diag2n_coe, coe_mul, transvection_coe, mul_add, add_mul, one_mul, mul_one,
    Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij _, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hu : u = i <;> by_cases hu' : u = j <;>
    by_cases hv : v = i <;> by_cases hv' : v = j <;> by_cases huv : u = v <;>
    simp_all [eq_comm] <;> field_simp <;> ring

private lemma transvection_induction (P : SpecialLinearGroup I K → Prop)
    (ht : ∀ (i j : I) (hij : i ≠ j) (a : K), P (transvection hij a))
    (hm : ∀ A B, P A → P B → P (A * B)) (A : SpecialLinearGroup I K) : P A := by
  apply diagonal_transvection_induction' P A _ ht hm
  intro i j hij a ha
  rw [diag_as_transvections hij ha]
  exact hm _ _ (hm _ _ (hm _ _ (ht i j hij _) (ht j i hij.symm _)) (ht i j hij _))
    (ht j i hij.symm _)

private lemma distinct_middle (hc : 2 < Fintype.card I) (i j : I) : ∃ k : I, i ≠ k ∧ k ≠ j := by
  by_contra! h
  have hs : (Finset.univ : Finset I) ⊆ {i, j} := by
    intro k hk
    by_cases hk : i = k
    · simp [hk]
    · simp [← h k hk]
  have hh := Finset.card_le_card hs
  have hj := Finset.card_insert_le i ({j} : Finset I)
  simp at hh hj
  omega

private lemma single_mul_cases (i j k l : I) (a b : K) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  by_cases h : j = k
  · subst k
    simp
  · rw [if_neg h]
    exact Matrix.single_mul_single_of_ne a i j k h b

private lemma comm_eq_of_mul {H : Type} [Group H] {A B C : H} (h : A * B = C * (B * A)) :
    ⁅A, B⁆ = C := by
  rw [commutatorElement_def, h]
  simp only [← mul_assoc, mul_inv_cancel_right]

private lemma transvection_commutator {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : K) :
    ⁅transvection hik a, transvection hkj (1 : K)⁆ = transvection hij a := by
  have h :
      transvection hik a * transvection hkj (1 : K) =
        transvection hij a * (transvection hkj (1 : K) * transvection hik a) := by
    apply Subtype.ext
    simp only [coe_mul, transvection_coe, mul_add, add_mul, one_mul, mul_one,
      single_mul_cases, if_neg hij.symm, if_neg hkj.symm, add_zero]
    ac_rfl
  exact comm_eq_of_mul h

private lemma perfect_SL (hc : 2 < Fintype.card I) : commutator (SpecialLinearGroup I K) = ⊤ := by
  apply le_antisymm le_top
  intro A _
  apply transvection_induction (fun M => M ∈ commutator (SpecialLinearGroup I K)) _ (fun _ _ => mul_mem) A
  intro i j hij a
  obtain ⟨k, hik, hkj⟩ := distinct_middle hc i j
  rw [← transvection_commutator hij hik hkj a]
  exact Subgroup.subset_closure
    ⟨transvection hik a, Subgroup.mem_top _, transvection hkj 1, Subgroup.mem_top _, rfl⟩

private lemma lineStab_generates : (⨆ p : (ℙ K (I → K)), lineStab p.submodule) = (⊤ : Subgroup (SpecialLinearGroup I K)) := by
  apply le_antisymm le_top
  intro A _
  apply transvection_induction (fun M => M ∈ ⨆ p : (ℙ K (I → K)), lineStab p.submodule) _
    (fun _ _ => mul_mem) A
  intro i j hij a
  let ei : I → K := Pi.single i 1
  have hei : ei ≠ 0 := by
    intro hz
    have h := congrFun hz i
    simp [ei] at h
  let p : (ℙ K (I → K)) := Projectivization.mk K ei hei
  apply (le_iSup (fun p : (ℙ K (I → K)) => lineStab p.submodule) p)
  dsimp only [p]
  rw [Projectivization.submodule_mk]
  exact SL2Gen.transvection_mem_lineStab hij a

private noncomputable def iwasawa_SL : MulAction.IwasawaStructure (SpecialLinearGroup I K) (ℙ K (I → K)) where
  T p := lineStab p.submodule
  is_comm p := by
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
  is_conj g p := by
    rw [PSL.smul_submodule, lineStab_smul]
  is_generator := lineStab_generates

private theorem normal_SL (hc : 2 < Fintype.card I) (N : Subgroup (SpecialLinearGroup I K))
    [N.Normal] : N ≤ Subgroup.center (SpecialLinearGroup I K) ∨ N = ⊤ := by
  by_cases h : MulAction.fixedPoints N (ℙ K (I → K)) = Set.univ
  · left
    intro g hg
    rw [← Projectivization.SL_mulAction_ker]
    change MulAction.toPermHom (SpecialLinearGroup I K) (ℙ K (I → K)) g = 1
    apply Equiv.ext
    intro x
    exact (MulAction.mem_fixedPoints.mp (h ▸ Set.mem_univ x)) ⟨g, hg⟩
  · right
    have hc' := iwasawa_SL.commutator_le N h
    rw [perfect_SL hc] at hc'
    exact top_le_iff.mp hc'

end StageTheory

private abbrev Field2 := AlgebraicClosure (ZMod 2)

private abbrev Index : ℕ → Type
  | 0 => Fin 3
  | n + 1 => Index n × Fin 3

private instance indexFin : ∀ n, Fintype (Index n)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | n + 1 => have := indexFin n; inferInstanceAs (Fintype (Index n × Fin 3))

private instance indexDec : ∀ n, DecidableEq (Index n)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | n + 1 => have := indexDec n; inferInstanceAs (DecidableEq (Index n × Fin 3))

private def distinguished : ∀ n, Index n
  | 0 => (0 : Fin 3)
  | n + 1 => (distinguished n, 0)

private instance (n : ℕ) : Nonempty (Index n) := ⟨distinguished n⟩

private theorem indexCard (n : ℕ) : Fintype.card (Index n) = 3^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Index n × Fin 3) = 3^(n+1+1)
    rw [Fintype.card_prod, ih, Fintype.card_fin]
    exact (pow_succ (3 : ℕ) (n+1)).symm

private theorem indexLarge (n : ℕ) : 2 < Fintype.card (Index n) := by
  rw [indexCard]
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ n + 1)
  omega

private instance (n : ℕ) : Nontrivial (Index n) :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := indexLarge n; omega)

private abbrev Stage (n : ℕ) := SpecialLinearGroup (Index n) Field2

private noncomputable def next (n : ℕ) : Stage n →* Stage (n+1) where
  toFun A := ⟨Matrix.blockDiagonal (fun _ : Fin 3 => A.val), by
    rw [Matrix.det_blockDiagonal]
    simp [A.property]⟩
  map_one' := Subtype.ext (Matrix.blockDiagonal_one)
  map_mul' A B := by
    apply Subtype.ext
    change Matrix.blockDiagonal (fun _ : Fin 3 => A.val * B.val) =
      Matrix.blockDiagonal (fun _ : Fin 3 => A.val) * Matrix.blockDiagonal (fun _ : Fin 3 => B.val)
    exact Matrix.blockDiagonal_mul (fun _ : Fin 3 => A.val) (fun _ : Fin 3 => B.val)

private theorem next_inj (n : ℕ) : Function.Injective (next n) := by
  intro a b h
  have hh := congrArg Subtype.val h
  change Matrix.blockDiagonal (fun _ : Fin 3 => a.val) = Matrix.blockDiagonal (fun _ : Fin 3 => b.val) at hh
  exact Subtype.ext (congrFun (Matrix.blockDiagonal_injective hh) 0)

private noncomputable def stepTo (i j : ℕ) (h : i ≤ j) : Stage i →* Stage j :=
  Nat.leRecOn (C := fun n => Stage i →* Stage n) h
    (fun {k} g => (next k).comp g) (MonoidHom.id _)

private theorem stepSelf (i : ℕ) (a : Stage i) : stepTo i i le_rfl a = a := by
  unfold stepTo
  simp [Nat.leRecOn_self]

private theorem stepSucc {i j : ℕ} (h : i ≤ j) (a : Stage i) :
    stepTo i (j+1) (h.trans (Nat.le_succ j)) a = next j (stepTo i j h a) := by
  unfold stepTo
  rw [Nat.leRecOn_succ h]
  rfl

private instance : DirectedSystem Stage (fun i j h => stepTo i j h) where
  map_self := fun {i} => stepSelf i
  map_map := by
    intro k j i hij hjk a
    induction k, hjk using Nat.le_induction with
    | base => rw [stepSelf]
    | succ k hjk ih => rw [stepSucc hjk, stepSucc (hij.trans hjk), ih]

private theorem step_inj (i j : ℕ) (h : i ≤ j) : Function.Injective (stepTo i j h) := by
  induction j, h using Nat.le_induction with
  | base => intro a b hh; simpa [stepSelf] using hh
  | succ j h ih =>
    intro a b hh
    apply ih
    apply next_inj j
    rw [stepSucc h, stepSucc h] at hh
    exact hh

private abbrev Limit := DirectLimit Stage stepTo

private noncomputable def incl (i : ℕ) : Stage i →* Limit where
  toFun a := ⟦⟨i, a⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

private theorem incl_inj (i : ℕ) : Function.Injective (incl i) := DirectLimit.mk_injective _ step_inj i

private theorem incl_commute {i j : ℕ} (h : i ≤ j) (a : Stage i) :
    incl j (stepTo i j h a) = incl i a := DirectLimit.mk_apply i j a h

private theorem limit_perfect : commutator Limit = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk stepTo z
  have ha : a ∈ commutator (Stage i) := by rw [perfect_SL (indexLarge i)]; trivial
  have hh := Subgroup.mem_map_of_mem (incl i) ha
  rw [map_commutator_eq] at hh
  exact Subgroup.commutator_mono le_top le_top hh

private noncomputable def scalarStage (i : ℕ) (r : Field2) (hr : r^(3^(i+1)) = 1) : Stage i :=
  ⟨Matrix.scalar (Index i) r, by simpa [indexCard] using hr⟩

private theorem scalarStage_center (i : ℕ) (r : Field2) (hr : r^(3^(i+1)) = 1) :
    scalarStage i r hr ∈ Subgroup.center (Stage i) :=
  Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨r, indexCard i ▸ hr, rfl⟩

private theorem next_scalar (i : ℕ) (r : Field2) (hr : r^(3^(i+1)) = 1) :
    next i (scalarStage i r hr) =
      scalarStage (i+1) r (by rw [pow_succ (3 : ℕ) (i+1), pow_mul, hr, one_pow]) := by
  apply Subtype.ext
  ext ⟨a, j⟩ ⟨b, k⟩
  change Matrix.blockDiagonal (fun _ : Fin 3 => Matrix.scalar (Index i) r) (a, j) (b, k) =
    Matrix.scalar (Index i × Fin 3) r (a, j) (b, k)
  by_cases h : j = k <;> by_cases h' : a = b <;>
    simp [Matrix.blockDiagonal, Matrix.scalar_apply, Matrix.diagonal_apply, h, h']

private theorem step_scalar (i j : ℕ) (h : i ≤ j) (r : Field2) (hr : r^(3^(i+1)) = 1) :
    ∃ hj : r^(3^(j+1)) = 1, stepTo i j h (scalarStage i r hr) = scalarStage j r hj := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨hr, stepSelf _ _⟩
  | succ j h ih =>
    obtain ⟨hj, he⟩ := ih
    rw [stepSucc h, he]
    exact ⟨_, next_scalar j r hj⟩

private theorem step_preserves_center {i j : ℕ} (h : i ≤ j) {a : Stage i}
    (ha : a ∈ Subgroup.center (Stage i)) :
    stepTo i j h a ∈ Subgroup.center (Stage j) := by
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  rw [indexCard] at hr
  have he' : scalarStage i r hr = a := Subtype.ext he
  obtain ⟨hj, hh⟩ := step_scalar i j h r hr
  rw [← he', hh]
  exact scalarStage_center j r hj

private theorem incl_center {i : ℕ} {a : Stage i} :
    incl i a ∈ Subgroup.center Limit ↔ a ∈ Subgroup.center (Stage i) := by
  constructor
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply incl_inj i
    simpa only [map_mul] using Subgroup.mem_center_iff.mp h (incl i b)
  · intro ha
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨j, b, rfl⟩ := DirectLimit.exists_eq_mk stepTo z
    change incl j b * incl i a = incl i a * incl j b
    let k := max i j
    have hi : i ≤ k := le_max_left _ _
    have hj : j ≤ k := le_max_right _ _
    rw [← incl_commute hi a, ← incl_commute hj b, ← map_mul, ← map_mul]
    congr 1
    exact Subgroup.mem_center_iff.mp (step_preserves_center hi ha) _

private theorem normal_limit (N : Subgroup Limit) [N.Normal] :
    N ≤ Subgroup.center Limit ∨ N = ⊤ := by
  by_cases h : N ≤ Subgroup.center Limit
  · exact Or.inl h
  right
  rw [SetLike.not_le_iff_exists] at h
  obtain ⟨x, hxN, hxc⟩ := h
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk stepTo x
  apply top_le_iff.mp
  intro y _
  obtain ⟨j, b, rfl⟩ := DirectLimit.exists_eq_mk stepTo y
  let k := max i j
  have hi : i ≤ k := le_max_left _ _
  have hj : j ≤ k := le_max_right _ _
  change incl j b ∈ N
  rw [← incl_commute hj b]
  change stepTo j k hj b ∈ N.comap (incl k)
  rcases normal_SL (K := Field2) (indexLarge k) (N.comap (incl k)) with h' | h'
  · exfalso
    apply hxc
    rw [show (⟦⟨i, a⟩⟧ : Limit) = incl k (stepTo i k hi a) from (incl_commute hi a).symm]
    apply incl_center.mpr
    exact h' (show incl k (stepTo i k hi a) ∈ N from incl_commute hi a ▸ hxN)
  · rw [h']
    trivial

private noncomputable abbrev Center := Subgroup.center Limit
private noncomputable abbrev Q := Limit ⧸ Center

private theorem noncentral_transvection (a : Field2) :
    incl 0 (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) a) ∈ Center ↔
      a = 0 :=
  incl_center.trans (Matrix.SpecialLinearGroup.transvection_mem_center_iff _ _)

private theorem quotient_infinite : Infinite Q := by
  classical
  let T : Field2 → Stage 0 := fun a =>
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) a
  apply Infinite.of_injective (fun a : Field2 => QuotientGroup.mk (incl 0 (T a)) : Field2 → Q)
  intro a b hab
  have he : incl 0 (T a * (T b)⁻¹) ∈ Center := by
    rw [map_mul, map_inv, ← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp hab
  have hh : T a * (T b)⁻¹ = T (a-b) := by
    dsimp [T]
    rw [Matrix.SpecialLinearGroup.transvection_inv, ← Matrix.SpecialLinearGroup.transvection_add,
      sub_eq_add_neg]
  rw [hh] at he
  exact sub_eq_zero.mp ((noncentral_transvection _).mp he)

private theorem quotient_simple : IsSimpleGroup Q := by
  have : Infinite Q := quotient_infinite
  apply IsSimpleGroup.mk
  intro N hN
  let f : Limit →* Q := QuotientGroup.mk' Center
  have hsur : Function.Surjective f := QuotientGroup.mk'_surjective Center
  rcases normal_limit (N.comap f) with h | h
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    obtain ⟨x, rfl⟩ := hsur a
    exact (QuotientGroup.eq_one_iff x).mpr (h ha)
  · right
    apply top_le_iff.mp
    intro a _
    obtain ⟨x, rfl⟩ := hsur a
    change x ∈ N.comap f
    rw [h]
    trivial

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem three_ne : (3 : Field2) ≠ 0 := by
  have ht : (2 : Field2) = 0 := CharP.cast_eq_zero Field2 2
  rw [show (3 : Field2) = 2 + 1 by norm_num, ht, zero_add]
  exact one_ne_zero

private noncomputable def zeta : ℕ → Field2
  | 0 => by
    have : NeZero (3 : Field2) := ⟨three_ne⟩
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot Field2 3).choose
  | n+1 => (IsAlgClosed.exists_pow_nat_eq (zeta n) (by decide : 0 < 3)).choose

private theorem zeta_cube (n : ℕ) : zeta (n+1)^3 = zeta n := by
  exact (IsAlgClosed.exists_pow_nat_eq (zeta n) (by decide : 0 < 3)).choose_spec

private theorem zeta_primitive (n : ℕ) : IsPrimitiveRoot (zeta n) (3^(n+1)) := by
  induction n with
  | zero =>
    have : NeZero (3 : Field2) := ⟨three_ne⟩
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot Field2 3).choose_spec
  | succ n ih =>
    have ho : orderOf (zeta (n+1)) = 3^(n+1+1) := by
      apply orderOf_eq_prime_pow
      · intro he
        have hbad : zeta n^(3^n) = 1 := by
          rw [← zeta_cube n, ← pow_mul, ← pow_succ' (3 : ℕ) n, he]
        exact ih.pow_ne_one_of_pos_of_lt (by positivity)
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) hbad
      · rw [pow_succ' (3 : ℕ) (n+1), pow_mul, zeta_cube n]
        exact ih.pow_eq_one
    exact ho ▸ IsPrimitiveRoot.orderOf _

private theorem zeta_promote {i j : ℕ} (h : i ≤ j) : zeta j^(3^(j-i)) = zeta i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [show j+1-i = j-i+1 by omega, pow_succ' (3 : ℕ) (j-i), pow_mul, zeta_cube j, ih]

private abbrev Circular := AddCircle (1 : ℚ)

private def basePoint (i : ℕ) : Circular := (1 / ((3^(i+1) : ℕ) : ℚ) : ℚ)

private theorem point_order (i : ℕ) : addOrderOf (basePoint i) = 3^(i+1) :=
  AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (by positivity)

private theorem point_step (i : ℕ) : 3 • basePoint (i+1) = basePoint i := by
  unfold basePoint
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ (3 : ℕ) (i+1), Nat.cast_mul]
  push_cast
  field_simp

private theorem point_promote {i j : ℕ} (h : i ≤ j) :
    (3^(j-i) : ℕ) • basePoint j = basePoint i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [show j+1-i = j-i+1 by omega, pow_succ' (3 : ℕ) (j-i), mul_nsmul, point_step j, ih]

private theorem pow_zeta_card (i k : ℕ) : (zeta i^k)^(3^(i+1)) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (zeta_primitive i).pow_eq_one, one_pow]

private noncomputable def centerAt (i k : ℕ) : Center :=
  ⟨incl i (scalarStage i (zeta i^k) (pow_zeta_card i k)),
    incl_center.mpr (scalarStage_center i _ _)⟩

private theorem centerAt_zero (i : ℕ) : centerAt i 0 = 1 := by
  apply Subtype.ext
  have h : scalarStage i (zeta i^0) (pow_zeta_card i 0) = 1 := by
    apply Subtype.ext
    simp [scalarStage]
  change incl i _ = _
  rw [h, map_one]
  rfl

private theorem centerAt_add (i k l : ℕ) :
    centerAt i (k+l) = centerAt i k * centerAt i l := by
  apply Subtype.ext
  change incl i (scalarStage i (zeta i^(k+l)) _) =
    incl i (scalarStage i (zeta i^k) _) * incl i (scalarStage i (zeta i^l) _)
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.scalar (Index i) (zeta i^(k+l)) =
    Matrix.scalar (Index i) (zeta i^k) * Matrix.scalar (Index i) (zeta i^l)
  rw [pow_add, map_mul]

private theorem centerAt_same (i k l : ℕ) :
    centerAt i k = centerAt i l ↔ k • basePoint i = l • basePoint i := by
  have he : centerAt i k = centerAt i l ↔ zeta i^k = zeta i^l := by
    constructor
    · intro h
      have hh := incl_inj i (congrArg Subtype.val h)
      have hh' := congrArg (fun a : Stage i => a.val (distinguished i) (distinguished i)) hh
      simpa [scalarStage, Matrix.scalar_apply] using hh'
    · intro h
      apply Subtype.ext
      apply congrArg (incl i)
      apply Subtype.ext
      exact congrArg (Matrix.scalar (Index i)) h
  have hfin : IsOfFinOrder (zeta i) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, (zeta_primitive i).pow_eq_one⟩
  rw [he, hfin.pow_eq_pow_iff_modEq, nsmul_eq_nsmul_iff_modEq, ← (zeta_primitive i).eq_orderOf,
    point_order]

private theorem centerAt_promote {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    centerAt i k = centerAt j (3^(j-i)*k) := by
  obtain ⟨h', he⟩ := step_scalar i j h (zeta i^k) (pow_zeta_card i k)
  apply Subtype.ext
  change incl i (scalarStage i (zeta i^k) _) = incl j (scalarStage j (zeta j^(3^(j-i)*k)) _)
  rw [← incl_commute h, he]
  congr 1
  apply Subtype.ext
  simp [scalarStage, pow_mul, zeta_promote h]

private theorem point_match (i j k l : ℕ) :
    centerAt i k = centerAt j l ↔ k • basePoint i = l • basePoint j := by
  let n := max i j
  have hi : i ≤ n := le_max_left _ _
  have hj : j ≤ n := le_max_right _ _
  rw [centerAt_promote hi, centerAt_promote hj, centerAt_same]
  rw [show (3^(n-i)*k : ℕ) • basePoint n = k • basePoint i by
      rw [mul_nsmul, point_promote hi],
    show (3^(n-j)*l : ℕ) • basePoint n = l • basePoint j by
      rw [mul_nsmul, point_promote hj]]

private abbrev P := Multiplicative (OMA.S_mo_317678.pruefer 3)

private theorem repr_exists (u : P) : ∃ i k : ℕ, u.toAdd.val = k • basePoint i := by
  obtain ⟨i, hi⟩ := u.toAdd.property
  have hkill : (3^(i+1) : ℕ) • u.toAdd.val = 0 := by
    rw [pow_succ (3 : ℕ) i, mul_nsmul, hi, smul_zero]
  obtain ⟨k, _, hk⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (by positivity)).mp hkill
  refine ⟨i, k, hk.symm.trans ?_⟩
  simpa [basePoint] using (AddCircle.natCast_div_mul_eq_nsmul (1 : ℚ) (↑(3^(i+1) : ℕ) : ℚ) 1 k)

private noncomputable def toCenter (u : P) : Center :=
  centerAt (repr_exists u).choose (repr_exists u).choose_spec.choose

private theorem toCenter_repr (u : P) {i k : ℕ} (h : u.toAdd.val = k • basePoint i) :
    toCenter u = centerAt i k :=
  (point_match _ _ _ _).mpr ((repr_exists u).choose_spec.choose_spec.symm.trans h)

private noncomputable def centerHom : P →* Center where
  toFun := toCenter
  map_one' := (toCenter_repr 1 (i := 0) (k := 0) (by simp)).trans (centerAt_zero 0)
  map_mul' x y := by
    obtain ⟨i, k, hx⟩ := repr_exists x
    obtain ⟨j, l, hy⟩ := repr_exists y
    let n := max i j
    have hi : i ≤ n := le_max_left _ _
    have hj : j ≤ n := le_max_right _ _
    have hx' : x.toAdd.val = (3^(n-i)*k : ℕ) • basePoint n := by
      rw [mul_nsmul, point_promote hi]
      exact hx
    have hy' : y.toAdd.val = (3^(n-j)*l : ℕ) • basePoint n := by
      rw [mul_nsmul, point_promote hj]
      exact hy
    have hz : (x*y).toAdd.val = (3^(n-i)*k + 3^(n-j)*l : ℕ) • basePoint n := by
      change x.toAdd.val + y.toAdd.val = _
      rw [hx', hy', add_nsmul]
    rw [toCenter_repr _ hz, toCenter_repr _ hx', toCenter_repr _ hy', centerAt_add]

private theorem centerHom_inj : Function.Injective centerHom := by
  intro x y h
  obtain ⟨i,k,hx⟩ := repr_exists x
  obtain ⟨j,l,hy⟩ := repr_exists y
  change toCenter x = toCenter y at h
  rw [toCenter_repr _ hx, toCenter_repr _ hy] at h
  exact Subtype.ext (hx.trans (((point_match _ _ _ _).mp h).trans hy.symm))

private theorem centerHom_surj : Function.Surjective centerHom := by
  intro x
  obtain ⟨i, a, ha⟩ := DirectLimit.exists_eq_mk stepTo x.val
  change x.val = incl i a at ha
  have hc : a ∈ Subgroup.center (Stage i) := incl_center.mp (ha ▸ x.prop)
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [indexCard] at hr
  have : NeZero (3^(i+1)) := ⟨by positivity⟩
  obtain ⟨k, _, hk⟩ := (zeta_primitive i).eq_pow_of_pow_eq_one hr
  let u : P := Multiplicative.ofAdd
    ⟨k • basePoint i, ⟨i+1, by
      rw [← mul_nsmul, Nat.mul_comm k, mul_nsmul, ← point_order, addOrderOf_nsmul_eq_zero, smul_zero]⟩⟩
  refine ⟨u, ?_⟩
  change toCenter u = x
  rw [toCenter_repr u (i := i) (k := k) rfl]
  apply Subtype.ext
  change incl i _ = _
  rw [ha]
  congr 1
  apply Subtype.ext
  simpa [scalarStage, hk] using he

private noncomputable def centerEquiv : Center ≃* P :=
  (MulEquiv.ofBijective centerHom ⟨centerHom_inj, centerHom_surj⟩).symm

private noncomputable def stageMap (f : Field2 →+* Field2) (i : ℕ) : Stage i →* Stage i :=
  Matrix.SpecialLinearGroup.map f

private theorem next_fieldMap (f : Field2 →+* Field2) (i : ℕ) (a : Stage i) :
    stageMap f (i+1) (next i a) = next i (stageMap f i a) := by
  apply Subtype.ext
  ext ⟨j, b⟩ ⟨k, c⟩
  change f (Matrix.blockDiagonal (fun _ : Fin 3 => a.val) (j,b) (k,c)) =
    Matrix.blockDiagonal (fun _ : Fin 3 => f.mapMatrix a.val) (j,b) (k,c)
  by_cases h : b = c <;> simp [Matrix.blockDiagonal, h]

private theorem step_fieldMap (f : Field2 →+* Field2) (i j : ℕ) (h : i ≤ j) (a : Stage i) :
    stageMap f j (stepTo i j h a) = stepTo i j h (stageMap f i a) := by
  induction j, h using Nat.le_induction with
  | base => rw [stepSelf, stepSelf]
  | succ j h ih => rw [stepSucc h, stepSucc h, next_fieldMap, ih]

private theorem field_compat (f : Field2 →+* Field2) (i j : ℕ) (h : i ≤ j) (a : Stage i) :
    ((incl i).comp (stageMap f i)) a = ((incl j).comp (stageMap f j)) (stepTo i j h a) := by
  dsimp only [MonoidHom.comp_apply]
  rw [step_fieldMap, incl_commute]

private noncomputable def fieldMap (f : Field2 →+* Field2) : Limit →* Limit where
  toFun := DirectLimit.lift stepTo (fun i => (incl i).comp (stageMap f i)) (field_compat f)
  map_one' := DirectLimit.lift_one (fun i => (incl i).comp (stageMap f i)) (field_compat f)
  map_mul' := DirectLimit.lift_mul (fun i => (incl i).comp (stageMap f i)) (field_compat f)

private theorem fieldMap_incl (f : Field2 →+* Field2) (i : ℕ) (a : Stage i) :
    fieldMap f (incl i a) = incl i (stageMap f i a) := rfl

private noncomputable def fieldAut (f : Field2 ≃+* Field2) : MulAut Limit where
  toFun := fieldMap f.toRingHom
  invFun := fieldMap f.symm.toRingHom
  map_mul' := map_mul _
  left_inv := by
    intro z
    obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk stepTo z
    change fieldMap f.symm.toRingHom (fieldMap f.toRingHom (incl i a)) = incl i a
    rw [fieldMap_incl, fieldMap_incl]
    congr 1
    apply Subtype.ext
    ext j k
    exact f.symm_apply_apply _
  right_inv := by
    intro z
    obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk stepTo z
    change fieldMap f.toRingHom (fieldMap f.symm.toRingHom (incl i a)) = incl i a
    rw [fieldMap_incl, fieldMap_incl]
    congr 1
    apply Subtype.ext
    ext j k
    exact f.apply_symm_apply _

private theorem fieldAut_scalar (f : Field2 ≃+* Field2) (i : ℕ) (r : Field2)
    (hr : r^(3^(i+1)) = 1) :
    fieldAut f (incl i (scalarStage i r hr)) =
      incl i (scalarStage i (f r) (by rw [← map_pow, hr, map_one])) := by
  change fieldMap f.toRingHom (incl i (scalarStage i r hr)) = _
  rw [fieldMap_incl]
  congr 1
  apply Subtype.ext
  ext j k
  change f (Matrix.scalar (Index i) r j k) = Matrix.scalar (Index i) (f r) j k
  by_cases h : j = k <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, h]

private noncomputable def frob : MulAut Limit := fieldAut (frobeniusEquiv Field2 2)

private theorem frob_power_scalar (m i : ℕ) (r : Field2) (hr : r^(3^(i+1)) = 1) :
    (frob^m) (incl i (scalarStage i r hr)) =
      incl i (scalarStage i (r^(2^m)) (by rw [pow_right_comm, hr, one_pow])) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    unfold frob
    rw [fieldAut_scalar]
    congr 1
    apply Subtype.ext
    change Matrix.scalar (Index i) (frobeniusEquiv Field2 2 (r^(2^m))) =
      Matrix.scalar (Index i) (r^(2^(m+1)))
    rw [frobeniusEquiv_def, ← pow_mul, pow_succ (2 : ℕ) m]

private theorem frob_infinite_on_center (m : ℕ) (hm : 0 < m) :
    ∃ z : Center, (frob^m) z.val ≠ z.val := by
  refine ⟨centerAt m 1, ?_⟩
  intro h
  change (frob^m) (incl m (scalarStage m (zeta m^1) _)) =
      incl m (scalarStage m (zeta m^1) _) at h
  rw [frob_power_scalar] at h
  have he := congrArg
    (fun A : Stage m => A.val (distinguished m) (distinguished m)) (incl_inj m h)
  have he' : zeta m^(2^m) = zeta m^1 := by simpa [scalarStage, Matrix.scalar_apply] using he
  have hlt : 2^m < (3 : ℕ)^(m+1) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
  have hne := (zeta_primitive m).pow_inj hlt (by have := indexLarge m; rw [indexCard] at this; omega) he'
  have hp := Nat.pow_lt_pow_right (a := 2) (by decide) hm
  simp [hne] at hp

end OMA.X_mo_317678

open OMA.S_mo_317678 OMA.X_mo_317678

theorem OMA.solution : type_of% @OMA.S_mo_317678.main := by
  exact ⟨Limit, inferInstance, limit_perfect, ⟨3, by decide, ⟨centerEquiv⟩⟩,
    Or.inl ⟨quotient_infinite, quotient_simple⟩, frob, frob_infinite_on_center⟩
