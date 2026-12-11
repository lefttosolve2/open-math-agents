import OMAStatements.S_mo_315195
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_315195.Proof

open OMA.S_mo_315195

/-! ### Section 1: Basic affine group algebra and action lemmas -/

private lemma affMul_assoc {n : ℕ} (a b c : AffElem n) :
    affMul (affMul a b) c = affMul a (affMul b c) := by
  refine Prod.ext (mul_assoc a.1 b.1 c.1) ?_
  ext i
  simp [affMul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

private lemma affOne_mul {n : ℕ} (a : AffElem n) :
    affMul (affOne n) a = a := by
  refine Prod.ext (one_mul a.1) ?_
  ext i
  simp [affMul, affOne]

private lemma affMul_one {n : ℕ} (a : AffElem n) :
    affMul a (affOne n) = a := by
  refine Prod.ext (mul_one a.1) ?_
  ext i
  simp [affMul, affOne]

private lemma affInv_mul {n : ℕ} (a : AffElem n) :
    affMul (affInv a) a = affOne n := by
  refine Prod.ext (inv_mul_cancel a.1) ?_
  ext i
  simp [affMul, affInv, affOne]

private lemma affMul_inv {n : ℕ} (a : AffElem n) :
    affMul a (affInv a) = affOne n := by
  refine Prod.ext (mul_inv_cancel a.1) ?_
  ext i
  simp [affMul, affInv, affOne, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

private lemma affAct_one {n : ℕ} (x : Fin n → ℝ) :
    affAct (affOne n) x = x := by
  ext i
  simp [affAct, affOne]

private lemma affAct_mul {n : ℕ} (a b : AffElem n) (x : Fin n → ℝ) :
    affAct (affMul a b) x = affAct a (affAct b x) := by
  ext i
  simp [affAct, affMul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc, add_comm, add_left_comm]

private lemma intTrans_zero (n : ℕ) :
    intTrans (0 : Fin n → ℤ) = affOne n := by
  refine Prod.ext rfl ?_
  ext i
  simp [intTrans, affOne]

private lemma intTrans_add {n : ℕ} (u v : Fin n → ℤ) :
    affMul (intTrans u) (intTrans v) = intTrans (u + v) := by
  refine Prod.ext (mul_one _) ?_
  ext i
  simp [affMul, intTrans]

private lemma intTrans_neg {n : ℕ} (v : Fin n → ℤ) :
    affInv (intTrans v) = intTrans (-v) := by
  refine Prod.ext inv_one ?_
  ext i
  simp [affInv, intTrans]

private lemma intTrans_inj {n : ℕ} {u v : Fin n → ℤ} (h : intTrans u = intTrans v) :
    u = v := by
  ext i
  have hi : (u i : ℝ) = (v i : ℝ) := congrFun (congrArg Prod.snd h) i
  exact Int.cast_injective hi

private lemma affMul_left_cancel {n : ℕ} {a b c : AffElem n}
    (h : affMul a b = affMul a c) : b = c := by
  have h1 := congrArg (affMul (affInv a)) h
  simpa [← affMul_assoc, affInv_mul, affOne_mul] using h1

private lemma aff_conj_intTrans {n : ℕ} (g : AffElem n) (v : Fin n → ℤ) :
    affMul (affMul g (intTrans v)) (affInv g) = (1, g.1.val.mulVec (fun i => (v i : ℝ))) := by
  refine Prod.ext ?_ ?_
  · simp [affMul, affInv, intTrans]
  · ext i
    simp [affMul, affInv, intTrans, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

private lemma aff_comm_intTrans {n : ℕ} (g : AffElem n) (v : Fin n → ℤ) :
    affMul (affMul (affMul g (intTrans v)) (affInv g)) (affInv (intTrans v)) =
      (1, (g.1.val - 1).mulVec (fun i => (v i : ℝ))) := by
  rw [aff_conj_intTrans, intTrans_neg]
  refine Prod.ext (mul_one _) ?_
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [affMul, intTrans, sub_eq_add_neg]

private lemma affElem_eq_of_affAct_eq {n : ℕ} {a b : AffElem n}
    (h : ∀ x : Fin n → ℝ, affAct a x = affAct b x) : a = b := by
  have htrans : a.2 = b.2 := by
    have h0 := h 0
    simpa [affAct] using h0
  have hlin : a.1 = b.1 := by
    apply Units.ext
    ext i j
    have hj := congrFun (h (Pi.single j (1 : ℝ))) i
    simp [affAct, htrans, Matrix.mulVec_single] at hj
    exact hj
  exact Prod.ext hlin htrans

private lemma hom_map_one {k m : ℕ} {Γ₀ : BieberbachGroup k} {Γ₁ : BieberbachGroup m}
    {f : Γ₀.carrier → Γ₁.carrier} (hf : IsGroupHom Γ₀ Γ₁ f) :
    (f ⟨affOne k, Γ₀.one_mem⟩).1 = affOne m := by
  have h := hf ⟨affOne k, Γ₀.one_mem⟩ ⟨affOne k, Γ₀.one_mem⟩
  have h1 : (⟨affMul (affOne k) (affOne k), Γ₀.mul_mem Γ₀.one_mem Γ₀.one_mem⟩ : Γ₀.carrier) =
      ⟨affOne k, Γ₀.one_mem⟩ := Subtype.ext (affOne_mul _)
  rw [h1] at h
  have h2 : affMul (f ⟨affOne k, Γ₀.one_mem⟩).1 (affOne m) =
      affMul (f ⟨affOne k, Γ₀.one_mem⟩).1 (f ⟨affOne k, Γ₀.one_mem⟩).1 := by
    rw [affMul_one, ← h]
  exact (affMul_left_cancel h2).symm

private lemma hom_map_inv {k m : ℕ} {Γ₀ : BieberbachGroup k} {Γ₁ : BieberbachGroup m}
    {f : Γ₀.carrier → Γ₁.carrier} (hf : IsGroupHom Γ₀ Γ₁ f) (a : Γ₀.carrier) :
    (f ⟨affInv a.1, Γ₀.inv_mem a.2⟩).1 = affInv (f a).1 := by
  have h := hf a ⟨affInv a.1, Γ₀.inv_mem a.2⟩
  have h1 : (⟨affMul a.1 (affInv a.1), Γ₀.mul_mem a.2 (Γ₀.inv_mem a.2)⟩ : Γ₀.carrier) =
      ⟨affOne k, Γ₀.one_mem⟩ := Subtype.ext (affMul_inv a.1)
  rw [h1, hom_map_one hf] at h
  have h2 : affMul (f a).1 (f ⟨affInv a.1, Γ₀.inv_mem a.2⟩).1 =
      affMul (f a).1 (affInv (f a).1) := by
    rw [← h, affMul_inv]
  exact affMul_left_cancel h2

/-! ### Section 2: Finite holonomy order, lattice preservation, and integer matrix `C` -/

private lemma affPow_mem {n : ℕ} (Γ : BieberbachGroup n) (g : AffElem n) (hg : g ∈ Γ.carrier) :
    ∀ t : ℕ, ∃ x ∈ Γ.carrier, x.1 = g.1 ^ t
  | 0 => ⟨affOne n, Γ.one_mem, rfl⟩
  | t + 1 => by
      rcases affPow_mem Γ g hg t with ⟨x, hx, hxt⟩
      exact ⟨affMul x g, Γ.mul_mem hx hg, by simp [affMul, hxt, pow_succ]⟩

private lemma holonomy_finite_order {n : ℕ} (Γ : BieberbachGroup n)
    (g : AffElem n) (hg : g ∈ Γ.carrier) :
    ∃ d : ℕ, 0 < d ∧ g.1 ^ d = 1 := by
  have : Finite (Set.range (fun x : Γ.carrier => x.1.1)) := Γ.holonomy_finite
  let seq : ℕ → Set.range (fun x : Γ.carrier => x.1.1) := fun t =>
    let hx := affPow_mem Γ g hg t
    ⟨g.1 ^ t, ⟨⟨hx.choose, hx.choose_spec.1⟩, hx.choose_spec.2⟩⟩
  rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨p, q, hpq, hEq⟩
  have hpow : g.1 ^ p = g.1 ^ q := congrArg Subtype.val hEq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · refine ⟨q - p, Nat.sub_pos_of_lt hlt, ?_⟩
    have hsplit : g.1 ^ p * g.1 ^ (q - p) = g.1 ^ p * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hpow]
    exact mul_left_cancel hsplit
  · refine ⟨p - q, Nat.sub_pos_of_lt hgt, ?_⟩
    have hsplit : g.1 ^ q * g.1 ^ (p - q) = g.1 ^ q * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← hpow]
    exact mul_left_cancel hsplit

private lemma matrix_pow_of_sub_one_sq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsq : (A - 1) * (A - 1) = 0) :
    ∀ t : ℕ, A ^ t = 1 + (t : ℝ) • (A - 1)
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ, matrix_pow_of_sub_one_sq_zero A hsq t]
      have hA : A = 1 + (A - 1) := by abel
      calc (1 + (t : ℝ) • (A - 1)) * A
          = (1 + (t : ℝ) • (A - 1)) * (1 + (A - 1)) := by rw [← hA]
        _ = 1 + (t : ℝ) • (A - 1) + (A - 1) + (t : ℝ) • ((A - 1) * (A - 1)) := by
            simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc]
            abel
        _ = 1 + ((t + 1 : ℕ) : ℝ) • (A - 1) := by
            rw [hsq, smul_zero, add_zero]
            push_cast
            rw [add_smul, one_smul]
            abel

private lemma matrix_eq_one_of_pow_and_sq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {d : ℕ} (hd : 0 < d) (hpow : A ^ d = 1)
    (hsq : (A - 1) * (A - 1) = 0) : A = 1 := by
  have h1 : 1 + (d : ℝ) • (A - 1) = 1 := by
    rw [← matrix_pow_of_sub_one_sq_zero A hsq d, hpow]
  have h2 : (d : ℝ) • (A - 1) = 0 := by
    have := congrArg (fun M => M - 1) h1
    simpa using this
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have h3 : A - 1 = 0 := (smul_eq_zero.mp h2).resolve_left hd_ne
  exact sub_eq_zero.mp h3

private lemma preserves_lattice {k m : ℕ} (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f)
    (v : Fin k → ℤ) :
    ∃ w : Fin m → ℤ, (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans w := by
  let hv : Γ₀.carrier := ⟨intTrans v, Γ₀.contains_lattice v⟩
  let h := f hv
  suffices hlin : h.1.1 = 1 by
    exact Γ₁.lattice_exact h.1 h.2 hlin
  apply Units.ext
  rcases holonomy_finite_order Γ₁ h.1 h.2 with ⟨d, hd, hpow⟩
  have hpowM : h.1.1.val ^ d = 1 := by
    have : (h.1.1 ^ d).val = (1 : Matrix.GeneralLinearGroup (Fin m) ℝ).val :=
      congrArg Units.val hpow
    simpa using this
  apply matrix_eq_one_of_pow_and_sq_zero h.1.1.val hd hpowM
  ext i j
  let u : Fin m → ℤ := Pi.single j 1
  rcases hsurj ⟨intTrans u, Γ₁.contains_lattice u⟩ with ⟨x, hx⟩
  -- Form commutator c0 = hv * x * hv⁻¹ * x⁻¹ in Γ₀
  let hv_inv : Γ₀.carrier := ⟨affInv hv.1, Γ₀.inv_mem hv.2⟩
  let x_inv : Γ₀.carrier := ⟨affInv x.1, Γ₀.inv_mem x.2⟩
  let conj_elem : Γ₀.carrier :=
    ⟨affMul (affMul x.1 hv_inv.1) x_inv.1, Γ₀.mul_mem (Γ₀.mul_mem x.2 hv_inv.2) x_inv.2⟩
  have hconj_lin : conj_elem.1.1 = 1 := by
    simp [conj_elem, hv_inv, x_inv, hv, affMul, affInv, intTrans]
  rcases Γ₀.lattice_exact conj_elem.1 conj_elem.2 hconj_lin with ⟨v', hv'⟩
  let c0 : Γ₀.carrier := ⟨affMul hv.1 conj_elem.1, Γ₀.mul_mem hv.2 conj_elem.2⟩
  -- c0 is a pure translation in Γ₀, hence commutes with hv
  have hc0_eq : c0.1 = intTrans (v + v') := by
    simp [c0, hv, hv', intTrans_add]
  have hcomm0 : affMul hv.1 c0.1 = affMul c0.1 hv.1 := by
    rw [hc0_eq]
    simp [hv, intTrans_add, add_comm]
  -- Apply f to hv * c0 = c0 * hv
  have hcomm1 : affMul h.1 (f c0).1 = affMul (f c0).1 h.1 := by
    have lhs := hf hv c0
    have rhs := hf c0 hv
    have heq : (⟨affMul hv.1 c0.1, Γ₀.mul_mem hv.2 c0.2⟩ : Γ₀.carrier) =
        ⟨affMul c0.1 hv.1, Γ₀.mul_mem c0.2 hv.2⟩ := Subtype.ext hcomm0
    rw [heq] at lhs
    rw [← lhs, rhs]
  -- Compute (f c0).1 = (1, (h.1.1.val - 1).mulVec u_R)
  have hfc0 : (f c0).1 = (1, (h.1.1.val - 1).mulVec (fun r => (u r : ℝ))) := by
    have h1 := hf hv conj_elem
    have h2 := hf ⟨affMul x.1 hv_inv.1, Γ₀.mul_mem x.2 hv_inv.2⟩ x_inv
    have h3 := hf x hv_inv
    have hinv_hv : (f hv_inv).1 = affInv h.1 := hom_map_inv hf hv
    have hinv_x : (f x_inv).1 = affInv (f x).1 := hom_map_inv hf x
    have hfc0_raw : (f c0).1 = affMul h.1 (affMul (affMul (f x).1 (affInv h.1)) (affInv (f x).1)) := by
      change (f ⟨affMul hv.1 conj_elem.1, Γ₀.mul_mem hv.2 conj_elem.2⟩).1 = _
      rw [h1, show (f conj_elem).1 = _ from h2, h3, hinv_hv, hinv_x]
    -- Use hx : f x = intTrans u
    rw [hfc0_raw, hx]
    -- Wait: affMul h (affMul (affMul (intTrans u) (affInv h)) (affInv (intTrans u)))
    -- equals affMul (affMul (affMul h (intTrans u)) (affInv h)) (affInv (intTrans u))
    have hassoc : affMul h.1 (affMul (affMul (intTrans u) (affInv h.1)) (affInv (intTrans u))) =
        affMul (affMul (affMul h.1 (intTrans u)) (affInv h.1)) (affInv (intTrans u)) := by
      simp [affMul_assoc]
    rw [hassoc, aff_comm_intTrans]
  -- Extract translation component of h * f c0 = f c0 * h
  rw [hfc0] at hcomm1
  have htrans := congrFun (congrArg Prod.snd hcomm1) i
  simp [affMul] at htrans
  have hzero : ((h.1.1.val - 1) * (h.1.1.val - 1)).mulVec (fun r => (u r : ℝ)) i = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at htrans
    simp only [Pi.sub_apply]
    linarith
  have huR : (fun r => (u r : ℝ)) = Pi.single j (1 : ℝ) := by
    ext r
    by_cases hr : r = j
    · subst hr; simp [u]
    · simp [u, hr]
  rw [huR, Matrix.mulVec_single] at hzero
  simpa using hzero

private lemma intMat_of_hom {k m : ℕ} (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f) :
    ∃ C : Matrix (Fin m) (Fin k) ℤ,
      (∀ v : Fin k → ℤ,
        (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v)) ∧
      (∀ C' : Matrix (Fin m) (Fin k) ℤ,
        (∀ v : Fin k → ℤ,
          (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C'.mulVec v)) →
        C' = C) := by
  let latMap : (Fin k → ℤ) → (Fin m → ℤ) :=
    fun v => (preserves_lattice Γ₀ Γ₁ f hf hsurj v).choose
  have hlat : ∀ v : Fin k → ℤ,
      (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (latMap v) :=
    fun v => (preserves_lattice Γ₀ Γ₁ f hf hsurj v).choose_spec
  have hlat_zero : latMap 0 = 0 := by
    apply intTrans_inj
    have h0 : (⟨intTrans (0 : Fin k → ℤ), Γ₀.contains_lattice 0⟩ : Γ₀.carrier) =
        ⟨affOne k, Γ₀.one_mem⟩ := Subtype.ext (intTrans_zero k)
    rw [← hlat 0, h0, hom_map_one hf, intTrans_zero]
  have hlat_add : ∀ u v : Fin k → ℤ, latMap (u + v) = latMap u + latMap v := by
    intro u v
    apply intTrans_inj
    have h1 := hf ⟨intTrans u, Γ₀.contains_lattice u⟩ ⟨intTrans v, Γ₀.contains_lattice v⟩
    have h2 : (⟨affMul (intTrans u) (intTrans v),
        Γ₀.mul_mem (Γ₀.contains_lattice u) (Γ₀.contains_lattice v)⟩ : Γ₀.carrier) =
        ⟨intTrans (u + v), Γ₀.contains_lattice (u + v)⟩ := Subtype.ext (intTrans_add u v)
    rw [h2, hlat (u + v), hlat u, hlat v, intTrans_add] at h1
    exact h1
  have hlat_neg : ∀ v : Fin k → ℤ, latMap (-v) = -latMap v := by
    intro v
    have h := hlat_add v (-v)
    rw [add_neg_cancel, hlat_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hlat_zsmul : ∀ (a : ℤ) (v : Fin k → ℤ), latMap (a • v) = a • latMap v := by
    intro a v
    induction a using Int.induction_on with
    | zero => simp [hlat_zero]
    | succ n ih =>
        rw [add_smul, one_smul, hlat_add, ih, add_smul, one_smul]
    | pred n ih =>
        rw [sub_eq_add_neg, add_smul, hlat_add, ih, neg_one_smul, hlat_neg,
          add_smul, neg_one_smul]
  have hlat_sum : ∀ (s : Finset (Fin k)) (g : Fin k → Fin k → ℤ),
      latMap (∑ j ∈ s, g j) = ∑ j ∈ s, latMap (g j) := by
    classical
    intro s g
    induction s using Finset.induction with
    | empty => simp [hlat_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hlat_add, ih]
  let C : Matrix (Fin m) (Fin k) ℤ := fun i j => latMap (Pi.single j 1) i
  have hC : ∀ v : Fin k → ℤ, latMap v = C.mulVec v := by
    intro v
    have hv_decomp : v = ∑ j : Fin k, v j • Pi.single j (1 : ℤ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_decomp]
    rw [hlat_sum]
    ext i
    simp only [Finset.sum_apply, hlat_zsmul, Pi.smul_apply, smul_eq_mul]
    simp [C, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨C, fun v => by rw [hlat v, hC v], ?_⟩
  intro C' hC'
  ext i j
  have h1 := hC' (Pi.single j 1)
  rw [hlat (Pi.single j 1), hC (Pi.single j 1)] at h1
  have h2 := congrFun (intTrans_inj h1) i
  simpa [Matrix.mulVec_single] using h2.symm

private lemma linMapOfIntMat_int {k m : ℕ} (C : Matrix (Fin m) (Fin k) ℤ) (v : Fin k → ℤ) :
    linMapOfIntMat C (fun j => (v j : ℝ)) = fun i => ((C.mulVec v) i : ℝ) := by
  ext i
  simp [linMapOfIntMat, Matrix.mulVec, dotProduct]

private lemma linMapOfIntMat_intertwine {k m : ℕ}
    (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f)
    (C : Matrix (Fin m) (Fin k) ℤ)
    (hC : ∀ v : Fin k → ℤ, (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v))
    (g : Γ₀.carrier) (x : Fin k → ℝ) :
    linMapOfIntMat C (g.1.1.val.mulVec x) =
      (f g).1.1.val.mulVec (linMapOfIntMat C x) := by
  have hbasis : ∀ j : Fin k,
      linMapOfIntMat C (g.1.1.val.mulVec (Pi.single j (1 : ℝ))) =
        (f g).1.1.val.mulVec (linMapOfIntMat C (Pi.single j (1 : ℝ))) := by
    intro j
    let v : Fin k → ℤ := Pi.single j 1
    have hvR : (fun r => (v r : ℝ)) = Pi.single j (1 : ℝ) := by
      ext r
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr]
    let g_inv : Γ₀.carrier := ⟨affInv g.1, Γ₀.inv_mem g.2⟩
    let hv : Γ₀.carrier := ⟨intTrans v, Γ₀.contains_lattice v⟩
    let conj : Γ₀.carrier :=
      ⟨affMul (affMul g.1 hv.1) g_inv.1, Γ₀.mul_mem (Γ₀.mul_mem g.2 hv.2) g_inv.2⟩
    have hconj_eq : conj.1 = (1, g.1.1.val.mulVec (fun r => (v r : ℝ))) :=
      aff_conj_intTrans g.1 v
    have hconj_lin : conj.1.1 = 1 := congrArg Prod.fst hconj_eq
    rcases Γ₀.lattice_exact conj.1 conj.2 hconj_lin with ⟨v', hv'⟩
    have hv'R : (fun r => (v' r : ℝ)) = g.1.1.val.mulVec (fun r => (v r : ℝ)) := by
      have := congrArg Prod.snd (hv'.symm.trans hconj_eq)
      simpa [intTrans] using this
    -- Compute (f conj).1 two ways
    have hfc1 : (f conj).1 = intTrans (C.mulVec v') := by
      have hsub : conj = ⟨intTrans v', Γ₀.contains_lattice v'⟩ := Subtype.ext hv'
      rw [hsub, hC v']
    have hfc2 : (f conj).1 = (1, (f g).1.1.val.mulVec (fun i => ((C.mulVec v) i : ℝ))) := by
      have h1 := hf ⟨affMul g.1 hv.1, Γ₀.mul_mem g.2 hv.2⟩ g_inv
      have h2 := hf g hv
      have h3 := hom_map_inv hf g
      change (f ⟨affMul (affMul g.1 hv.1) g_inv.1, _⟩).1 = _
      rw [h1, h2, h3, hC v, aff_conj_intTrans]
    have htrans := congrArg Prod.snd (hfc1.symm.trans hfc2)
    rw [← hvR, ← hv'R, linMapOfIntMat_int, linMapOfIntMat_int]
    simpa [intTrans] using htrans
  have hx_decomp : x = ∑ j : Fin k, x j • Pi.single j (1 : ℝ) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx_decomp]
  conv_rhs => rw [hx_decomp]
  simp only [linMapOfIntMat, Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  exact hbasis j

/-! ### Section 3: Surjectivity of `T` and `m ≤ k` -/

private lemma holonomy_decomp {k : ℕ} (Γ₀ : BieberbachGroup k)
    (sec : Set.range (fun g : Γ₀.carrier => g.1.1) → Γ₀.carrier)
    (hsec : ∀ h, (sec h).1.1 = h.1) (g : Γ₀.carrier) :
    ∃ (h : Set.range (fun g : Γ₀.carrier => g.1.1)) (v : Fin k → ℤ),
      g.1 = affMul (sec h).1 (intTrans v) := by
  let h : Set.range (fun g : Γ₀.carrier => g.1.1) := ⟨g.1.1, ⟨g, rfl⟩⟩
  let q : Γ₀.carrier := ⟨affMul (affInv (sec h).1) g.1, Γ₀.mul_mem (Γ₀.inv_mem (sec h).2) g.2⟩
  have hqlin : q.1.1 = 1 := by
    simp [q, affMul, affInv, hsec h, h]
  rcases Γ₀.lattice_exact q.1 q.2 hqlin with ⟨v, hv⟩
  refine ⟨h, v, ?_⟩
  have h1 : affMul (sec h).1 q.1 = g.1 := by
    simp [q, ← affMul_assoc, affMul_inv, affOne_mul]
  rw [← h1, hv]

private lemma linMapOfIntMat_surjective {k m : ℕ}
    (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f)
    (C : Matrix (Fin m) (Fin k) ℤ)
    (hC : ∀ v : Fin k → ℤ, (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v)) :
    Function.Surjective (linMapOfIntMat C) := by
  let H₀ := Set.range (fun g : Γ₀.carrier => g.1.1)
  have : Finite H₀ := Γ₀.holonomy_finite
  let sec : H₀ → Γ₀.carrier := fun h => h.2.choose
  have hsec : ∀ h : H₀, (sec h).1.1 = h.1 := fun h => h.2.choose_spec
  have hbasis_hit : ∀ j : Fin m, ∃ x : Fin k → ℝ,
      linMapOfIntMat C x = Pi.single j (1 : ℝ) := by
    intro j
    let u : ℕ → Fin m → ℤ := fun t => (t : ℤ) • Pi.single j 1
    have hpre : ∀ t : ℕ, ∃ (h : H₀) (v : Fin k → ℤ),
        intTrans (u t) = affMul (f (sec h)).1 (intTrans (C.mulVec v)) := by
      intro t
      rcases hsurj ⟨intTrans (u t), Γ₁.contains_lattice (u t)⟩ with ⟨g, hg⟩
      rcases holonomy_decomp Γ₀ sec hsec g with ⟨h, v, hgv⟩
      refine ⟨h, v, ?_⟩
      have hfg := hf (sec h) ⟨intTrans v, Γ₀.contains_lattice v⟩
      have hsub : (⟨affMul (sec h).1 (intTrans v),
          Γ₀.mul_mem (sec h).2 (Γ₀.contains_lattice v)⟩ : Γ₀.carrier) = g :=
        Subtype.ext hgv.symm
      rw [hsub, hg] at hfg
      exact hfg.trans (by rw [hC v])
    let hseq : ℕ → H₀ := fun t => (hpre t).choose
    let vseq : ℕ → Fin k → ℤ := fun t => (hpre t).choose_spec.choose
    have hvseq : ∀ t : ℕ,
        intTrans (u t) = affMul (f (sec (hseq t))).1 (intTrans (C.mulVec (vseq t))) :=
      fun t => (hpre t).choose_spec.choose_spec
    rcases Finite.exists_ne_map_eq_of_infinite hseq with ⟨p, q, hpq, hheq⟩
    have hdiff : ∀ a b : ℕ, a < b → hseq a = hseq b →
        ∃ x : Fin k → ℝ, linMapOfIntMat C x = Pi.single j (1 : ℝ) := by
      intro a b hab hEq
      have ha := hvseq a
      have hb := hvseq b
      rw [hEq] at ha
      let s := (f (sec (hseq b))).1
      have h1 : affMul (affInv (intTrans (u a))) (intTrans (u b)) =
          affMul (affInv (intTrans (C.mulVec (vseq a)))) (intTrans (C.mulVec (vseq b))) := by
        calc affMul (affInv (intTrans (u a))) (intTrans (u b))
            = affMul (affInv (affMul s (intTrans (C.mulVec (vseq a)))))
                (affMul s (intTrans (C.mulVec (vseq b)))) := by rw [ha, hb]
          _ = affMul (affInv (intTrans (C.mulVec (vseq a))))
                (affMul (affInv s) (affMul s (intTrans (C.mulVec (vseq b))))) := by
              have hinv_mul : ∀ x y : AffElem m,
                  affInv (affMul x y) = affMul (affInv y) (affInv x) := by
                intro x y
                apply affMul_left_cancel (a := affMul x y)
                rw [affMul_inv, affMul_assoc, ← affMul_assoc y, affMul_inv, affOne_mul, affMul_inv]
              rw [hinv_mul, affMul_assoc]
          _ = affMul (affInv (intTrans (C.mulVec (vseq a)))) (intTrans (C.mulVec (vseq b))) := by
              rw [← affMul_assoc (affInv s), affInv_mul, affOne_mul]
      rw [intTrans_neg, intTrans_neg, intTrans_add, intTrans_add] at h1
      have h2 : -u a + u b = -C.mulVec (vseq a) + C.mulVec (vseq b) := intTrans_inj h1
      have h3 : ((b - a : ℕ) : ℤ) • Pi.single j (1 : ℤ) = C.mulVec (vseq b - vseq a) := by
        have hsub : -u a + u b = ((b - a : ℕ) : ℤ) • Pi.single j (1 : ℤ) := by
          ext r
          simp only [u, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          rw [Nat.cast_sub (le_of_lt hab)]
          ring
        rw [← hsub, h2, Matrix.mulVec_sub]
        abel
      have hd_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
      let x : Fin k → ℝ := (((b - a : ℕ) : ℝ)⁻¹) • (fun r => ((vseq b - vseq a) r : ℝ))
      refine ⟨x, ?_⟩
      simp only [x, linMapOfIntMat, Matrix.mulVec_smul]
      change (((b - a : ℕ) : ℝ)⁻¹) • linMapOfIntMat C (fun r => ((vseq b - vseq a) r : ℝ)) = _
      rw [linMapOfIntMat_int, ← h3]
      ext r
      by_cases hr : r = j
      · subst hr
        simp [ne_of_gt hd_pos]
      · simp [hr]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hdiff p q hlt hheq
    · exact hdiff q p hgt hheq.symm
  intro y
  let pre : Fin m → Fin k → ℝ := fun j => (hbasis_hit j).choose
  have hpre : ∀ j, linMapOfIntMat C (pre j) = Pi.single j (1 : ℝ) :=
    fun j => (hbasis_hit j).choose_spec
  refine ⟨∑ j : Fin m, y j • pre j, ?_⟩
  simp only [linMapOfIntMat, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hsum : (∑ j : Fin m, y j • (C.map (Int.cast : ℤ → ℝ)).mulVec (pre j)) =
      ∑ j : Fin m, y j • Pi.single j (1 : ℝ) :=
    Finset.sum_congr rfl (fun j _ => by rw [show (C.map (Int.cast : ℤ → ℝ)).mulVec (pre j) =
      linMapOfIntMat C (pre j) from rfl, hpre j])
  rw [hsum]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma dim_le_of_surjective {k m : ℕ} (C : Matrix (Fin m) (Fin k) ℤ)
    (hsurj : Function.Surjective (linMapOfIntMat C)) : m ≤ k := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' (C.map (Int.cast : ℤ → ℝ))
  have hLsurj : Function.Surjective L := hsurj
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hLsurj
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin k → ℝ) :=
    LinearMap.finrank_range_le L
  rw [hrange, finrank_top] at hle
  simpa [Module.finrank_fin_fun] using hle

/-! ### Section 4: Cohomology averaging (`H^1(H_0, R^m) = 0`) and affine descent -/

private lemma exists_equivariant_shift {k m : ℕ}
    (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f)
    (C : Matrix (Fin m) (Fin k) ℤ)
    (hC : ∀ v : Fin k → ℤ, (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v)) :
    ∃ d : Fin m → ℝ, ∀ (g : Γ₀.carrier) (x : Fin k → ℝ),
      linMapOfIntMat C (affAct g.1 x) + d =
        affAct (f g).1 (linMapOfIntMat C x + d) := by
  let H₀ := Set.range (fun g : Γ₀.carrier => g.1.1)
  have : Finite H₀ := Γ₀.holonomy_finite
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let sec : H₀ → Γ₀.carrier := fun h => h.2.choose
  have hsec : ∀ h : H₀, (sec h).1.1 = h.1 := fun h => h.2.choose_spec
  let coc : Γ₀.carrier → Fin m → ℝ := fun g => (f g).1.2 - linMapOfIntMat C g.1.2
  have hcoc_eq : ∀ g₁ g₂ : Γ₀.carrier, g₁.1.1 = g₂.1.1 → coc g₁ = coc g₂ := by
    intro g₁ g₂ hlin
    let q : Γ₀.carrier := ⟨affMul (affInv g₁.1) g₂.1, Γ₀.mul_mem (Γ₀.inv_mem g₁.2) g₂.2⟩
    have hqlin : q.1.1 = 1 := by simp [q, affMul, affInv, hlin]
    rcases Γ₀.lattice_exact q.1 q.2 hqlin with ⟨v, hv⟩
    have hg₂ : g₂ = ⟨affMul g₁.1 (intTrans v), Γ₀.mul_mem g₁.2 (Γ₀.contains_lattice v)⟩ := by
      apply Subtype.ext
      have : affMul g₁.1 q.1 = g₂.1 := by simp [q, ← affMul_assoc, affMul_inv, affOne_mul]
      rw [← this, hv]
    have hfg₂ : (f g₂).1 = affMul (f g₁).1 (intTrans (C.mulVec v)) := by
      rw [hg₂, hf g₁ ⟨intTrans v, Γ₀.contains_lattice v⟩, hC v]
    have hg₂_t : g₂.1.2 = g₁.1.2 + g₁.1.1.val.mulVec (fun r => (v r : ℝ)) := by
      rw [hg₂]; rfl
    have hfg₂_t : (f g₂).1.2 = (f g₁).1.2 + (f g₁).1.1.val.mulVec (fun i => ((C.mulVec v) i : ℝ)) := by
      rw [hfg₂]; rfl
    have hinter := linMapOfIntMat_intertwine Γ₀ Γ₁ f hf C hC g₁ (fun r => (v r : ℝ))
    rw [linMapOfIntMat_int] at hinter
    simp only [coc, hfg₂_t, hg₂_t, linMapOfIntMat, Matrix.mulVec_add]
    change (f g₁).1.2 - linMapOfIntMat C g₁.1.2 =
      (f g₁).1.2 + (f g₁).1.1.val.mulVec (fun i => ((C.mulVec v) i : ℝ)) -
        (linMapOfIntMat C g₁.1.2 + linMapOfIntMat C (g₁.1.1.val.mulVec (fun r => (v r : ℝ))))
    rw [hinter]
    abel
  have hcoc_mul : ∀ g₁ g₂ : Γ₀.carrier,
      coc ⟨affMul g₁.1 g₂.1, Γ₀.mul_mem g₁.2 g₂.2⟩ =
        coc g₁ + (f g₁).1.1.val.mulVec (coc g₂) := by
    intro g₁ g₂
    have hfg := hf g₁ g₂
    have hinter := linMapOfIntMat_intertwine Γ₀ Γ₁ f hf C hC g₁ g₂.1.2
    simp only [coc]
    rw [hfg]
    simp only [affMul, linMapOfIntMat, Matrix.mulVec_add, Matrix.mulVec_sub]
    change (f g₁).1.2 + (f g₁).1.1.val.mulVec (f g₂).1.2 -
        (linMapOfIntMat C g₁.1.2 + linMapOfIntMat C (g₁.1.1.val.mulVec g₂.1.2)) =
      (f g₁).1.2 - linMapOfIntMat C g₁.1.2 +
        ((f g₁).1.1.val.mulVec (f g₂).1.2 - (f g₁).1.1.val.mulVec (linMapOfIntMat C g₂.1.2))
    rw [hinter]
    abel
  have hcard_pos : (0 : ℝ) < (Fintype.card H₀ : ℝ) := by
    have hne : Nonempty H₀ := ⟨⟨1, ⟨⟨affOne k, Γ₀.one_mem⟩, rfl⟩⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let d : Fin m → ℝ := ((Fintype.card H₀ : ℝ)⁻¹) • ∑ h : H₀, coc (sec h)
  refine ⟨d, fun g x => ?_⟩
  have hmul_mem : ∀ h : H₀, g.1.1 * h.1 ∈ H₀ := by
    intro h
    exact ⟨⟨affMul g.1 (sec h).1, Γ₀.mul_mem g.2 (sec h).2⟩, by simp [affMul, hsec h]⟩
  have hinv_mem : ∀ h : H₀, g.1.1⁻¹ * h.1 ∈ H₀ := by
    intro h
    exact ⟨⟨affMul (affInv g.1) (sec h).1, Γ₀.mul_mem (Γ₀.inv_mem g.2) (sec h).2⟩,
      by simp [affMul, affInv, hsec h]⟩
  let e : H₀ ≃ H₀ :=
    { toFun := fun h => ⟨g.1.1 * h.1, hmul_mem h⟩
      invFun := fun h => ⟨g.1.1⁻¹ * h.1, hinv_mem h⟩
      left_inv := fun h => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }
  have hsum_shift : (∑ h : H₀, coc (sec (e h))) = ∑ h : H₀, coc (sec h) :=
    Equiv.sum_comp e (fun h => coc (sec h))
  have hcoc_step : ∀ h : H₀,
      (f g).1.1.val.mulVec (coc (sec h)) = coc (sec (e h)) - coc g := by
    intro h
    have hlin : (sec (e h)).1.1 = (affMul g.1 (sec h).1).1 := by
      rw [hsec (e h)]
      simp [e, affMul, hsec h]
    have heq := hcoc_eq (sec (e h)) ⟨affMul g.1 (sec h).1, Γ₀.mul_mem g.2 (sec h).2⟩ hlin
    rw [heq, hcoc_mul g (sec h)]
    abel
  have hshift : (f g).1.1.val.mulVec d = d - coc g := by
    simp only [d, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have h1 : (∑ h : H₀, (f g).1.1.val.mulVec (coc (sec h))) =
        ∑ h : H₀, (coc (sec (e h)) - coc g) :=
      Finset.sum_congr rfl (fun h _ => hcoc_step h)
    rw [h1, Finset.sum_sub_distrib, hsum_shift, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hcard_pos),
      one_smul]
  have hinter := linMapOfIntMat_intertwine Γ₀ Γ₁ f hf C hC g x
  simp only [affAct, linMapOfIntMat, Matrix.mulVec_add]
  change linMapOfIntMat C (g.1.1.val.mulVec x) + linMapOfIntMat C g.1.2 + d =
    (f g).1.1.val.mulVec (linMapOfIntMat C x) + (f g).1.1.val.mulVec d + (f g).1.2
  rw [hinter, hshift]
  simp only [coc]
  abel

private lemma generalized_bieberbach {k m : ℕ}
    (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f) :
    ∃ C : Matrix (Fin m) (Fin k) ℤ,
      (∀ v : Fin k → ℤ,
        (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C.mulVec v)) ∧
      (∀ C' : Matrix (Fin m) (Fin k) ℤ,
        (∀ v : Fin k → ℤ,
          (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans (C'.mulVec v)) →
        C' = C) ∧
      (∀ (g : Γ₀.carrier) (x : Fin k → ℝ),
        linMapOfIntMat C (g.1.1.val.mulVec x) =
          (f g).1.1.val.mulVec (linMapOfIntMat C x)) ∧
      Function.Surjective (linMapOfIntMat C) ∧
      m ≤ k ∧
      ∃ (d : Fin m → ℝ) (Stilde : Torus k → Torus m)
        (Shat : FlatManifold Γ₀ → FlatManifold Γ₁),
        (∀ (g : Γ₀.carrier) (x : Fin k → ℝ),
          linMapOfIntMat C (affAct g.1 x) + d =
            affAct (f g).1 (linMapOfIntMat C x + d)) ∧
        Function.Surjective (fun x : Fin k → ℝ => linMapOfIntMat C x + d) ∧
        Function.Surjective Stilde ∧
        Function.Surjective Shat ∧
        (∀ x : Fin k → ℝ,
          Stilde (torusProj k x) = torusProj m (linMapOfIntMat C x + d)) ∧
        (∀ t : Torus k,
          Shat (coverProj Γ₀ t) = coverProj Γ₁ (Stilde t)) := by
  rcases intMat_of_hom Γ₀ Γ₁ f hf hsurj with ⟨C, hC, hC_uniq⟩
  have hinter := linMapOfIntMat_intertwine Γ₀ Γ₁ f hf C hC
  have hTsurj := linMapOfIntMat_surjective Γ₀ Γ₁ f hf hsurj C hC
  have hdim := dim_le_of_surjective C hTsurj
  rcases exists_equivariant_shift Γ₀ Γ₁ f hf C hC with ⟨d, hd⟩
  let S : (Fin k → ℝ) → (Fin m → ℝ) := fun x => linMapOfIntMat C x + d
  have hS_surj : Function.Surjective S := by
    intro y
    rcases hTsurj (y - d) with ⟨x, hx⟩
    exact ⟨x, by simp [S, hx]⟩
  let Stilde : Torus k → Torus m :=
    Quot.lift (fun x => torusProj m (S x)) (by
      intro x y ⟨v, hv⟩
      apply Quot.sound
      refine ⟨C.mulVec v, ?_⟩
      have h1 := hd ⟨intTrans v, Γ₀.contains_lattice v⟩ x
      rw [hv, hC v] at h1
      exact h1.symm)
  let Shat : FlatManifold Γ₀ → FlatManifold Γ₁ :=
    Quot.lift (fun x => flatProj Γ₁ (S x)) (by
      intro x y ⟨g, hg, hgx⟩
      apply Quot.sound
      refine ⟨(f ⟨g, hg⟩).1, (f ⟨g, hg⟩).2, ?_⟩
      have h1 := hd ⟨g, hg⟩ x
      rw [hgx] at h1
      exact h1.symm)
  have hStilde_surj : Function.Surjective Stilde := by
    intro t
    refine Quot.inductionOn t (fun y => ?_)
    rcases hS_surj y with ⟨x, hx⟩
    exact ⟨torusProj k x, by change torusProj m (S x) = torusProj m y; rw [hx]⟩
  have hShat_surj : Function.Surjective Shat := by
    intro q
    refine Quot.inductionOn q (fun y => ?_)
    rcases hS_surj y with ⟨x, hx⟩
    exact ⟨flatProj Γ₀ x, by change flatProj Γ₁ (S x) = flatProj Γ₁ y; rw [hx]⟩
  have hcomm_cover : ∀ t : Torus k, Shat (coverProj Γ₀ t) = coverProj Γ₁ (Stilde t) := by
    intro t
    refine Quot.inductionOn t (fun x => rfl)
  exact ⟨C, hC, hC_uniq, hinter, hTsurj, hdim,
    d, Stilde, Shat, hd, hS_surj, hStilde_surj, hShat_surj, fun _ => rfl, hcomm_cover⟩

/-! ### Section 5: Characterization of `k = m` and Bieberbach's second theorem -/

private lemma injective_of_same_dim {k : ℕ}
    (Γ₀ Γ₁ : BieberbachGroup k) (f : Γ₀.carrier → Γ₁.carrier)
    (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f) :
    Function.Injective f := by
  rcases generalized_bieberbach Γ₀ Γ₁ f hf hsurj with
    ⟨C, hC, _, hinter, hTsurj, _, _⟩
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' (C.map (Int.cast : ℤ → ℝ))
  have hLinj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hTsurj
  intro a b hab
  let q : Γ₀.carrier := ⟨affMul (affInv a.1) b.1, Γ₀.mul_mem (Γ₀.inv_mem a.2) b.2⟩
  have hfq : (f q).1 = affOne k := by
    change (f ⟨affMul (affInv a.1) b.1, Γ₀.mul_mem (Γ₀.inv_mem a.2) b.2⟩).1 = affOne k
    rw [hf ⟨affInv a.1, Γ₀.inv_mem a.2⟩ b, hom_map_inv hf a, hab, affInv_mul]
  have hqlin : q.1.1 = 1 := by
    apply Units.ext
    ext i j
    have h1 := hinter q (Pi.single j (1 : ℝ))
    rw [hfq] at h1
    have h2 : L (q.1.1.val.mulVec (Pi.single j (1 : ℝ))) = L (Pi.single j (1 : ℝ)) := by
      simpa [L, affOne, linMapOfIntMat] using h1
    have h3 := congrFun (hLinj h2) i
    by_cases hij : i = j
    · subst hij; simpa [Matrix.mulVec_single, Matrix.one_apply] using h3
    · simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, hij] using h3
  rcases Γ₀.lattice_exact q.1 q.2 hqlin with ⟨v, hv⟩
  have hfv : intTrans (C.mulVec v) = intTrans (0 : Fin k → ℤ) := by
    have hsub : q = ⟨intTrans v, Γ₀.contains_lattice v⟩ := Subtype.ext hv
    rw [← hC v, ← hsub, hfq, intTrans_zero]
  have hCv : C.mulVec v = 0 := intTrans_inj hfv
  have hv0 : v = 0 := by
    have hLv : L (fun r => (v r : ℝ)) = L 0 := by
      rw [map_zero]
      change linMapOfIntMat C (fun r => (v r : ℝ)) = 0
      rw [linMapOfIntMat_int, hCv]
      ext i; simp
    have hvr := hLinj hLv
    ext r
    have hr : (v r : ℝ) = ((0 : ℤ) : ℝ) := by simpa using congrFun hvr r
    exact Int.cast_injective hr
  have hq1 : q.1 = affOne k := by rw [hv, hv0, intTrans_zero]
  apply Subtype.ext
  have : affMul a.1 q.1 = b.1 := by simp [q, ← affMul_assoc, affMul_inv, affOne_mul]
  rw [← this, hq1, affMul_one]

private lemma dim_eq_iff_bijective {k m : ℕ}
    (Γ₀ : BieberbachGroup k) (Γ₁ : BieberbachGroup m)
    (f : Γ₀.carrier → Γ₁.carrier) (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f) :
    k = m ↔ Function.Bijective f := by
  constructor
  · intro hkm
    subst hkm
    exact ⟨injective_of_same_dim Γ₀ Γ₁ f hf hsurj, hsurj⟩
  · intro hbij
    rcases generalized_bieberbach Γ₀ Γ₁ f hf hsurj with ⟨_, _, _, _, _, hmk, _⟩
    let e := Equiv.ofBijective f hbij
    have hinv_hom : IsGroupHom Γ₁ Γ₀ e.symm := by
      intro x y
      have hsub : e.symm ⟨affMul x.1 y.1, Γ₁.mul_mem x.2 y.2⟩ =
          ⟨affMul (e.symm x).1 (e.symm y).1, Γ₀.mul_mem (e.symm x).2 (e.symm y).2⟩ := by
        apply hbij.1
        have h1 : f (e.symm ⟨affMul x.1 y.1, Γ₁.mul_mem x.2 y.2⟩) =
            ⟨affMul x.1 y.1, Γ₁.mul_mem x.2 y.2⟩ := e.apply_symm_apply _
        apply Subtype.ext
        rw [h1, hf (e.symm x) (e.symm y)]
        have hx : f (e.symm x) = x := e.apply_symm_apply x
        have hy : f (e.symm y) = y := e.apply_symm_apply y
        rw [hx, hy]
      exact congrArg Subtype.val hsub
    rcases generalized_bieberbach Γ₁ Γ₀ e.symm hinv_hom e.symm.surjective with
      ⟨_, _, _, _, _, hkm, _⟩
    exact le_antisymm hkm hmk

private lemma bieberbach_second_theorem {k : ℕ}
    (Γ₀ Γ₁ : BieberbachGroup k) (f : Γ₀.carrier → Γ₁.carrier)
    (hf : IsGroupHom Γ₀ Γ₁ f) (hsurj : Function.Surjective f) :
    ∃ S : AffElem k, ∀ g : Γ₀.carrier,
      (f g).1 = affMul (affMul S g.1) (affInv S) := by
  rcases generalized_bieberbach Γ₀ Γ₁ f hf hsurj with
    ⟨C, _, _, _, hTsurj, _, d, _, _, hd, _⟩
  let M : Matrix (Fin k) (Fin k) ℝ := C.map (Int.cast : ℤ → ℝ)
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' M
  have hbij : Function.Bijective L :=
    ⟨LinearMap.injective_iff_surjective.mpr hTsurj, hTsurj⟩
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective L hbij
  let D : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMD : M * D = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h1 := e.apply_symm_apply (Pi.single j (1 : ℝ))
    have h2 : (M * D).mulVec (Pi.single j (1 : ℝ)) =
        e (e.symm (Pi.single j (1 : ℝ))) := by
      rw [← Matrix.mulVec_mulVec]
      change L (D.mulVec (Pi.single j (1 : ℝ))) = L (e.symm (Pi.single j (1 : ℝ)))
      congr 1
      exact congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' e.symm.toLinearMap))
        (Pi.single j (1 : ℝ))
    rw [h2, h1, Matrix.one_mulVec]
  have hDM : D * M = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h1 := e.symm_apply_apply (Pi.single j (1 : ℝ))
    have h2 : (D * M).mulVec (Pi.single j (1 : ℝ)) =
        e.symm (e (Pi.single j (1 : ℝ))) := by
      rw [← Matrix.mulVec_mulVec]
      change (Matrix.toLin' D) (L (Pi.single j (1 : ℝ))) = _
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [h2, h1, Matrix.one_mulVec]
  let S : AffElem k := (⟨M, D, hMD, hDM⟩, d)
  refine ⟨S, fun g => ?_⟩
  apply affElem_eq_of_affAct_eq
  intro y
  have h1 := hd g (affAct (affInv S) y)
  have hSinv : affAct S (affAct (affInv S) y) = y := by
    rw [← affAct_mul, affMul_inv, affAct_one]
  have hS_def : ∀ x : Fin k → ℝ, linMapOfIntMat C x + d = affAct S x := fun _ => rfl
  rw [hS_def, hS_def, hSinv] at h1
  rw [affAct_mul, affAct_mul]
  exact h1.symm

/-! ### Section 6: Klein bottle counterexample for the unshifted linear map `T` -/

private def kbMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

private lemma kbMat_sq : kbMat * kbMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kbMat, Matrix.mul_apply, Fin.sum_univ_two]

private def kbGL : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  ⟨kbMat, kbMat, kbMat_sq, kbMat_sq⟩

private lemma kbGL_ne_one : kbGL ≠ 1 := by
  intro h
  have h11 : kbMat 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    have := congrArg Units.val h
    exact congrFun (congrFun this 1) 1
  simp [kbMat] at h11
  linarith

private lemma kbGL_mulVec (v : Fin 2 → ℝ) :
    kbGL.val.mulVec v = ![v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [kbGL, kbMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma kbGL_sq : kbGL * kbGL = 1 := Units.ext kbMat_sq
private lemma kbGL_inv : kbGL⁻¹ = kbGL := by
  apply mul_left_cancel (a := kbGL)
  rw [mul_inv_cancel, kbGL_sq]

private def kbCarrier (c : ℝ) : Set (AffElem 2) :=
  { g | (∃ v : Fin 2 → ℤ, g = intTrans v) ∨
        (∃ p q : ℤ, g = (kbGL, ![(p : ℝ) + (1 / 2 : ℝ), (q : ℝ) + c])) }

private lemma int_ne_half (p : ℤ) : (p : ℝ) ≠ (2⁻¹ : ℝ) := by
  intro h
  have h2 : (2 * p : ℤ) = 1 := by
    have : ((2 * p : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective this
  omega

private lemma int_ne_neg_half (p : ℤ) : (p : ℝ) + (2⁻¹ : ℝ) ≠ 0 := by
  intro h
  have h2 : (2 * p : ℤ) = -1 := by
    have : ((2 * p : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective this
  omega

private def kbGroup (c : ℝ) : BieberbachGroup 2 where
  carrier := kbCarrier c
  one_mem := Or.inl ⟨0, (intTrans_zero 2).symm⟩
  mul_mem := by
    intro g h hg hh
    rcases hg with ⟨u, rfl⟩ | ⟨p₁, q₁, rfl⟩
    · rcases hh with ⟨v, rfl⟩ | ⟨p₂, q₂, rfl⟩
      · exact Or.inl ⟨u + v, intTrans_add u v⟩
      · refine Or.inr ⟨u 0 + p₂, u 1 + q₂, ?_⟩
        refine Prod.ext (one_mul kbGL) ?_
        ext i
        fin_cases i <;> simp [affMul, intTrans, Matrix.vecHead, Matrix.vecTail] <;> ring
    · rcases hh with ⟨v, rfl⟩ | ⟨p₂, q₂, rfl⟩
      · refine Or.inr ⟨p₁ + v 0, q₁ - v 1, ?_⟩
        refine Prod.ext (mul_one kbGL) ?_
        ext i
        fin_cases i <;> simp [affMul, intTrans, kbGL_mulVec] <;> ring
      · refine Or.inl ⟨![p₁ + p₂ + 1, q₁ - q₂], ?_⟩
        refine Prod.ext kbGL_sq ?_
        ext i
        fin_cases i <;> simp [affMul, intTrans, kbGL_mulVec] <;> ring
  inv_mem := by
    intro g hg
    rcases hg with ⟨u, rfl⟩ | ⟨p, q, rfl⟩
    · exact Or.inl ⟨-u, intTrans_neg u⟩
    · refine Or.inr ⟨-p - 1, q, ?_⟩
      refine Prod.ext kbGL_inv ?_
      ext i
      fin_cases i
      · simp [affInv, kbGL_inv, kbGL_mulVec]; ring
      · simp [affInv, kbGL_inv, kbGL_mulVec]
  contains_lattice := fun v => Or.inl ⟨v, rfl⟩
  lattice_exact := by
    intro g hg hlin
    rcases hg with ⟨v, hv⟩ | ⟨p, q, hpq⟩
    · exact ⟨v, hv⟩
    · exfalso
      rw [hpq] at hlin
      exact kbGL_ne_one hlin
  holonomy_finite := by
    have hsub : Set.range (fun g : kbCarrier c => g.1.1) ⊆ ({1, kbGL} : Set _) := by
      rintro A ⟨⟨g, hg⟩, rfl⟩
      rcases hg with ⟨v, rfl⟩ | ⟨p, q, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (Set.toFinite ({1, kbGL} : Set _)).subset hsub
  free_action := by
    intro g hg x hfix
    rcases hg with ⟨v, rfl⟩ | ⟨p, q, rfl⟩
    · have hv0 : v = 0 := by
        ext i
        have hi := congrFun hfix i
        simp [affAct, intTrans] at hi
        exact Int.cast_injective hi
      rw [hv0, intTrans_zero]
    · exfalso
      have h0 := congrFun hfix 0
      simp [affAct, kbGL_mulVec] at h0
      exact int_ne_neg_half p h0

private lemma kb_counterexample :
    ∃ (Γ₀ Γ₁ : BieberbachGroup 2) (f : Γ₀.carrier → Γ₁.carrier),
      IsGroupHom Γ₀ Γ₁ f ∧ Function.Bijective f ∧
      (∀ v : Fin 2 → ℤ,
        (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans v) ∧
      ¬ ∃ That : FlatManifold Γ₀ → FlatManifold Γ₁,
          ∀ t : Torus 2, That (coverProj Γ₀ t) = coverProj Γ₁ t := by
  let Γ₀ := kbGroup 0
  let Γ₁ := kbGroup (1 / 2)
  let s : AffElem 2 := (1, ![0, (1 / 4 : ℝ)])
  have hconj_mem : ∀ g ∈ Γ₀.carrier, affMul (affMul s g) (affInv s) ∈ Γ₁.carrier := by
    intro g hg
    rcases hg with ⟨v, rfl⟩ | ⟨p, q, rfl⟩
    · refine Or.inl ⟨v, ?_⟩
      refine Prod.ext (by simp [affMul, affInv, s, intTrans]) ?_
      ext i
      fin_cases i <;> simp [affMul, affInv, s, intTrans, Matrix.vecHead, Matrix.vecTail]
    · refine Or.inr ⟨p, q, ?_⟩
      refine Prod.ext (by simp [affMul, affInv, s]) ?_
      ext i
      fin_cases i
      · simp [affMul, affInv, s, kbGL_mulVec]
      · simp [affMul, affInv, s, kbGL_mulVec]; ring
  have hconj_inv_mem : ∀ g ∈ Γ₁.carrier, affMul (affMul (affInv s) g) s ∈ Γ₀.carrier := by
    intro g hg
    rcases hg with ⟨v, rfl⟩ | ⟨p, q, rfl⟩
    · refine Or.inl ⟨v, ?_⟩
      refine Prod.ext (by simp [affMul, affInv, s, intTrans]) ?_
      ext i
      fin_cases i <;> simp [affMul, affInv, s, intTrans, Matrix.vecHead, Matrix.vecTail]
    · refine Or.inr ⟨p, q, ?_⟩
      refine Prod.ext (by simp [affMul, affInv, s]) ?_
      ext i
      fin_cases i
      · simp [affMul, affInv, s, kbGL_mulVec]
      · simp [affMul, affInv, s, kbGL_mulVec]; ring
  let f : Γ₀.carrier → Γ₁.carrier := fun g => ⟨affMul (affMul s g.1) (affInv s), hconj_mem g.1 g.2⟩
  let finv : Γ₁.carrier → Γ₀.carrier :=
    fun g => ⟨affMul (affMul (affInv s) g.1) s, hconj_inv_mem g.1 g.2⟩
  have hf_hom : IsGroupHom Γ₀ Γ₁ f := by
    intro a b
    simp only [f]
    calc affMul (affMul s (affMul a.1 b.1)) (affInv s)
        = affMul (affMul (affMul s a.1) (affMul (affInv s) s)) (affMul b.1 (affInv s)) := by
          simp [affInv_mul, affMul_one, affMul_assoc]
      _ = affMul (affMul (affMul s a.1) (affInv s)) (affMul (affMul s b.1) (affInv s)) := by
          simp [affMul_assoc]
  have hf_bij : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr ⟨finv, ?_, ?_⟩
    · intro g
      apply Subtype.ext
      dsimp only [f, finv]
      rw [affMul_assoc, affMul_assoc, affInv_mul, affMul_one, ← affMul_assoc, affInv_mul,
        affOne_mul]
    · intro g
      apply Subtype.ext
      dsimp only [f, finv]
      rw [affMul_assoc, affMul_assoc, affMul_inv, affMul_one, ← affMul_assoc, affMul_inv,
        affOne_mul]
  have hf_lat : ∀ v : Fin 2 → ℤ, (f ⟨intTrans v, Γ₀.contains_lattice v⟩).1 = intTrans v := by
    intro v
    refine Prod.ext (by simp [f, affMul, affInv, s, intTrans]) ?_
    ext i
    fin_cases i <;> simp [f, affMul, affInv, s, intTrans, Matrix.vecHead, Matrix.vecTail]
  refine ⟨Γ₀, Γ₁, f, hf_hom, hf_bij, hf_lat, ?_⟩
  rintro ⟨That, hThat⟩
  let x₀ : Fin 2 → ℝ := ![0, 0]
  let x₁ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]
  have hrel0 : FlatRel Γ₀ x₀ x₁ := by
    refine ⟨(kbGL, ![(0 : ℤ) + (1 / 2 : ℝ), (0 : ℤ) + 0]), Or.inr ⟨0, 0, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [affAct, kbGL_mulVec, x₀, x₁]
  have heq0 : coverProj Γ₀ (torusProj 2 x₀) = coverProj Γ₀ (torusProj 2 x₁) :=
    Quot.sound hrel0
  have heq1 : flatProj Γ₁ x₀ = flatProj Γ₁ x₁ := by
    have := congrArg That heq0
    rw [hThat, hThat] at this
    exact this
  let inOrbit : FlatManifold Γ₁ → Prop :=
    Quot.lift (FlatRel Γ₁ x₀) (by
      intro a b ⟨g, hg, hgab⟩
      apply propext
      constructor
      · rintro ⟨h, hh, hhx⟩
        exact ⟨affMul g h, Γ₁.mul_mem hg hh, by rw [affAct_mul, hhx, hgab]⟩
      · rintro ⟨h, hh, hhx⟩
        exact ⟨affMul (affInv g) h, Γ₁.mul_mem (Γ₁.inv_mem hg) hh,
          by rw [affAct_mul, hhx, ← hgab, ← affAct_mul, affInv_mul, affAct_one]⟩)
  have h0_in : inOrbit (flatProj Γ₁ x₀) := ⟨affOne 2, Γ₁.one_mem, affAct_one x₀⟩
  rw [heq1] at h0_in
  rcases h0_in with ⟨g, hg, hgx⟩
  rcases hg with ⟨v, rfl⟩ | ⟨p, q, rfl⟩
  · have h0 := congrFun hgx 0
    simp [affAct, intTrans, x₀, x₁] at h0
    exact int_ne_half (v 0) h0
  · have h1 := congrFun hgx 1
    simp [affAct, kbGL_mulVec, x₀, x₁] at h1
    exact int_ne_neg_half q h1

end OMA.S_mo_315195.Proof

theorem OMA.solution : type_of% @OMA.S_mo_315195.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m Γ₀ Γ₁ f hf hsurj
    exact OMA.S_mo_315195.Proof.generalized_bieberbach Γ₀ Γ₁ f hf hsurj
  · intro k m Γ₀ Γ₁ f hf hsurj
    exact OMA.S_mo_315195.Proof.dim_eq_iff_bijective Γ₀ Γ₁ f hf hsurj
  · intro k Γ₀ Γ₁ f hf hsurj
    exact OMA.S_mo_315195.Proof.bieberbach_second_theorem Γ₀ Γ₁ f hf hsurj
  · exact OMA.S_mo_315195.Proof.kb_counterexample
