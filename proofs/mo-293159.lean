import OMAStatements.S_mo_293159
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Proof_mo_293159

open OMA.S_mo_293159 Real Matrix Finset

lemma angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < angle m i := by
  unfold angle
  positivity

lemma angle_lt_pi_div_two {m : ℕ} (hm : 0 < m) (i : Fin m) : angle m i < π / 2 := by
  unfold angle
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hi : (i.val : ℝ) + 1 / 4 < m := by
    have : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

lemma angle_strictMono (m : ℕ) (hm : 0 < m) : StrictMono (angle m) := by
  intro i j hij
  unfold angle
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  gcongr
  exact Nat.cast_lt.mpr hij

lemma sin_angle_add_pos {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    0 < sin (angle m i + angle m j) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [angle_pos hm i, angle_pos hm j]
  · linarith [angle_lt_pi_div_two hm i, angle_lt_pi_div_two hm j]

lemma sin_two_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) :
    0 < sin (2 * angle m i) := by
  simpa [two_mul] using sin_angle_add_pos hm i i

lemma sin_angle_sub_ne_zero {m : ℕ} (hm : 0 < m) {i j : Fin m} (hij : i ≠ j) :
    sin (angle m i - angle m j) ≠ 0 := by
  have hi0 := angle_pos hm i
  have hj0 := angle_pos hm j
  have hi1 := angle_lt_pi_div_two hm i
  have hj1 := angle_lt_pi_div_two hm j
  rcases lt_or_gt_of_ne hij with h | h
  · have hlt := angle_strictMono m hm h
    have hneg : 0 < sin (angle m j - angle m i) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    have heq : sin (angle m i - angle m j) = - sin (angle m j - angle m i) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  · have hlt := angle_strictMono m hm h
    have hpos : 0 < sin (angle m i - angle m j) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    linarith

lemma schur_trig (a b r : ℝ) (_hab : sin (a + b) ≠ 0)
    (har : sin (a + r) ≠ 0) (hbr : sin (b + r) ≠ 0) (_hrr : sin (2 * r) ≠ 0) :
    1 / sin (a + b) - sin (2 * r) / (sin (a + r) * sin (b + r)) =
      (sin (a - r) / sin (a + r)) * (1 / sin (a + b)) *
        (sin (b - r) / sin (b + r)) := by
  field_simp
  rw [Real.sin_add a r, Real.sin_add b r, Real.sin_add a b, Real.sin_two_mul r,
    Real.sin_sub a r, Real.sin_sub b r]
  ring

lemma G_isHermitian (m : ℕ) : (G m).IsHermitian := by
  ext i j
  simp [G, add_comm]

lemma quadForm_nonneg_and_eq_zero {m : ℕ} (hm : 0 < m) (s : Finset (Fin m)) :
    ∀ v : Fin m → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, v i * G m i j * v j ∧
      ((∑ i ∈ s, ∑ j ∈ s, v i * G m i j * v j = 0) → ∀ i ∈ s, v i = 0) := by
  induction s using Finset.induction with
  | empty =>
    intro v
    simp
  | @insert r s hrs ih =>
    intro v
    set K := G m
    set Krr := K r r
    have hKrr_pos : 0 < Krr := by
      change 0 < 1 / sin (angle m r + angle m r)
      exact one_div_pos.mpr (sin_angle_add_pos hm r r)
    let L : ℝ := ∑ i ∈ s, v i * K i r
    let d : Fin m → ℝ := fun i => sin (angle m i - angle m r) / sin (angle m i + angle m r)
    let v' : Fin m → ℝ := fun i => v i * d i
    have hsplit :
        ∑ i ∈ insert r s, ∑ j ∈ insert r s, v i * K i j * v j =
          Krr * (v r + L / Krr) ^ 2 + ∑ i ∈ s, ∑ j ∈ s, v' i * K i j * v' j := by
      have hschur : ∀ i ∈ s, ∀ j ∈ s,
          v i * K i j * v j - v i * K i r * (v j * K j r) / Krr = v' i * K i j * v' j := by
        intro i _ j _
        have hid := schur_trig (angle m i) (angle m j) (angle m r)
          (sin_angle_add_pos hm i j).ne'
          (sin_angle_add_pos hm i r).ne'
          (sin_angle_add_pos hm j r).ne'
          (sin_two_angle_pos hm r).ne'
        have hKrr_eq : Krr = 1 / sin (2 * angle m r) := by
          simp [Krr, K, G, two_mul]
        have hKir : K i r = 1 / sin (angle m i + angle m r) := rfl
        have hKjr : K j r = 1 / sin (angle m j + angle m r) := rfl
        have hKij : K i j = 1 / sin (angle m i + angle m j) := rfl
        rw [hKrr_eq, hKir, hKjr, hKij] at *
        have h2 : (1 / sin (angle m i + angle m j) -
            (1 / sin (angle m i + angle m r)) * (1 / sin (angle m j + angle m r)) /
              (1 / sin (2 * angle m r))) =
            d i * (1 / sin (angle m i + angle m j)) * d j := by
          convert hid using 1
          simp only [one_div, div_eq_mul_inv, inv_inv, mul_inv]
          ring
        calc v i * (1 / sin (angle m i + angle m j)) * v j -
              v i * (1 / sin (angle m i + angle m r)) * (v j * (1 / sin (angle m j + angle m r))) /
                (1 / sin (2 * angle m r))
            = v i * v j * (1 / sin (angle m i + angle m j) -
                (1 / sin (angle m i + angle m r)) * (1 / sin (angle m j + angle m r)) /
                  (1 / sin (2 * angle m r))) := by ring
          _ = v i * v j * (d i * (1 / sin (angle m i + angle m j)) * d j) := by rw [h2]
          _ = v' i * (1 / sin (angle m i + angle m j)) * v' j := by simp only [v']; ring
      have hsym : ∀ i ∈ s, K r i = K i r := fun i _ => by simp [K, G, add_comm]
      have hsum_expand :
          ∑ i ∈ insert r s, ∑ j ∈ insert r s, v i * K i j * v j =
            Krr * v r ^ 2 + 2 * v r * L + ∑ i ∈ s, ∑ j ∈ s, v i * K i j * v j := by
        rw [Finset.sum_insert hrs]
        simp_rw [Finset.sum_insert hrs]
        rw [Finset.sum_add_distrib]
        have h1 : ∑ x ∈ s, v x * K x r * v r = v r * L := by
          simp only [L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ x ∈ s, v r * K r x * v x = v r * L := by
          simp only [L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => by rw [hsym x hx]; ring
        rw [h1, h2]
        ring
      have hsum_L2 :
          L ^ 2 / Krr = ∑ i ∈ s, ∑ j ∈ s, v i * K i r * (v j * K j r) / Krr := by
        simp only [L, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
      have hsum_diff :
          (∑ i ∈ s, ∑ j ∈ s, v i * K i j * v j) - L ^ 2 / Krr =
            ∑ i ∈ s, ∑ j ∈ s, v' i * K i j * v' j := by
        rw [hsum_L2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j hj => hschur i hi j hj
      rw [hsum_expand, ← hsum_diff]
      have hKrr_ne : Krr ≠ 0 := hKrr_pos.ne'
      field_simp
      ring
    obtain ⟨hnonneg, hzero⟩ := ih v'
    constructor
    · rw [hsplit]
      exact add_nonneg (mul_nonneg hKrr_pos.le (sq_nonneg _)) hnonneg
    · intro hsum i hi
      rw [hsplit] at hsum
      have hterm1 : Krr * (v r + L / Krr) ^ 2 = 0 := by
        linarith [mul_nonneg hKrr_pos.le (sq_nonneg (v r + L / Krr))]
      have hterm2 : ∑ i ∈ s, ∑ j ∈ s, v' i * K i j * v' j = 0 := by
        linarith [mul_nonneg hKrr_pos.le (sq_nonneg (v r + L / Krr))]
      have hv' : ∀ j ∈ s, v' j = 0 := hzero hterm2
      have hvs : ∀ j ∈ s, v j = 0 := by
        intro j hj
        have hdj : d j ≠ 0 := by
          simp only [d]
          exact div_ne_zero (sin_angle_sub_ne_zero hm (ne_of_mem_of_not_mem hj hrs))
            (sin_angle_add_pos hm j r).ne'
        exact (mul_eq_zero.mp (hv' j hj)).resolve_right hdj
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hL0 : L = 0 := Finset.sum_eq_zero fun j hj => by simp [hvs j hj]
        rw [hL0, zero_div, add_zero] at hterm1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm1).resolve_left hKrr_pos.ne')
      · exact hvs i his

lemma G_posDef (m : ℕ) (hm : 0 < m) : (G m).PosDef := by
  refine ⟨G_isHermitian m, fun x hx => ?_⟩
  have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * G m i j * xj) =
      ∑ i : Fin m, ∑ j : Fin m, x i * G m i j * x j := by
    simp [Finsupp.sum_fintype]
  rw [hsum]
  obtain ⟨hnn, hz⟩ := quadForm_nonneg_and_eq_zero hm Finset.univ x
  refine lt_of_le_of_ne hnn fun heq => hx (Finsupp.ext fun i => hz heq.symm i (Finset.mem_univ i))

lemma weight_insert {m : ℕ} (_hm : 0 < m) {r : Fin m} {s : Finset (Fin m)} (hrs : r ∉ s) :
    weight (insert r s) =
      (1 / sin (2 * angle m r)) *
        (∏ i ∈ s, (sin (angle m i - angle m r) / sin (angle m i + angle m r)) ^ 2) *
        weight s := by
  unfold weight
  have heq_sin : ∀ i ∈ s,
      (sin (angle m r - angle m i) / sin (angle m i + angle m r)) ^ 2 =
        (sin (angle m i - angle m r) / sin (angle m i + angle m r)) ^ 2 := by
    intro i _
    have hs : sin (angle m r - angle m i) = -sin (angle m i - angle m r) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hs, neg_div, neg_sq]
  have hprod1 :
      (∏ i : (insert r s : Finset (Fin m)), 1 / sin (2 * angle m i.val)) =
        (1 / sin (2 * angle m r)) * ∏ i : s, 1 / sin (2 * angle m i.val) := by
    rw [Finset.prod_coe_sort (insert r s) (fun i => 1 / sin (2 * angle m i)),
      Finset.prod_coe_sort s (fun i => 1 / sin (2 * angle m i)),
      Finset.prod_insert hrs]
  let f : Fin m → Fin m → ℝ := fun i j =>
    if i < j then (sin (angle m j - angle m i) / sin (angle m i + angle m j)) ^ 2 else 1
  have hprod2_coe : ∀ t : Finset (Fin m),
      (∏ i : t, ∏ j : t, if i < j then
        (sin (angle m j.val - angle m i.val) / sin (angle m i.val + angle m j.val)) ^ 2 else 1) =
        ∏ i ∈ t, ∏ j ∈ t, f i j := by
    intro t
    have heq : (∏ i : t, ∏ j : t, if i < j then
        (sin (angle m j.val - angle m i.val) / sin (angle m i.val + angle m j.val)) ^ 2 else 1) =
        ∏ i : t, ∏ j : t, f i.1 j.1 :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => rfl
    have hinner : ∀ i : Fin m, (∏ j : t, f i j.1) = ∏ j ∈ t, f i j :=
      fun i => Finset.prod_coe_sort t (f i)
    rw [heq]
    simp_rw [hinner]
    exact Finset.prod_coe_sort t (fun i => ∏ j ∈ t, f i j)
  rw [hprod1, hprod2_coe (insert r s), hprod2_coe s]
  have hdouble :
      (∏ i ∈ insert r s, ∏ j ∈ insert r s, f i j) =
        (∏ i ∈ s, (sin (angle m i - angle m r) / sin (angle m i + angle m r)) ^ 2) *
          ∏ i ∈ s, ∏ j ∈ s, f i j := by
    rw [Finset.prod_insert hrs]
    have hfrr : f r r = 1 := by simp [f]
    have hrow : ∏ j ∈ insert r s, f r j = ∏ j ∈ s, f r j := by
      rw [Finset.prod_insert hrs, hfrr, one_mul]
    have hcol : ∏ i ∈ s, ∏ j ∈ insert r s, f i j =
        (∏ i ∈ s, f i r) * ∏ i ∈ s, ∏ j ∈ s, f i j := by
      simp_rw [Finset.prod_insert hrs]
      rw [Finset.prod_mul_distrib]
    rw [hrow, hcol, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ r := ne_of_mem_of_not_mem hi hrs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : f r i = 1 := by simp [f, not_lt.mpr hlt.le]
      have h2 : f i r = (sin (angle m r - angle m i) / sin (angle m i + angle m r)) ^ 2 := by
        simp [f, hlt]
      rw [h1, h2, one_mul, heq_sin i hi]
    · have h1 : f r i = (sin (angle m i - angle m r) / sin (angle m r + angle m i)) ^ 2 := by
        simp [f, hgt]
      have h2 : f i r = 1 := by simp [f, not_lt.mpr hgt.le]
      rw [h1, h2, mul_one, add_comm (angle m r)]
  rw [hdouble]
  ring

lemma det_submatrix_eq_weight {m : ℕ} (hm : 0 < m) (s : Finset (Fin m)) :
    ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det = weight s := by
  induction s using Finset.induction with
  | empty =>
    simp [weight]
  | @insert r s hrs ih =>
    rw [weight_insert hm hrs]
    let e : Unit ⊕ {x // x ∈ s} ≃ {x // x ∈ insert r s} :=
      { toFun := Sum.elim (fun _ => ⟨r, Finset.mem_insert_self r s⟩)
          (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun x =>
          if h : x.1 = r then Sum.inl ()
          else Sum.inr ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := by
          rintro (⟨⟩ | ⟨x, hx⟩)
          · simp
          · have hne : x ≠ r := ne_of_mem_of_not_mem hx hrs
            simp [hne]
        right_inv := by
          rintro ⟨x, hx⟩
          by_cases h : x = r
          · subst h; simp
          · simp [h] }
    have hdet_reindex :
        ((G m).submatrix (Subtype.val : {x // x ∈ insert r s} → Fin m) Subtype.val).det =
          ((G m).submatrix (fun p : Unit ⊕ {x // x ∈ s} => (e p).1)
            (fun p : Unit ⊕ {x // x ∈ s} => (e p).1)).det := by
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
    rw [hdet_reindex]
    let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => G m r r
    let B : Matrix Unit {x // x ∈ s} ℝ := Matrix.of fun _ j => G m r j.1
    let C : Matrix {x // x ∈ s} Unit ℝ := Matrix.of fun i _ => G m i.1 r
    let D : Matrix {x // x ∈ s} {x // x ∈ s} ℝ :=
      (G m).submatrix (Subtype.val : s → Fin m) Subtype.val
    have hblocks :
        ((G m).submatrix (fun p : Unit ⊕ {x // x ∈ s} => (e p).1)
          (fun p : Unit ⊕ {x // x ∈ s} => (e p).1)) = Matrix.fromBlocks A B C D := by
      ext (i | i) (j | j) <;> rfl
    rw [hblocks]
    have hGrr_ne : G m r r ≠ 0 := by
      change 1 / sin (angle m r + angle m r) ≠ 0
      exact one_div_ne_zero (sin_angle_add_pos hm r r).ne'
    let invA : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (G m r r)⁻¹
    let _ : Invertible A :=
      invertibleOfLeftInverse A invA (by ext ⟨⟩ ⟨⟩; simp [A, invA, Matrix.mul_apply, hGrr_ne])
    have hinvA : ⅟A = invA := by
      have : A * invA = 1 := by ext ⟨⟩ ⟨⟩; simp [A, invA, Matrix.mul_apply, hGrr_ne]
      exact invOf_eq_right_inv this
    rw [Matrix.det_fromBlocks₁₁, hinvA]
    have hdetA : A.det = 1 / sin (2 * angle m r) := by
      simp [A, G, two_mul]
    let d : {x // x ∈ s} → ℝ := fun i =>
      sin (angle m i.1 - angle m r) / sin (angle m i.1 + angle m r)
    have hschur_eq : D - C * invA * B = Matrix.diagonal d * D * Matrix.diagonal d := by
      ext i j
      rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.mul_apply, Fintype.sum_unique, C, invA, B, D, Matrix.of_apply,
        Matrix.submatrix_apply, G, one_div]
      have hcomm : sin (angle m r + angle m j.1) = sin (angle m j.1 + angle m r) := by rw [add_comm]
      have h2r : sin (angle m r + angle m r) = sin (2 * angle m r) := by rw [two_mul]
      rw [hcomm, h2r, inv_inv]
      dsimp [d]
      have h1 := (sin_angle_add_pos hm i.1 j.1).ne'
      have h2 := (sin_angle_add_pos hm i.1 r).ne'
      have h3 := (sin_angle_add_pos hm j.1 r).ne'
      field_simp
      rw [mul_comm (angle m r) 2, Real.sin_add (angle m i.1) (angle m r),
        Real.sin_add (angle m j.1) (angle m r), Real.sin_add (angle m i.1) (angle m j.1),
        Real.sin_two_mul (angle m r), Real.sin_sub (angle m i.1) (angle m r),
        Real.sin_sub (angle m j.1) (angle m r)]
      ring
    rw [hdetA, hschur_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ih]
    have hsq : (∏ i : {x // x ∈ s}, d i) * (weight s * ∏ i : {x // x ∈ s}, d i) =
        (∏ i ∈ s, (sin (angle m i - angle m r) / sin (angle m i + angle m r)) ^ 2) * weight s := by
      rw [mul_comm (weight s), ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_coe_sort s
        (fun i => (sin (angle m i - angle m r) / sin (angle m i + angle m r)) ^ 2)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [d, sq]
    rw [mul_assoc _ (weight s), hsq, ← mul_assoc]

lemma det_diagonal_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d : ι → R) (B : Matrix ι ι R) :
    (Matrix.diagonal d + B).det =
      ∑ s : Finset ι, (∏ i ∈ sᶜ, d i) * (B.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, (Matrix.diagonal d + B) (σ i) i =
        ∑ s : Finset ι, ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ i ∈ sᶜ, if σ i = i then d i else 0) * (∏ i ∈ s, B (σ i) i) := by
    intro σ
    have hprod : ∏ i : ι, (Matrix.diagonal d + B) (σ i) i =
        ∏ i : ι, ((if σ i = i then d i else 0) + B (σ i) i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : σ i = i
      · simp [h]
      · simp [h]
    rw [hprod, Finset.prod_add, Finset.powerset_univ]
    have heqv : ∑ t : Finset ι,
        (∏ i ∈ t, if σ i = i then d i else 0) * (∏ i ∈ Finset.univ \ t, B (σ i) i) =
        ∑ s : Finset ι,
        (∏ i ∈ sᶜ, if σ i = i then d i else 0) * (∏ i ∈ s, B (σ i) i) := by
      refine Finset.sum_bij (fun t _ => Finset.univ \ t) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t₁ _ t₂ _ h
        have := congrArg (fun u => Finset.univ \ u) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
      · intro s _
        exact ⟨Finset.univ \ s, Finset.mem_univ _, by simp⟩
      · intro t _
        rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    rw [heqv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hsum1 :
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, (Matrix.diagonal d + B) (σ i) i) =
        ∑ σ : Equiv.Perm ι, ∑ s : Finset ι, ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ i ∈ sᶜ, if σ i = i then d i else 0) * (∏ i ∈ s, B (σ i) i) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [hsum1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsplit : ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) *
      (∏ i ∈ sᶜ, if σ i = i then d i else 0) * (∏ i ∈ s, B (σ i) i) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i ∉ s, σ i = i),
        ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i ∈ sᶜ, d i) * (∏ i ∈ s, B (σ i) i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : ∀ i ∉ s, σ i = i
    · rw [if_pos hσ]
      congr 2
      exact Finset.prod_congr rfl fun i hi => by rw [if_pos (hσ i (Finset.mem_compl.mp hi))]
    · rw [if_neg hσ]
      push Not at hσ
      obtain ⟨i, hi, hne⟩ := hσ
      have h0 : (∏ j ∈ sᶜ, if σ j = j then d j else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (if_neg hne)
      simp [h0]
  rw [hsplit]
  let p : ι → Prop := fun i => i ∈ s
  have hbij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i ∉ s, σ i = i),
        ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i ∈ sᶜ, d i) * (∏ i ∈ s, B (σ i) i) =
      ∑ τ : Equiv.Perm (Subtype p),
        ((Equiv.Perm.sign (Equiv.Perm.ofSubtype τ) : ℤ) : R) * (∏ i ∈ sᶜ, d i) *
          (∏ i ∈ s, B (Equiv.Perm.ofSubtype τ i) i) := by
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm (Subtype p)) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      by_contra hne
      have hmem : i ∈ (Equiv.Perm.ofSubtype τ).support := Equiv.Perm.mem_support.mpr hne
      have hsub := (Equiv.Perm.mem_range_ofSubtype_iff (p := p)).mp ⟨τ, rfl⟩ hmem
      exact hi hsub
    · intro τ₁ _ τ₂ _ h
      exact Equiv.Perm.ofSubtype_injective h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hrange : σ ∈ (Equiv.Perm.ofSubtype : Equiv.Perm (Subtype p) →* Equiv.Perm ι).range := by
        rw [Equiv.Perm.mem_range_ofSubtype_iff]
        intro i hi
        by_contra hni
        exact Equiv.Perm.mem_support.mp hi (hσ.2 i hni)
      obtain ⟨τ, rfl⟩ := hrange
      exact ⟨τ, Finset.mem_univ _, rfl⟩
    · intro τ _
      rfl
  rw [hbij]
  rw [Matrix.det_apply, Finset.mul_sum]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Equiv.Perm.sign_ofSubtype]
  have hsub : ∏ i ∈ s, B (Equiv.Perm.ofSubtype τ i) i =
      ∏ i : Subtype p, B (τ i).1 i.1 := by
    symm
    refine Finset.prod_bij (fun i _ => i.1) (fun i _ => i.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun i _ => ?_)
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2]
  rw [hsub]
  simp only [Matrix.submatrix_apply]
  ring

lemma Q_eq_prod_eigenvalues {m : ℕ} (hm : 0 < m) :
    Q m = ∏ i : Fin m, (1 - PowerSeries.C ((G_isHermitian m).eigenvalues i) * PowerSeries.X) := by
  let A := G m
  let hA := G_isHermitian m
  let P : Polynomial ℝ :=
    ((1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
      (Polynomial.X : Polynomial ℝ) • A.map (Polynomial.C : ℝ →+* Polynomial ℝ)).det
  have hP1 : (P : PowerSeries ℝ) = Q m := by
    have hdiag : (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
        (Polynomial.X : Polynomial ℝ) • A.map (Polynomial.C : ℝ →+* Polynomial ℝ) =
        Matrix.diagonal (fun _ => 1) +
          (-(Polynomial.X : Polynomial ℝ)) • A.map (Polynomial.C : ℝ →+* Polynomial ℝ) := by
      ext i j
      simp [sub_eq_add_neg, Matrix.one_apply]
    have hP_eq : P = ∑ s : Finset (Fin m), (-(Polynomial.X : Polynomial ℝ)) ^ s.card *
        Polynomial.C ((A.submatrix (Subtype.val : s → Fin m) Subtype.val).det) := by
      simp only [P, hdiag, det_diagonal_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.prod_const_one, one_mul]
      have hsub : ((-(Polynomial.X : Polynomial ℝ)) •
            A.map (Polynomial.C : ℝ →+* Polynomial ℝ)).submatrix
            (Subtype.val : s → Fin m) (Subtype.val : s → Fin m) =
          (-(Polynomial.X : Polynomial ℝ)) •
            (A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).map
              (Polynomial.C : ℝ →+* Polynomial ℝ) := by
        ext i j; simp
      have hmap : ((A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).map
            (Polynomial.C : ℝ →+* Polynomial ℝ)).det =
          Polynomial.C ((A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det) :=
        (RingHom.map_det (Polynomial.C : ℝ →+* Polynomial ℝ) _).symm
      rw [hsub, Matrix.det_smul, Fintype.card_coe, hmap]
    apply PowerSeries.ext
    intro j
    rw [Polynomial.coeff_coe, hP_eq, Q, PowerSeries.coeff_mk]
    simp only [Polynomial.finsetSum_coeff]
    have hcoeff : ∀ s : Finset (Fin m),
        ((-(Polynomial.X : Polynomial ℝ)) ^ s.card *
          Polynomial.C ((A.submatrix (Subtype.val : s → Fin m) Subtype.val).det)).coeff j =
          if s.card = j then (-1 : ℝ) ^ j * weight s else 0 := by
      intro s
      have hterm_eq : (-(Polynomial.X : Polynomial ℝ)) ^ s.card *
            Polynomial.C ((A.submatrix (Subtype.val : s → Fin m) Subtype.val).det) =
          Polynomial.C ((-1 : ℝ) ^ s.card *
            (A.submatrix (Subtype.val : s → Fin m) Subtype.val).det) * Polynomial.X ^ s.card := by
        rw [neg_pow, mul_assoc, mul_comm (Polynomial.X ^ s.card), ← mul_assoc]
        congr 1
        rw [map_mul, map_pow, map_neg, map_one]
      rw [hterm_eq, Polynomial.coeff_C_mul_X_pow]
      by_cases hs : s.card = j
      · subst hs; rw [if_pos rfl, if_pos rfl, det_submatrix_eq_weight hm s]
      · rw [if_neg (Ne.symm hs), if_neg hs]
    simp_rw [hcoeff]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  have hP2 : P = ∏ i : Fin m, (1 - Polynomial.C (hA.eigenvalues i) * Polynomial.X) := by
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hA.eigenvalues
    have hspec : A = U * D * star U := by
      simpa [U, D, A, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    let Uc := U.map (Polynomial.C : ℝ →+* Polynomial ℝ)
    let Us := (star U).map (Polynomial.C : ℝ →+* Polynomial ℝ)
    have hUUs : Uc * Us = 1 := by
      rw [← Matrix.map_mul, hUU, Matrix.map_one]
      · exact Polynomial.C.map_zero
      · exact Polynomial.C.map_one
    have hUsUc : Us * Uc = 1 := by
      rw [← Matrix.map_mul, Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.map_one]
      · exact Polynomial.C.map_zero
      · exact Polynomial.C.map_one
    have hmat : (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
        (Polynomial.X : Polynomial ℝ) • A.map (Polynomial.C : ℝ →+* Polynomial ℝ) =
        Uc * (1 - (Polynomial.X : Polynomial ℝ) • D.map (Polynomial.C : ℝ →+* Polynomial ℝ)) * Us := by
      have hAc : A.map (Polynomial.C : ℝ →+* Polynomial ℝ) =
          Uc * D.map (Polynomial.C : ℝ →+* Polynomial ℝ) * Us := by
        rw [hspec, Matrix.map_mul, Matrix.map_mul]
      rw [hAc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUs]
      simp [Matrix.mul_assoc]
    have hdet : P = (Uc * (1 - (Polynomial.X : Polynomial ℝ) •
        D.map (Polynomial.C : ℝ →+* Polynomial ℝ)) * Us).det := by
      simp [P, hmat]
    rw [hdet, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det Us), ← mul_assoc,
      ← Matrix.det_mul, hUsUc, Matrix.det_one, one_mul]
    have hdiag_mat : (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
        (Polynomial.X : Polynomial ℝ) • D.map (Polynomial.C : ℝ →+* Polynomial ℝ) =
        Matrix.diagonal fun i => 1 - Polynomial.C (hA.eigenvalues i) * Polynomial.X := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij]
    rw [hdiag_mat, Matrix.det_diagonal]
  have hcoe_prod : ∀ (t : Finset (Fin m)) (g : Fin m → Polynomial ℝ),
      ((∏ i ∈ t, g i : Polynomial ℝ) : PowerSeries ℝ) = ∏ i ∈ t, (g i : PowerSeries ℝ) := by
    intro t g
    induction t using Finset.induction with
    | empty => simp [Polynomial.coe_one]
    | @insert a t hat ih => rw [Finset.prod_insert hat, Polynomial.coe_mul, ih, Finset.prod_insert hat]
  rw [← hP1, hP2, hcoe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X]

lemma logDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.derivative ℝ (f i) * (f i)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s has ih =>
    have hfa : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    let g := ∏ i ∈ s, f i
    have hg : PowerSeries.constantCoeff g ≠ 0 := by
      dsimp [g]
      rw [map_prod, Finset.prod_eq_zero_iff]
      push Not
      exact hfs
    rw [Finset.prod_insert has, Finset.sum_insert has]
    change PowerSeries.derivative ℝ (f a * g) * (f a * g)⁻¹ = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
    have hfa_inv : f a * (f a)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hfa
    have hg_inv : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hg
    calc (f a * PowerSeries.derivative ℝ g + g * PowerSeries.derivative ℝ (f a)) * (g⁻¹ * (f a)⁻¹)
        = (f a * (f a)⁻¹) * (PowerSeries.derivative ℝ g * g⁻¹) +
          (g * g⁻¹) * (PowerSeries.derivative ℝ (f a) * (f a)⁻¹) := by ring
      _ = PowerSeries.derivative ℝ (f a) * (f a)⁻¹ +
          ∑ i ∈ s, PowerSeries.derivative ℝ (f i) * (f i)⁻¹ := by
          rw [hfa_inv, hg_inv, one_mul, one_mul, ih hfs, add_comm]

lemma deriv_one_sub_C_mul_X (a : ℝ) :
    PowerSeries.derivative ℝ (1 - PowerSeries.C a * PowerSeries.X) = - PowerSeries.C a := by
  rw [map_sub, PowerSeries.derivative_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    PowerSeries.derivative_C, PowerSeries.derivative_X]
  ring

lemma inv_one_sub_C_mul_X (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X)⁻¹ = PowerSeries.mk fun k => a ^ k := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
    have hmul : (PowerSeries.mk fun k => a ^ k) * (PowerSeries.C a * PowerSeries.X) =
        PowerSeries.C a * (PowerSeries.X * PowerSeries.mk fun k => a ^ k) := by ring
    rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp [pow_succ']

end Proof_mo_293159

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m hm
  have hpd := Proof_mo_293159.G_posDef m hm
  have hH := Proof_mo_293159.G_isHermitian m
  refine ⟨hpd, ?_, ?_, ?_⟩
  · simp [Matrix.trace_one, Fintype.card_fin]
  · intro k
    have hQ := Proof_mo_293159.Q_eq_prod_eigenvalues hm
    rw [hQ, Proof_mo_293159.logDeriv_prod Finset.univ _ (fun i _ => by simp)]
    simp_rw [Proof_mo_293159.deriv_one_sub_C_mul_X, Proof_mo_293159.inv_one_sub_C_mul_X,
      neg_mul, Finset.sum_neg_distrib, map_neg, neg_neg, map_sum, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    have hpow : ∀ i : Fin m, hH.eigenvalues i * hH.eigenvalues i ^ k =
        hH.eigenvalues i ^ (k + 1) := fun i => by ring
    simp_rw [hpow]
    let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hH.eigenvalues
    have hspec : OMA.S_mo_293159.G m = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hpowG : (OMA.S_mo_293159.G m) ^ (k + 1) = U * D ^ (k + 1) * star U := by
      rw [hspec]
      clear hspec hpow
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc U * D ^ (k + 1) * star U * (U * D * star U)
            = U * D ^ (k + 1) * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
          _ = U * (D ^ (k + 1) * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hpowG, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal]
  · have hcfc : CFC.log (OMA.S_mo_293159.G m) =
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.diagonal (Real.log ∘ hH.eigenvalues) *
          star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
      change cfc Real.log (OMA.S_mo_293159.G m) = _
      rw [hH.cfc_eq]
      simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hUU : star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        hH.eigenvectorUnitary = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [hcfc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.trace_diagonal]
    have hpos : ∀ i ∈ Finset.univ, hH.eigenvalues i ≠ 0 :=
      fun i _ => (hpd.eigenvalues_pos i).ne'
    dsimp only [Function.comp_def]
    have hdet_eig : (OMA.S_mo_293159.G m).det = ∏ i : Fin m, hH.eigenvalues i := by
      simpa using hH.det_eq_prod_eigenvalues
    rw [← Real.log_prod (f := hH.eigenvalues) hpos, ← hdet_eig]
    have hdet : (OMA.S_mo_293159.G m).det =
        OMA.S_mo_293159.weight (Finset.univ : Finset (Fin m)) := by
      let e : {x : Fin m // x ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
        ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
      have hsub : ((OMA.S_mo_293159.G m).submatrix e e).det = (OMA.S_mo_293159.G m).det :=
        Matrix.det_submatrix_equiv_self e _
      rw [← hsub]
      change ((OMA.S_mo_293159.G m).submatrix Subtype.val Subtype.val).det = _
      rw [Proof_mo_293159.det_submatrix_eq_weight hm Finset.univ]
    rw [hdet]
