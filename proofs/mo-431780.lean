import OMAStatements.S_mo_431780
open OMA.S_mo_431780
open Matrix
open scoped BigOperators
namespace OMABound

def shrink {r c R : Type*} [DecidableEq c] [Ring R]
    (M : Matrix r c R) (i j : c) (k : R) : Matrix r c R :=
  M.updateCol j (fun t => M t j + (-k) • M t i)

lemma shrink_apply {r c R : Type*} [DecidableEq c] [Ring R]
    (M : Matrix r c R) (i j : c) (k : R) (t : r) (u : c) :
    shrink M i j k t u = if u = j then M t j - k * M t i else M t u := by
  by_cases h : u = j
  · subst u
    simp [shrink, sub_eq_add_neg, smul_eq_mul]
  · simp [shrink, h]

lemma det_shrink {c R : Type*} [Fintype c] [DecidableEq c] [CommRing R]
    (M : Matrix c c R) {i j : c} (h : i ≠ j) (k : R) :
    (shrink M i j k).det = M.det :=
  Matrix.det_updateCol_add_smul_self M h.symm (-k)

lemma mul_shrink {r m c : Type*} [Fintype m] [DecidableEq c]
    (B : Matrix r m ℝ) (M : Matrix m c ℝ) (i j : c) (k : ℝ) :
    B * shrink M i j k = shrink (B * M) i j k := by
  unfold shrink
  rw [Matrix.mul_updateCol]
  congr 1
  funext t
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  funext u
  ring

lemma gram_mul {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (E : Matrix c c ℝ) :
    ((M * E)ᵀ * (M * E)).det = E.det ^ 2 * (Mᵀ * M).det := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Eᵀ Mᵀ (M * E), ← Matrix.mul_assoc Mᵀ M E,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

def incl {n : ℕ} (p : Fin n) (i : Fin p.val) : Fin n :=
  ⟨i.val, lt_trans i.isLt p.isLt⟩

abbrev cut {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (p : Fin n) :=
  M.submatrix id (incl p)

lemma reduce_eq {n : ℕ} (M : Mat n) (i j : Fin n) (k : ℤ) :
    reduce M i j k = shrink M i j (k : ℝ) := by
  ext t u
  exact (shrink_apply M i j (k : ℝ) t u).symm

lemma prefix_reduce {n : ℕ} (M : Mat n) {i j : Fin n} (hij : i < j)
    (k : ℤ) (p : Fin n) : prefixDet (reduce M i j k) p = prefixDet M p := by
  change ((cut (reduce M i j k) p)ᵀ * cut (reduce M i j k) p).det =
    ((cut M p)ᵀ * cut M p).det
  by_cases hj : j.val < p.val
  · have hi : i.val < p.val := lt_trans hij hj
    let a : Fin p.val := ⟨i.val, hi⟩
    let b : Fin p.val := ⟨j.val, hj⟩
    have hab : a ≠ b := by
      intro e
      exact (ne_of_lt hij) (Fin.ext (congrArg (fun x => x.val) e))
    have hc : cut (reduce M i j k) p = shrink (cut M p) a b (k : ℝ) := by
      ext t u
      change reduce M i j k t (incl p u) = _
      rw [shrink_apply]
      have he : incl p u = j ↔ u = b := by
        constructor <;> intro e <;> apply Fin.ext <;> exact congrArg (fun x => x.val) e
      simp only [reduce, he]
      rfl
    have hmul := mul_shrink (cut M p) (1 : Matrix (Fin p.val) (Fin p.val) ℝ) a b (k : ℝ)
    rw [Matrix.mul_one] at hmul
    rw [hc, ← hmul, gram_mul, det_shrink _ hab, Matrix.det_one]
    ring
  · have hc : cut (reduce M i j k) p = cut M p := by
      ext t u
      change reduce M i j k t (incl p u) = _
      have hne : incl p u ≠ j := by
        intro e
        exact hj ((congrArg Fin.val e) ▸ u.isLt)
      simp [reduce, hne, cut]
    rw [hc]

lemma gram_perm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (e : Equiv.Perm c) :
    ((M.submatrix id e)ᵀ * M.submatrix id e).det = (Mᵀ * M).det := by
  rw [← Matrix.det_submatrix_equiv_self e (Mᵀ * M)]
  congr 1

lemma prefix_exchange {n : ℕ} (M : Mat n) {i j : Fin n}
    (hij : i.val + 1 = j.val) (p : Fin n) (hp : p ≠ j) :
    prefixDet (exchange M i j) p = prefixDet M p := by
  change ((cut (exchange M i j) p)ᵀ * cut (exchange M i j) p).det =
    ((cut M p)ᵀ * cut M p).det
  by_cases hj : j.val < p.val
  · have hi : i.val < p.val := by omega
    let a : Fin p.val := ⟨i.val, hi⟩
    let b : Fin p.val := ⟨j.val, hj⟩
    have hne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
    have hab : a ≠ b := by
      intro e
      exact hne (Fin.ext (congrArg (fun x => x.val) e))
    have hc : cut (exchange M i j) p = (cut M p).submatrix id (Equiv.swap a b) := by
      ext t u
      change M t (Equiv.swap i j (incl p u)) = M t (incl p (Equiv.swap a b u))
      by_cases ha : u = a
      · subst u
        change M t (Equiv.swap i j i) = M t (incl p (Equiv.swap a b a))
        simp
        rfl
      by_cases hb : u = b
      · subst u
        change M t (Equiv.swap i j j) = M t (incl p (Equiv.swap a b b))
        simp
        rfl
      have ha' : incl p u ≠ i := fun e => ha (Fin.ext (congrArg (fun x => x.val) e))
      have hb' : incl p u ≠ j := fun e => hb (Fin.ext (congrArg (fun x => x.val) e))
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb']
    rw [hc, gram_perm]
  · have hh : p.val ≠ j.val := fun e => hp (Fin.ext e)
    have hi : p.val ≤ i.val := by omega
    have hc : cut (exchange M i j) p = cut M p := by
      ext t u
      change M t (Equiv.swap i j (incl p u)) = M t (incl p u)
      have ha : incl p u ≠ i := by
        intro e
        have he : u.val = i.val := congrArg Fin.val e
        have := u.isLt
        omega
      have hb : incl p u ≠ j := by
        intro e
        have he : u.val = j.val := congrArg Fin.val e
        have := u.isLt
        omega
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [hc]
def sqsum {c : Type*} [Fintype c] (x : c → ℝ) : ℝ := ∑ i, (x i)^2

lemma sqsum_nonneg {c : Type*} [Fintype c] (x : c → ℝ) : 0 ≤ sqsum x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqsum_pos {c : Type*} [Fintype c] {x : c → ℝ} (hx : x ≠ 0) : 0 < sqsum x := by
  classical
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

lemma gram_form {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (x : c → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = sqsum (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sqsum, pow_two]

lemma gram_pd {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (hM : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x hx
    rw [star_trivial, gram_form]
    apply sqsum_pos
    intro h
    apply hx
    apply hM
    simpa using h

lemma exists_coercive {n : ℕ} (B : Mat n) (hB : B.det ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ Coercive B lam := by
  let C := B⁻¹
  let T : ℝ := ∑ i : Fin n, sqsum (C i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sqsum_nonneg (C i)
  have hpos : 0 < T + 1 := by linarith
  refine ⟨(T+1)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro x
  change (T+1)⁻¹ * sqsum x ≤ sqsum (B *ᵥ x)
  have hC : C * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hCB : C *ᵥ (B *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]
  have hb (y : Fin n → ℝ) : sqsum (C *ᵥ y) ≤ T * sqsum y := by
    unfold sqsum at *
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) y
  have hh := hb (B *ᵥ x)
  rw [hCB] at hh
  calc
    (T+1)⁻¹ * sqsum x ≤ (T+1)⁻¹ * ((T+1) * sqsum (B *ᵥ x)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sqsum_nonneg _))
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
lemma det_one_add_ge {c : Type*} [Fintype c] [DecidableEq c]
    (D : Matrix c c ℝ) (hD : D.PosSemidef) : 1 ≤ (1 + D).det := by
  let f := Unitary.conjStarAlgAut ℝ (Matrix c c ℝ) hD.isHermitian.eigenvectorUnitary
  have hf : D = f (Matrix.diagonal (RCLike.ofReal ∘ hD.isHermitian.eigenvalues)) :=
    hD.isHermitian.spectral_theorem
  rw [hf, ← map_one f, ← map_add, Matrix.det_map]
  have hdiag : (1 : Matrix c c ℝ) + Matrix.diagonal (RCLike.ofReal ∘ hD.isHermitian.eigenvalues) =
      Matrix.diagonal (fun i => 1 + hD.isHermitian.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal]
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (fun (_ : c) _ => zero_le_one)
      (fun i _ => show 1 ≤ 1 + hD.isHermitian.eigenvalues i from
        le_add_of_nonneg_right (hD.eigenvalues_nonneg i)))

open scoped MatrixOrder in
lemma det_mono_pd {c : Type*} [Fintype c] [DecidableEq c]
    {P Q : Matrix c c ℝ} (hP : P.PosDef) (hPQ : (Q - P).PosSemidef) :
    P.det ≤ Q.det := by
  let E := CFC.sqrt P
  have he : E * E = P := CFC.sqrt_mul_sqrt_self P
    (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)
  have heh : Eᴴ = E :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hd : E.det * E.det = P.det := by rw [← Matrix.det_mul, he]
  have hne : E.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hd
    exact hP.det_pos.ne' hd.symm
  let F := E⁻¹
  have hF : E * F = 1 := Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hne)
  have hId : Fᴴ * P * F = 1 := by
    calc
      Fᴴ * P * F = (E * F)ᴴ * (E * F) := by
        rw [← he, Matrix.conjTranspose_mul, heh]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF, Matrix.conjTranspose_one, Matrix.one_mul]
  have hN := hPQ.conjTranspose_mul_mul_same F
  rw [Matrix.mul_sub, Matrix.sub_mul, hId] at hN
  have h := det_one_add_ge _ hN
  rw [show 1 + (Fᴴ * Q * F - 1) = Fᴴ * Q * F by abel] at h
  have hdet : (Fᴴ * Q * F).det = (F.det * F.det) * Q.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose]
    ring
  have hEF : E.det * F.det = 1 := by rw [← Matrix.det_mul, hF, Matrix.det_one]
  rw [hdet] at h
  calc
    P.det = P.det * 1 := (mul_one _).symm
    _ ≤ P.det * ((F.det * F.det) * Q.det) := mul_le_mul_of_nonneg_left h hP.det_pos.le
    _ = Q.det := by rw [← hd]; linear_combination Q.det * (E.det * F.det + 1) * hEF
abbrev castMat {r c : Type*} (Z : Matrix r c ℤ) : Matrix r c ℝ :=
  Z.map (Int.cast : ℤ → ℝ)

lemma cut_mul {n : ℕ} (B U : Mat n) (p : Fin n) :
    cut (B * U) p = B * cut U p := by
  ext t u
  rfl

lemma cut_injective {n : ℕ} (U : Mat n) (hU : U.det ≠ 0) (p : Fin n) :
    Function.Injective (cut U p).mulVec := by
  have hu := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU))
  let emb : Fin p.val ↪ Fin n := ⟨incl p, fun a b e => Fin.ext (congrArg (fun z => z.val) e)⟩
  let extend (x : Fin p.val → ℝ) (i : Fin n) : ℝ :=
    if h : i.val < p.val then x ⟨i.val, h⟩ else 0
  have hm (x : Fin p.val → ℝ) : U *ᵥ extend x = cut U p *ᵥ x := by
    funext t
    change (∑ i, U t i * extend x i) = ∑ i, U t (incl p i) * x i
    calc
      _ = ∑ i ∈ Finset.univ.map emb, U t i * extend x i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hh : ¬ i.val < p.val := by
          intro h
          exact hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [extend, dif_neg hh, mul_zero]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        change U t (incl p i) * (if h : i.val < p.val then x ⟨i.val, h⟩ else 0) = _
        rw [dif_pos i.isLt]
  intro x y h
  have he := hu ((hm x).trans (h.trans (hm y).symm))
  funext i
  have hh := congrFun he (incl p i)
  change (if h : i.val < p.val then x ⟨i.val, h⟩ else 0) =
    (if h : i.val < p.val then y ⟨i.val, h⟩ else 0) at hh
  simpa only [dif_pos i.isLt] using hh

lemma gram_cast_ge_one {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (Z : Matrix r c ℤ) (hZ : Function.Injective (castMat Z).mulVec) :
    1 ≤ ((castMat Z)ᵀ * castMat Z).det := by
  let F : ℤ →+* ℝ := Int.castRingHom ℝ
  have he : ((castMat Z)ᵀ * castMat Z).det = (↑((Zᵀ * Z).det) : ℝ) := by
    rw [show (↑((Zᵀ * Z).det) : ℝ) = (F.mapMatrix (Zᵀ * Z)).det from F.map_det _]
    change ((castMat Z)ᵀ * castMat Z).det = ((Zᵀ * Z).map F).det
    rw [Matrix.map_mul]
    rfl
  have hp := (gram_pd _ hZ).det_pos
  rw [he] at hp ⊢
  exact_mod_cast (show (1 : ℤ) ≤ (Zᵀ * Z).det from by
    have hh : (0 : ℤ) < (Zᵀ * Z).det := by exact_mod_cast hp
    omega)

lemma prefix_lower {n : ℕ} (B : Mat n) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : (castMat Z).det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hB : Coercive B lam) (p : Fin n) :
    lam ^ p.val ≤ prefixDet (B * castMat Z) p := by
  let U := castMat (cut Z p)
  let A := B * U
  have hc : cut (B * castMat Z) p = A := cut_mul B (castMat Z) p
  have hU : Function.Injective U.mulVec := cut_injective (castMat Z) hZ p
  have hP : (lam • (Uᵀ * U)).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      unfold Matrix.IsSymm
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro x hx
      rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, gram_form]
      exact mul_pos hlam (sqsum_pos (fun h => hx (hU (by simpa using h))))
  have hD : (Aᵀ * A - lam • (Uᵀ * U)).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · have hG := Matrix.posSemidef_conjTranspose_mul_self A
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      exact hG.isHermitian.sub hP.isHermitian
    · intro x
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, gram_form, gram_form]
      change 0 ≤ sqsum ((B * U) *ᵥ x) - lam * sqsum (U *ᵥ x)
      rw [← Matrix.mulVec_mulVec]
      exact sub_nonneg.mpr (hB (U *ᵥ x))
  change lam ^ p.val ≤ ((cut (B * castMat Z) p)ᵀ * cut (B * castMat Z) p).det
  rw [hc]
  apply le_trans _ (det_mono_pd hP hD)
  rw [Matrix.det_smul, Fintype.card_fin]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (gram_cast_ge_one (cut Z p) hU) (pow_nonneg hlam.le p.val)
lemma run_integral {n : ℕ} {B A : Mat n} {δ : ℝ} {s : ℕ}
    (h : Run δ B A s) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, A = B * castMat Z ∧ (castMat Z).det ≠ 0 := by
  induction h with
  | initial =>
    have h1 : castMat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
      map_one (Int.castRingHom ℝ).mapMatrix
    exact ⟨1, by rw [h1, Matrix.mul_one], by rw [h1, Matrix.det_one]; exact one_ne_zero⟩
  | @size A s h i j hij k ih =>
    obtain ⟨Z, rfl, hZ⟩ := ih
    have hc : castMat (shrink Z i j k) = shrink (castMat Z) i j (k : ℝ) := by
      ext t u
      change ((shrink Z i j k t u : ℤ) : ℝ) = shrink (castMat Z) i j (k : ℝ) t u
      rw [shrink_apply, shrink_apply]
      by_cases hu : u = j <;> simp [hu]
    refine ⟨shrink Z i j k, ?_, ?_⟩
    · rw [hc, reduce_eq, mul_shrink]
    · rwa [hc, det_shrink _ (ne_of_lt hij)]
  | @swap A s h i j hij test ih =>
    obtain ⟨Z, rfl, hZ⟩ := ih
    have hne : i ≠ j := by
      intro e
      have := congrArg Fin.val e
      omega
    refine ⟨Z.submatrix id (Equiv.swap i j), ?_, ?_⟩
    · ext t u
      rfl
    · change ((castMat Z).submatrix id (Equiv.swap i j)).det ≠ 0
      simpa [Matrix.det_permute', Equiv.Perm.sign_swap hne] using hZ

lemma prefix_run_lower {n : ℕ} {B A : Mat n} {δ lam : ℝ} {s : ℕ}
    (h : Run δ B A s) (hlam : 0 < lam) (hB : Coercive B lam) (p : Fin n) :
    lam ^ p.val ≤ prefixDet A p := by
  obtain ⟨Z, rfl, hZ⟩ := run_integral h
  exact prefix_lower B Z hZ hlam hB p

lemma potential_upper {n : ℕ} {B A : Mat n} {δ lam : ℝ} {s : ℕ}
    (h : Run δ B A s) (hlam : 0 < lam) (hB : Coercive B lam) (hδ : 0 ≤ δ) :
    potential A ≤ δ ^ s * potential B := by
  induction h with
  | initial => simp
  | @size A s h i j hij k ih =>
    unfold potential at *
    simpa only [prefix_reduce A hij k] using ih
  | @swap A s h i j hij test ih =>
    let S := (Finset.univ : Finset (Fin n)).erase j
    have he : (∏ p ∈ S, prefixDet (exchange A i j) p) =
        ∏ p ∈ S, prefixDet A p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact prefix_exchange A hij p (Finset.ne_of_mem_erase hp)
    have hprod : 0 ≤ ∏ p ∈ S, prefixDet A p :=
      Finset.prod_nonneg fun p _ =>
        (pow_nonneg hlam.le _).trans (prefix_run_lower h hlam hB p)
    have hs (M : Mat n) : potential M = prefixDet M j * ∏ p ∈ S, prefixDet M p :=
      (Finset.mul_prod_erase Finset.univ (prefixDet M) (Finset.mem_univ j)).symm
    calc
      potential (exchange A i j) ≤ δ * potential A := by
        rw [hs (exchange A i j), he, hs A, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right test.le hprod
      _ ≤ δ ^ (s + 1) * potential B := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih hδ

end OMABound

theorem OMA.solution : type_of% @OMA.S_mo_431780.main := by
  intro n B hB
  refine ⟨OMABound.exists_coercive B hB, ?_⟩
  intro lam δ hlam hcoer hδ hδone A s hrun
  refine ⟨?_, OMABound.potential_upper hrun hlam hcoer (by linarith)⟩
  calc
    lam ^ (n * (n - 1) / 2) = ∏ p : Fin n, lam ^ p.val := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      simpa only [Finset.sum_range_id] using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n).symm
    _ ≤ potential A :=
      Finset.prod_le_prod (fun p _ => pow_nonneg hlam.le p.val)
        (fun p _ => OMABound.prefix_run_lower hrun hlam hcoer p)
