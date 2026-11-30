import OMAStatements.S_mo_261481
import Mathlib

open Matrix
open scoped Kronecker

private theorem sylvester_exists (m : ℕ) :
    ∃ H : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ, H.IsHadamard := by
  induction m with
  | zero =>
    refine ⟨1, ⟨?_, ?_, ?_⟩⟩
    · intro i j
      change Fin 1 at i j
      have hij : i = j := Subsingleton.elim _ _
      simp [Matrix.one_apply, hij]
    · simp
    · simp
  | succ m ih =>
    obtain ⟨H, hH⟩ := ih
    let K : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    have hK : K.IsHadamard := by
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [K, Unitary.mem_iff]
      · apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            Matrix.one_apply, Matrix.smul_apply]
      · apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            Matrix.one_apply, Matrix.smul_apply]
    let e : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)
    exact ⟨Matrix.reindex e e (H ⊗ₖ K), (hH.kronecker hK).reindex e e⟩

private theorem determinant_encoding (r p : ℕ) (hr : 0 < r) (hp : p < r ^ r)
    (H : Matrix (Fin r) (Fin r) ℤ) (hH : H.IsHadamard) :
    ∃ M : Matrix (Fin (3 * r)) (Fin (3 * r)) ℤ,
      (∀ i j, |M i j| ≤ 1) ∧ M.det = p := by
  -- The unit upper triangular system reads the base-r digits of p.
  let z : Fin r := ⟨0, hr⟩
  let v : Fin r → ℤ := fun i => (p / r ^ i.val : ℕ)
  let d : Fin r → ℕ := fun i => (p / r ^ i.val) % r
  let L : Matrix (Fin r) (Fin r) ℤ := fun i j =>
    (1 : Matrix (Fin r) (Fin r) ℤ) i j - if i.val + 1 = j.val then (r : ℤ) else 0
  have hHbound (i j : Fin r) : |H i j| ≤ 1 := by
    have h := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
    change H i j * H i j = 1 at h
    rw [abs_le]
    constructor <;> nlinarith
  have htri : L.IsUpperTriangular := by
    intro i j hij
    have hv : j.val < i.val := hij
    have hn : i ≠ j := by
      intro h
      subst j
      omega
    simp [L, Matrix.one_apply, hn, show i.val + 1 ≠ j.val by omega]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [L]
  have hLv : L *ᵥ v = fun i => (d i : ℤ) := by
    funext i
    let Q : Matrix (Fin r) (Fin r) ℤ := fun i j =>
      if i.val + 1 = j.val then (r : ℤ) else 0
    change ((1 - Q) *ᵥ v) i = (d i : ℤ)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change v i - (Q *ᵥ v) i = _
    have hQ : (Q *ᵥ v) i = (r : ℤ) * ((p / r ^ (i.val + 1) : ℕ) : ℤ) := by
      unfold Matrix.mulVec dotProduct
      by_cases hi : i.val + 1 < r
      · let j : Fin r := ⟨i.val + 1, hi⟩
        rw [Finset.sum_eq_single j]
        · simp [Q, j, v]
        · intro t _ ht
          have hne : i.val + 1 ≠ t.val := by
            intro h
            exact ht (Fin.ext h.symm)
          simp [Q, hne]
        · simp
      · have hlast : i.val + 1 = r := by have := i.isLt; omega
        have hz : p / r ^ (i.val + 1) = 0 := by rw [hlast]; exact Nat.div_eq_of_lt hp
        rw [hz, Nat.cast_zero, mul_zero]
        simp [Q, hlast, fun j : Fin r => ne_of_gt j.isLt]
    rw [hQ]
    have hdiv : p / r ^ (i.val + 1) = (p / r ^ i.val) / r := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv]
    change ((p / r ^ i.val : ℕ) : ℤ) - (r : ℤ) * (((p / r ^ i.val) / r : ℕ) : ℤ) =
      (((p / r ^ i.val) % r : ℕ) : ℤ)
    have hd : (((p / r ^ i.val) % r : ℕ) : ℤ) +
        (r : ℤ) * (((p / r ^ i.val) / r : ℕ) : ℤ) = ((p / r ^ i.val : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_add_div (p / r ^ i.val) r
    exact sub_eq_iff_eq_add.mpr hd.symm
  have hdet : (L.updateCol z (fun i => (d i : ℤ))).det = p := by
    rw [← hLv, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, hLdet, one_smul, Matrix.one_mulVec]
    simp [v, z]
  -- The two blocks encode the base multipliers and digits in the Schur complement.
  let B : Matrix (Fin r ⊕ Fin r) (Fin r) ℤ := fun k j =>
    match k with
    | .inl t => if hj : j.val = 0 then 0 else H ⟨j.val - 1, by have := j.isLt; omega⟩ t
    | .inr _ => if j.val = 0 then 1 else 0
  let C : Matrix (Fin r) (Fin r ⊕ Fin r) ℤ := fun i k =>
    match k with
    | .inl t => H i t
    | .inr t => if t.val < d i then -1 else 0
  let D : Matrix (Fin r) (Fin r) ℤ := fun i j =>
    if j.val = 0 then 0 else (1 : Matrix (Fin r) (Fin r) ℤ) i j
  have hD (i j : Fin r) : |D i j| ≤ 1 := by
    by_cases h : j.val = 0 <;> by_cases h' : i = j <;> simp [D, Matrix.one_apply, h, h']
  have hB (i : Fin r ⊕ Fin r) (j : Fin r) : |B i j| ≤ 1 := by
    cases i with
    | inl t =>
      by_cases h : j.val = 0
      · simp [B, h]
      · simpa [B, h] using hHbound ⟨j.val - 1, by have := j.isLt; omega⟩ t
    | inr t => by_cases h : j.val = 0 <;> simp [B, h]
  have hC (i : Fin r) (j : Fin r ⊕ Fin r) : |C i j| ≤ 1 := by
    cases j with
    | inl t => exact hHbound i t
    | inr t => by_cases h : t.val < d i <;> simp [C, h]
  have hpacked : D - C * B = L.updateCol z (fun i => (d i : ℤ)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases hj : j.val = 0
    · have hzero : j = z := Fin.ext hj
      have hs : (∑ t : Fin r, if t.val < d i then (-1 : ℤ) else 0) = -(d i : ℤ) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => if t < d i then (-1 : ℤ) else 0), ← Finset.sum_filter]
        have hlt : d i < r := Nat.mod_lt _ hr
        have hs : (Finset.range r).filter (fun t => t < d i) = Finset.range (d i) := by
          ext t
          simp
          omega
        rw [hs]
        simp
      simp [B, C, D, hzero, z, hs]
    · let j' : Fin r := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hne : j ≠ z := fun h => hj (congrArg Fin.val h)
      have horth := congrArg (fun A : Matrix (Fin r) (Fin r) ℤ => A i j') hH.mul_conjTranspose
      have horth' : (∑ t : Fin r, H i t * H j' t) =
          if i = j' then (r : ℤ) else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, mul_ite] using horth
      have hstep : i = j' ↔ i.val + 1 = j.val := by
        rw [Fin.ext_iff]
        change i.val = j.val - 1 ↔ _
        omega
      rw [Matrix.updateCol_ne hne]
      simp only [B, C, D, dif_neg hj, if_neg hj, mul_zero, Finset.sum_const_zero, add_zero]
      change (1 : Matrix (Fin r) (Fin r) ℤ) i j - (∑ t : Fin r, H i t * H j' t) = L i j
      rw [horth']
      simp only [L, hstep]
  let A : Matrix ((Fin r ⊕ Fin r) ⊕ Fin r) ((Fin r ⊕ Fin r) ⊕ Fin r) ℤ :=
    Matrix.fromBlocks 1 B C D
  have hA : A.det = p := by
    rw [Matrix.det_fromBlocks_one₁₁, hpacked, hdet]
  have habs (i j : (Fin r ⊕ Fin r) ⊕ Fin r) : |A i j| ≤ 1 := by
    rcases i with i | i <;> rcases j with j | j
    · by_cases h : i = j <;> simp [A, h]
    · exact hB i j
    · exact hC i j
    · exact hD i j
  let e : (Fin r ⊕ Fin r) ⊕ Fin r ≃ Fin (3 * r) :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by omega))
  exact ⟨A.submatrix e.symm e.symm, fun i j => habs _ _, by
    rw [Matrix.det_submatrix_equiv_self, hA]⟩

private theorem determinant_dimension (p : ℕ) (hp : 3 ≤ p) :
    ∃ m : ℕ, p < (2 ^ m) ^ (2 ^ m) ∧
      (3 * (2 ^ m : ℕ) : ℝ) ≤ 12 * Real.log p / Real.log (Real.log p) := by
  classical
  have hex : ∃ m : ℕ, p < (2 ^ m) ^ (2 ^ m) := by
    refine ⟨p, (Nat.lt_two_pow_self (n := p)).trans_le ?_⟩
    have hpow : 0 < 2 ^ p := by positivity
    calc
      2 ^ p = (2 ^ p) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hpow hpow
  -- The previous power of two controls the first admissible dimension.
  let m := Nat.find hex
  have hm : p < (2 ^ m) ^ (2 ^ m) := Nat.find_spec hex
  have hne : m ≠ 0 := by
    intro h
    simp [h] at hm
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨m, hm, ?_⟩
  let q : ℕ := 2 ^ s
  have hq : q ^ q ≤ p := by
    have hs' : s < m := by omega
    exact Nat.le_of_not_gt (Nat.find_min hex hs')
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by positivity : 0 < q)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy : 1 < Real.log p := by
    apply (Real.lt_log_iff_exp_lt hp').2
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hp)
  have hlogq : (q : ℝ) * Real.log q ≤ Real.log p := by
    have hqp : ((q : ℝ) ^ q) ≤ p := by exact_mod_cast hq
    have hh := Real.log_le_log (pow_pos hqpos _) hqp
    simpa [Real.log_pow] using hh
  have hlo : (q : ℝ) * Real.log (Real.log p) ≤ 2 * Real.log p := by
    have hroot : 0 ≤ Real.sqrt (Real.log p) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (Real.log p) * Real.sqrt (Real.log p) = Real.log p := by
      rw [← pow_two, Real.sq_sqrt (by linarith)]
    by_cases hb : (q : ℝ) ≤ Real.sqrt (Real.log p)
    · have hlog := Real.log_le_self hroot
      have hll : Real.log (Real.log p) ≤ 2 * Real.sqrt (Real.log p) := by
        rw [Real.log_sqrt (by linarith : 0 ≤ Real.log p)] at hlog
        linarith
      calc
        _ ≤ Real.sqrt (Real.log p) * (2 * Real.sqrt (Real.log p)) :=
          mul_le_mul hb hll (Real.log_pos hy).le hroot
        _ = 2 * (Real.sqrt (Real.log p) * Real.sqrt (Real.log p)) := by ring
        _ = _ := by rw [hsq]
    · have hlt := Real.log_le_log (Real.sqrt_pos.2 (by linarith : 0 < Real.log p)) (le_of_not_ge hb)
      rw [Real.log_sqrt (by linarith : 0 ≤ Real.log p)] at hlt
      have hh := mul_le_mul_of_nonneg_left (show Real.log (Real.log p) ≤ 2 * Real.log q by linarith)
        hqpos.le
      linarith
  have hdim : 2 ^ m = 2 * q := by rw [hs, pow_succ', show q = 2 ^ s from rfl]
  rw [hdim, Nat.cast_mul, Nat.cast_two]
  apply (le_div_iff₀ (Real.log_pos hy)).2
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_261481.main := by
  refine ⟨12, by norm_num, ?_⟩
  intro p _ hp
  obtain ⟨m, hm, hsize⟩ := determinant_dimension p hp
  obtain ⟨H, hH⟩ := sylvester_exists m
  obtain ⟨M, hM, hdet⟩ := determinant_encoding (2 ^ m) p (by positivity) hm H hH
  refine ⟨3 * (2 ^ m), ?_, M, fun i j => (hM i j).trans (by norm_num), hdet⟩
  push_cast
  simpa only [Nat.cast_pow, Nat.cast_two] using hsize
