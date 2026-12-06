import OMAStatements.S_mo_245140
import Mathlib

/-!
# Proof of weighted cyclic displacement generator identities and query lower bound

We prove all parts of `OMA.S_mo_245140.main`:
1. Zero weights yield zero displacement for every matrix `X`.
2. Any adaptive matrix-access algorithm `Access m n` computing `X ↦ X *ᵥ 1` on zero-displacement
   matrices must make at least `m * n` queries on input `0`, since any unqueried entry can be
   perturbed by a single-entry matrix without changing `T.output`.
3. For general weights `w, z` with `A = weighted w`, `B = weighted z`, `β = ∏ j, z j`,
   `γ = (∏ i, w i)^(n / gcd m n)`, `h = m / gcd m n`:
   - `A^n - β • 1` is invertible iff `γ - β^h ≠ 0` (using `A^(n*h) = γ • 1`, the geometric
     resolvent identity for `←`, and an explicit eigenvector `v` or zero column for `→`).
   - When `γ - β^h ≠ 0` and `A*X - X*B = ∑ l, vecMulVec (g l) (f l)`, multiplying by
     `resolventPoly (A^n) β γ h` after telescoping `A^n * X - X * B^n` reconstructs `X *ᵥ x`.
   - Columnwise cyclic displacement identities prove the `columnFrom` recurrence and the unrolled
     `arcWeight` identity by induction on `k`.
-/

namespace OMA.S_mo_245140

open Matrix Finset Fin.NatCast

section Helpers

lemma access_output_eq_zero_of_queries {m n : ℕ} (T : Access m n) (X : Mat m n)
    (hX : ∀ p ∈ T.queries 0, X p.1 p.2 = 0) :
    T.output X = T.output 0 := by
  induction T with
  | stop v => rfl
  | read i j branch ih =>
    simp only [Access.queries] at hX
    have hij : X i j = 0 := hX (i, j) (List.Mem.head _)
    simp only [Access.output, hij, Matrix.zero_apply]
    exact ih 0 (fun p hp => hX p (List.Mem.tail _ hp))

lemma query_lower_bound {m n : ℕ} [NeZero m] [NeZero n] (T : Access m n)
    (hT : ∀ X : Mat m n,
      weighted (fun _ : Fin m => (0 : ℂ)) * X - X * weighted (fun _ : Fin n => (0 : ℂ)) = 0 →
      T.output X = X *ᵥ (fun _ => 1)) :
    m * n ≤ (T.queries 0).length := by
  by_contra hlt
  have hlt' : (T.queries 0).length < m * n := lt_of_not_ge hlt
  have hcard : (T.queries 0).toFinset.card < Fintype.card (Fin m × Fin n) := by
    calc
      (T.queries 0).toFinset.card ≤ (T.queries 0).length := List.toFinset_card_le _
      _ < m * n := hlt'
      _ = Fintype.card (Fin m × Fin n) := by simp [Fintype.card_prod]
  have hne : ((Finset.univ : Finset (Fin m × Fin n)) \ (T.queries 0).toFinset).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ] at hle
    omega
  rcases hne with ⟨⟨i₀, j₀⟩, hij⟩
  have hnotmem : (i₀, j₀) ∉ T.queries 0 := by
    intro hmem
    exact (Finset.mem_sdiff.mp hij).2 (List.mem_toFinset.mpr hmem)
  let X : Mat m n := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
  have hX_zero : ∀ p ∈ T.queries 0, X p.1 p.2 = 0 := by
    intro p hp
    simp only [X]
    split_ifs with h
    · exfalso
      apply hnotmem
      rcases p with ⟨i, j⟩
      have hi : i = i₀ := h.1
      have hj : j = j₀ := h.2
      subst hi hj
      exact hp
    · rfl
  have hzero_disp : ∀ Y : Mat m n,
      weighted (fun _ : Fin m => (0 : ℂ)) * Y - Y * weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by
    intro Y
    have hw0 : weighted (fun _ : Fin m => (0 : ℂ)) = 0 := by ext i j; simp [weighted]
    have hz0 : weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by ext i j; simp [weighted]
    rw [hw0, hz0, Matrix.zero_mul, Matrix.mul_zero, sub_self]
  have houtX : T.output X = X *ᵥ (fun _ => 1) := hT X (hzero_disp X)
  have hout0 : T.output 0 = (0 : Mat m n) *ᵥ (fun _ => 1) := hT 0 (hzero_disp 0)
  have heq := access_output_eq_zero_of_queries T X hX_zero
  rw [houtX, hout0, Matrix.zero_mulVec] at heq
  have hval := congrFun heq i₀
  simp only [Matrix.mulVec, dotProduct, X, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single j₀] at hval
  · simp at hval
  · intro j _ hj
    simp [hj]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

lemma arcWeight_zero {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) :
    arcWeight w j 0 = 1 := by
  simp [arcWeight]

lemma arcWeight_succ_left {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k : ℕ) :
    arcWeight w j (k + 1) = w j * arcWeight w (j + 1) k := by
  unfold arcWeight
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  abel

lemma arcWeight_succ_right {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k : ℕ) :
    arcWeight w j (k + 1) = arcWeight w j k * w (j + (k : Fin n)) := by
  unfold arcWeight
  exact Finset.prod_range_succ _ _

lemma weighted_pow_apply {m : ℕ} [NeZero m] (w : Fin m → ℂ) (k : ℕ) (i j : Fin m) :
    ((weighted w) ^ k) i j = if i = j + (k : Fin m) then arcWeight w j k else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, add_zero, arcWeight_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum : ∑ l : Fin m, ((weighted w) ^ k) i l * weighted w l j =
        ((weighted w) ^ k) i (j + 1) * w j := by
      rw [Finset.sum_eq_single (j + 1)]
      · simp [weighted]
      · intro l _ hl
        simp [weighted, hl]
      · intro hl
        exact absurd (Finset.mem_univ (j + 1)) hl
    rw [hsum, ih i (j + 1), arcWeight_succ_left]
    have hidx : j + 1 + (k : Fin m) = j + ((k + 1 : ℕ) : Fin m) := by
      simp only [Nat.cast_succ]
      abel
    rw [hidx]
    split_ifs <;> ring

lemma arcWeight_self {m : ℕ} [NeZero m] (w : Fin m → ℂ) (j : Fin m) :
    arcWeight w j m = ∏ i : Fin m, w i := by
  unfold arcWeight
  rw [← Fin.prod_univ_eq_prod_range (fun t : ℕ => w (j + (t : Fin m))) m]
  have hcongr : (∏ t : Fin m, w (j + ((t.1 : ℕ) : Fin m))) = ∏ t : Fin m, w (j + t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    simp
  rw [hcongr]
  exact Fintype.prod_equiv (Equiv.addLeft j) _ _ fun _ => rfl

lemma natCast_self_fin (m : ℕ) [NeZero m] : (m : Fin m) = 0 := by
  ext
  simp

lemma weighted_pow_self {m : ℕ} [NeZero m] (w : Fin m → ℂ) :
    (weighted w) ^ m = (∏ i : Fin m, w i) • (1 : Mat m m) := by
  ext i j
  rw [weighted_pow_apply, natCast_self_fin, add_zero, arcWeight_self,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

lemma weighted_pow_cycle {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) :
    ((weighted w) ^ n) ^ (m / m.gcd n) = (∏ i : Fin m, w i) ^ (n / m.gcd n) • (1 : Mat m m) := by
  let g := m.gcd n
  have hmh : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hnq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hexp : n * (m / g) = m * (n / g) := by
    calc
      n * (m / g) = (g * (n / g)) * (m / g) := by rw [← hnq]
      _ = (g * (m / g)) * (n / g) := by ring
      _ = m * (n / g) := by rw [← hmh]
  rw [← pow_mul, hexp, pow_mul, weighted_pow_self, smul_pow, one_pow]

lemma geom_mul_left {m : ℕ} (C : Mat m m) (β : ℂ) (h : ℕ) :
    (C - β • 1) * (∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j) = C ^ h - β ^ h • 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range h, β ^ (h - j) • C ^ j =
        β • ∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j < h := Finset.mem_range.mp hj
      have hexp : h - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_smul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    rw [hsum, Matrix.mul_add, Matrix.mul_smul, ih]
    have hsub : (C - β • 1) * C ^ h = C ^ (h + 1) - β • C ^ h := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, pow_succ']
    rw [hsub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      pow_succ]
    ring

lemma geom_mul_right {m : ℕ} (C : Mat m m) (β : ℂ) (h : ℕ) :
    (∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j) * (C - β • 1) = C ^ h - β ^ h • 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range h, β ^ (h - j) • C ^ j =
        β • ∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j < h := Finset.mem_range.mp hj
      have hexp : h - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_smul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    rw [hsum, Matrix.add_mul, Matrix.smul_mul, ih]
    have hsub : C ^ h * (C - β • 1) = C ^ (h + 1) - β • C ^ h := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, pow_succ]
    rw [hsub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      pow_succ]
    ring

lemma det_isUnit_iff_noncollision {m n : ℕ} [NeZero m] [NeZero n]
    (w : Fin m → ℂ) (z : Fin n → ℂ) :
    let A := weighted w
    let β := ∏ j, z j
    let γ := (∏ i, w i) ^ (n / m.gcd n)
    let h := m / m.gcd n
    IsUnit (A ^ n - β • 1).det ↔ γ - β ^ h ≠ 0 := by
  intro A β γ h
  have hCh : (A ^ n) ^ h = γ • (1 : Mat m m) := weighted_pow_cycle w
  constructor
  · intro hunit hzero
    have hγ : γ = β ^ h := sub_eq_zero.mp hzero
    by_cases hβ : β = 0
    · have hh_pos : 0 < h := Nat.div_pos (Nat.gcd_le_left n (NeZero.pos m)) (Nat.gcd_pos_of_pos_left n (NeZero.pos m))
      have hγ0 : γ = 0 := by rw [hγ, hβ, zero_pow (Nat.ne_of_gt hh_pos)]
      have hq_pos : 0 < n / m.gcd n :=
        Nat.div_pos (Nat.gcd_le_right m (NeZero.pos n)) (Nat.gcd_pos_of_pos_right m (NeZero.pos n))
      have hprod0 : ∏ i : Fin m, w i = 0 := by
        by_contra hne0
        exact pow_ne_zero (n / m.gcd n) hne0 hγ0
      rw [Finset.prod_eq_zero_iff] at hprod0
      rcases hprod0 with ⟨i₀, _, hi₀⟩
      have hA_col : ∀ i, A i i₀ = 0 := by
        intro i
        simp [A, weighted, hi₀]
      have hAdet : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i₀ hA_col
      have hAn_det : (A ^ n - β • 1).det = 0 := by
        rw [hβ, zero_smul, sub_zero, Matrix.det_pow, hAdet, zero_pow (NeZero.ne n)]
      rw [hAn_det] at hunit
      exact isUnit_iff_ne_zero.mp hunit rfl
    · let C := A ^ n
      let e₀ : Fin m → ℂ := Pi.single 0 1
      let v : Fin m → ℂ := ∑ k ∈ Finset.range h, β ^ (h - 1 - k) • ((C ^ k) *ᵥ e₀)
      have hCv : (C - β • 1) *ᵥ v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hCmul : C *ᵥ v =
            ∑ k ∈ Finset.range h, β ^ (h - 1 - k) • ((C ^ (k + 1)) *ᵥ e₀) := by
          simp only [v, Matrix.mulVec_sum, Matrix.mulVec_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ', Matrix.mulVec_mulVec]
        have hh_pos : 0 < h :=
          Nat.div_pos (Nat.gcd_le_left n (NeZero.pos m)) (Nat.gcd_pos_of_pos_left n (NeZero.pos m))
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh_pos) with ⟨h', hh'⟩
        have hsplit1 : C *ᵥ v =
            (∑ k ∈ Finset.range h', β ^ (h - 1 - k) • ((C ^ (k + 1)) *ᵥ e₀)) +
              (C ^ h) *ᵥ e₀ := by
          rw [hCmul, hh', Finset.sum_range_succ]
          simp
        have hsplit2 : β • v =
            β ^ h • e₀ +
              ∑ k ∈ Finset.range h', β ^ (h - 1 - k) • ((C ^ (k + 1)) *ᵥ e₀) := by
          simp only [v, hh', Finset.sum_range_succ']
          rw [smul_add, add_comm]
          congr 1
          · rw [smul_smul, ← pow_succ']
            simp only [Nat.succ_sub_one, Nat.sub_zero, pow_zero, Matrix.one_mulVec]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : k < h' := Finset.mem_range.mp hk
            rw [smul_smul, ← pow_succ']
            congr 2
            omega
        rw [hsplit1, hsplit2, hCh, hγ, Matrix.smul_mulVec, Matrix.one_mulVec]
        abel
      have hv0_ne : v 0 ≠ 0 := by
        have hv0 : v 0 = ∑ k ∈ Finset.range h, β ^ (h - 1 - k) * ((C ^ k) 0 0) := by
          simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            e₀]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hj
            exact absurd (Finset.mem_univ 0) hj
        have hCk_zero : ∀ k ∈ Finset.range h,
            β ^ (h - 1 - k) * ((C ^ k) 0 0) = if k = 0 then β ^ (h - 1) else 0 := by
          intro k hk
          have hkh : k < h := Finset.mem_range.mp hk
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · rw [if_neg hk0]
            have hCkp : (C ^ k) 0 0 = 0 := by
              change ((A ^ n) ^ k) 0 0 = 0
              rw [← pow_mul, weighted_pow_apply]
              have hne : (0 : Fin m) ≠ (0 : Fin m) + ((n * k : ℕ) : Fin m) := by
                intro hEq
                rw [zero_add] at hEq
                have hval := congrArg Fin.val hEq
                simp only [Fin.val_zero, Fin.val_natCast] at hval
                have hdvd : m ∣ n * k := Nat.dvd_of_mod_eq_zero hval.symm
                let g := m.gcd n
                have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n (NeZero.pos m)
                have hcop : Nat.Coprime h (n / g) := Nat.coprime_div_gcd_div_gcd hg_pos
                have hmh : m = g * h := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
                have hnq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
                have hdvd2 : g * h ∣ g * ((n / g) * k) := by
                  rw [← hmh, ← mul_assoc, ← hnq]
                  exact hdvd
                have hdvd3 : h ∣ (n / g) * k := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd2
                have hdvd4 : h ∣ k := hcop.dvd_of_dvd_mul_left hdvd3
                exact hk0 (Nat.eq_zero_of_dvd_of_lt hdvd4 hkh)
              rw [if_neg hne]
            rw [hCkp, mul_zero]
        rw [hv0, Finset.sum_congr rfl hCk_zero, Finset.sum_ite_eq']
        have hh_pos : 0 < h :=
          Nat.div_pos (Nat.gcd_le_left n (NeZero.pos m)) (Nat.gcd_pos_of_pos_left n (NeZero.pos m))
        rw [if_pos (Finset.mem_range.mpr hh_pos)]
        exact pow_ne_zero _ hβ
      have hv_zero : v = 0 := by
        calc
          v = (1 : Mat m m) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = ((C - β • 1)⁻¹ * (C - β • 1)) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hunit]
          _ = (C - β • 1)⁻¹ *ᵥ ((C - β • 1) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hCv, Matrix.mulVec_zero]
      exact hv0_ne (by simp [hv_zero])
  · intro hne
    have hmul : (A ^ n - β • 1) * resolventPoly (A ^ n) β γ h = 1 := by
      unfold resolventPoly
      rw [Matrix.mul_smul, geom_mul_left, hCh, ← sub_smul, inv_smul_smul₀ hne]
    have hdet : (A ^ n - β • 1).det * (resolventPoly (A ^ n) β γ h).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet

lemma disp_pow {m n : ℕ} (A : Mat m m) (B : Mat n n) (X : Mat m n) (k : ℕ) :
    A ^ k * X - X * B ^ k =
      ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A * X - X * B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hleft : A ^ (k + 1) * X - X * B ^ (k + 1) =
        A * (A ^ k * X - X * B ^ k) + (A * X - X * B) * B ^ k := by
      rw [pow_succ', pow_succ']
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hleft, ih, Matrix.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      simp only [hexp, pow_succ', Matrix.mul_assoc]
    · simp

lemma vecMulVec_mulVec {m n : ℕ} (u : Fin m → ℂ) (v y : Fin n → ℂ) :
    Matrix.vecMulVec u v *ᵥ y = (v ⬝ᵥ y) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

lemma col_mul_weighted {m n : ℕ} [NeZero n] (X : Mat m n) (z : Fin n → ℂ) (j : Fin n) :
    col (X * weighted z) j = z j • col X (j + 1) := by
  ext i
  simp only [col, Matrix.mul_apply, weighted, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j + 1)]
  · simp [mul_comm]
  · intro l _ hl
    simp [hl]
  · intro hl
    exact absurd (Finset.mem_univ (j + 1)) hl

lemma col_mul_left {m n : ℕ} (A : Mat m m) (X : Mat m n) (j : Fin n) :
    col (A * X) j = A *ᵥ col X j := by
  ext i
  simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma col_sub {m n : ℕ} (X Y : Mat m n) (j : Fin n) :
    col (X - Y) j = col X j - col Y j := rfl

lemma disp_col_rel {m n : ℕ} [NeZero n] (A : Mat m m) (z : Fin n → ℂ) (X F : Mat m n)
    (hF : A * X - X * weighted z = F) (k : ℕ) :
    z (k : Fin n) • col X ((k + 1 : ℕ) : Fin n) = A *ᵥ col X (k : Fin n) - col F (k : Fin n) := by
  have hcol := congrArg (fun M => col M (k : Fin n)) hF
  rw [col_sub, col_mul_left, col_mul_weighted] at hcol
  have hidx : (k : Fin n) + 1 = ((k + 1 : ℕ) : Fin n) := by
    simp [Nat.cast_succ]
  rw [hidx] at hcol
  ext i
  have hi := congrFun hcol i
  simp only [Pi.sub_apply] at hi ⊢
  linear_combination -hi

end Helpers

theorem main_proof : ∀ (m n : ℕ) [NeZero m] [NeZero n],
    (∀ X : Mat m n, weighted (fun _ : Fin m => (0:ℂ)) * X -
      X * weighted (fun _ : Fin n => (0:ℂ)) = 0) ∧
    (∀ T : Access m n, (∀ X : Mat m n,
      weighted (fun _ : Fin m => (0:ℂ)) * X - X * weighted (fun _ : Fin n => (0:ℂ)) = 0 →
      T.output X = X *ᵥ (fun _ => 1)) → m*n ≤ (T.queries 0).length) ∧
    (∀ (w : Fin m → ℂ) (z : Fin n → ℂ),
      let A := weighted w
      let B := weighted z
      let β := ∏ j, z j
      let γ := (∏ i, w i)^(n/m.gcd n)
      let h := m/m.gcd n
      (IsUnit (A^n - β • 1).det ↔ γ-β^h ≠ 0) ∧
      (∀ (r : ℕ) (g : Fin r → Fin m → ℂ) (f : Fin r → Fin n → ℂ)
        (X : Mat m n) (x : Fin n → ℂ),
        A*X-X*B=∑ l, Matrix.vecMulVec (g l) (f l) → γ-β^h ≠ 0 →
        X *ᵥ x = resolventPoly (A^n) β γ h *ᵥ
          (∑ j ∈ Finset.range n, ∑ l, ((f l) ⬝ᵥ ((B^j) *ᵥ x)) • ((A^(n-1-j)) *ᵥ g l))) ∧
      (∀ (X F : Mat m n) (side : Fin n → Fin m → ℂ),
        A*X-X*B=F → side 0=col X 0 →
        (∀ j : Fin n, z j=0 → side (j+1)=col X (j+1)) →
        ∀ k : ℕ, columnFrom A z F side k = col X (k : Fin n)) ∧
      (∀ (X F : Mat m n), A*X-X*B=F → ∀ k : ℕ,
        arcWeight z 0 k • col X (k : Fin n) =
          (A^k) *ᵥ col X 0 -
          ∑ j ∈ Finset.range k, arcWeight z 0 j • ((A^(k-1-j)) *ᵥ col F (j : Fin n)))) := by
  intro m n hm hn
  refine ⟨?_, ?_, ?_⟩
  · intro X
    have hw0 : weighted (fun _ : Fin m => (0 : ℂ)) = 0 := by ext i j; simp [weighted]
    have hz0 : weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by ext i j; simp [weighted]
    simp [hw0, hz0]
  · exact query_lower_bound
  · intro w z
    dsimp only
    refine ⟨det_isUnit_iff_noncollision w z, ?_, ?_, ?_⟩
    · intro r g f X x hF hne
      have hres_inv : resolventPoly (weighted w ^ n) (∏ j, z j)
          ((∏ i, w i) ^ (n / m.gcd n)) (m / m.gcd n) * (weighted w ^ n - (∏ j, z j) • 1) = 1 := by
        unfold resolventPoly
        rw [Matrix.smul_mul, geom_mul_right, weighted_pow_cycle w, ← sub_smul, inv_smul_smul₀ hne]
      have hBn : weighted z ^ n = (∏ j, z j) • (1 : Mat n n) := weighted_pow_self z
      have hdisp_raw := disp_pow (weighted w) (weighted z) X n
      rw [hF, hBn, Matrix.mul_smul, Matrix.mul_one] at hdisp_raw
      have hdisp : (weighted w ^ n - (∏ j, z j) • 1) * X =
          ∑ j ∈ Finset.range n, weighted w ^ (n - 1 - j) * (∑ l, Matrix.vecMulVec (g l) (f l)) *
            weighted z ^ j := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        exact hdisp_raw
      have hmulx : (weighted w ^ n - (∏ j, z j) • 1) *ᵥ (X *ᵥ x) =
          ∑ j ∈ Finset.range n, ∑ l,
            (f l ⬝ᵥ (weighted z ^ j *ᵥ x)) • (weighted w ^ (n - 1 - j) *ᵥ g l) := by
        rw [Matrix.mulVec_mulVec, hdisp, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          vecMulVec_mulVec, Matrix.mulVec_smul]
      calc
        X *ᵥ x = (1 : Mat m m) *ᵥ (X *ᵥ x) := (Matrix.one_mulVec _).symm
        _ = (resolventPoly (weighted w ^ n) (∏ j, z j) ((∏ i, w i) ^ (n / m.gcd n))
              (m / m.gcd n) * (weighted w ^ n - (∏ j, z j) • 1)) *ᵥ (X *ᵥ x) := by
          rw [hres_inv]
        _ = resolventPoly (weighted w ^ n) (∏ j, z j) ((∏ i, w i) ^ (n / m.gcd n))
              (m / m.gcd n) *ᵥ ((weighted w ^ n - (∏ j, z j) • 1) *ᵥ (X *ᵥ x)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = _ := by rw [hmulx]
    · intro X F side hF h0 hside k
      induction k with
      | zero => simpa [columnFrom] using h0
      | succ k ih =>
        unfold columnFrom
        split_ifs with hz
        · have hidx : (k : Fin n) + 1 = ((k + 1 : ℕ) : Fin n) := by simp [Nat.cast_succ]
          rw [← hidx]
          exact hside (k : Fin n) hz
        · rw [ih, ← disp_col_rel (weighted w) z X F hF k, inv_smul_smul₀ hz]
    · intro X F hF k
      induction k with
      | zero => simp [arcWeight_zero]
      | succ k ih =>
        have harc : arcWeight z 0 (k + 1) = arcWeight z 0 k * z (k : Fin n) := by
          rw [arcWeight_succ_right, zero_add]
        rw [harc, mul_smul, disp_col_rel (weighted w) z X F hF k, smul_sub, ← Matrix.mulVec_smul,
          ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
          Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
          sub_sub]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - 1 - j + 1 = k - j := by omega
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', hexp]

end OMA.S_mo_245140

theorem OMA.solution : type_of% @OMA.S_mo_245140.main :=
  OMA.S_mo_245140.main_proof
