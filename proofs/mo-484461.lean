import OMAStatements.S_mo_484461
open OMA.S_mo_484461
open Matrix Polynomial

namespace Mo484461

def ramp : ℕ → List ℕ
  | 0 => []
  | a + 1 => (a + 2) :: ramp a

lemma ramp_range (a : ℕ) :
    ramp a = (List.range a).reverse.map (fun i => i + 2) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [ramp, List.range_succ, List.reverse_append, ih]

@[simp] lemma ramp_length (a : ℕ) : (ramp a).length = a := by
  rw [ramp_range]
  simp

lemma ramp_get (a : ℕ) (d : List ℕ) (i : ℕ) (hi : i < a) :
    ((ramp a ++ d)[i]?).getD 0 = a + 1 - i := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    cases i with
    | zero => simp [ramp]
    | succ i =>
      change ((ramp a ++ d)[i]?).getD 0 = _
      rw [ih i (by omega)]
      omega

lemma ramp_shift (a : ℕ) (d : List ℕ) (i : ℕ) :
    (ramp a ++ d)[a + i]? = d[i]? := by
  rw [List.getElem?_append_right (by simp)]
  simp

def raw (c : List ℕ) (i j : ℕ) : ℤ :=
  if i ≤ j ∧ j < i + (getElem? c i).getD 0 then 1 else 0

noncomputable def ent (c : List ℕ) (i j : ℕ) : ℤ[X] :=
  X * C (raw c i j) + C (raw c j i)

noncomputable def trim (c : List ℕ) (i j : ℕ) : ℤ[X] :=
  ent c i j - if i = 0 ∧ j = 0 then X else 0

def df {R : Type*} [CommRing R] (f : ℕ → ℕ → R) (s n : ℕ) : R :=
  (Matrix.of (fun i j : Fin n => f (s + i.val) (s + j.val))).det

lemma df_expand {R : Type*} [CommRing R] (f : ℕ → ℕ → R)
    (s n : ℕ) (h : ∀ j, s < j → j < s + (n + 1) → f s j = 0) :
    df f s (n + 1) = f s s * df f (s + 1) n := by
  unfold df
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hz : (∑ i : Fin n,
      (-1 : R) ^ (i.succ : ℕ) *
        (Matrix.of (fun u v : Fin (n + 1) => f (s + u.val) (s + v.val))) 0 i.succ *
        ((Matrix.of (fun u v : Fin (n + 1) => f (s + u.val) (s + v.val))).submatrix
          Fin.succ i.succ.succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hh := i.isLt
    simp [h (s + (i.val + 1)) (by omega) (by omega)]
  rw [hz, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Matrix.of_apply]
  congr 1
  congr 1
  ext i j
  simp [Nat.add_assoc, Nat.add_comm 1]

lemma df_skip {R : Type*} [CommRing R] (f : ℕ → ℕ → R)
    (k n s : ℕ)
    (hd : ∀ i, s ≤ i → i < s + k → f i i = 1)
    (hz : ∀ i j, s ≤ i → i < s + k → i < j → j < s + (k + n) → f i j = 0) :
    df f s (k + n) = df f (s + k) n := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, df_expand f s (k + n) (by
      intro j hj hj'
      exact hz s j (by omega) (by omega) hj (by omega)),
      hd s (by omega) (by omega), one_mul]
    rw [ih (s + 1) (by intro i h₁ h₂; exact hd i (by omega) (by omega))
      (by intro i j h₁ h₂ h₃ h₄; exact hz i j (by omega) (by omega) h₃ (by omega))]
    rw [show s + 1 + k = s + (k + 1) by omega]

noncomputable def cut (a : ℕ) (c : List ℕ) (i j : ℕ) : ℤ[X] :=
  trim c i j - if 0 < j ∧ j ≤ a then X * trim c i 0 else 0

lemma df_cut (a : ℕ) (c : List ℕ) (n : ℕ) :
    df (cut a c) 0 n = df (trim c) 0 n := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of (fun i j => trim c i.val j.val)
  let B : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of (fun i j =>
    if i.val = 0 ∧ (0 < j.val ∧ j.val ≤ a) then X else 0)
  have he : A * (1 - B) = Matrix.of (fun i j => cut a c i.val j.val) := by
    rw [mul_sub, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, cut, A]
    congr 1
    rw [Matrix.mul_apply]
    by_cases hj : 0 < j.val ∧ j.val ≤ a
    · let z : Fin n := ⟨0, by have := j.isLt; omega⟩
      rw [if_pos hj, Finset.sum_eq_single z]
      · simp [B, hj, z, mul_comm]
      · intro b _ hb
        have h : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [B, h]
      · simp
    · simp [B, hj]
  have ht : (1 - B).IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have h : i.val ≠ 0 := by omega
    simp [Matrix.sub_apply, B, h, show i ≠ j from ne_of_gt hij]
  have hd : (1 - B).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    apply Finset.prod_eq_one
    intro i hi
    by_cases h : i.val = 0 <;> simp [Matrix.sub_apply, B, h]
  simpa only [df, Nat.zero_add, Matrix.det_mul, hd, mul_one, A] using
    (congrArg Matrix.det he).symm

lemma raw_below (c : List ℕ) {i j : ℕ} (h : j < i) : raw c i j = 0 := by
  simp [raw, Nat.not_le_of_lt h]

lemma raw_ramp (a : ℕ) (d : List ℕ) {i : ℕ} (j : ℕ) (h : i < a) :
    raw (ramp a ++ d) i j = if i ≤ j ∧ j ≤ a then 1 else 0 := by
  unfold raw
  rw [ramp_get a d i h]
  simp only [show i ≤ j ∧ j < i + (a + 1 - i) ↔ i ≤ j ∧ j ≤ a by omega]

lemma raw_shift (a : ℕ) (d : List ℕ) (i j : ℕ) :
    raw (ramp a ++ d) (a + i) (a + j) = raw d i j := by
  unfold raw
  rw [ramp_shift]
  simp only [show a + i ≤ a + j ∧ a + j < a + i + (getElem? d i).getD 0 ↔
    i ≤ j ∧ j < i + (getElem? d i).getD 0 by omega]

lemma trim_first {a : ℕ} (ha : 0 < a) (d : List ℕ) (i : ℕ) :
    trim (ramp a ++ d) i 0 = if i ≤ a then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [trim, ent, raw_ramp a d 0 ha]
  · have hip : 0 < i := by omega
    rw [trim, ent, raw_below _ hip, raw_ramp a d i ha]
    by_cases h : i ≤ a <;> simp [hi, h]

lemma cut_diag {a : ℕ} (d : List ℕ) {i : ℕ} (hi : i < a) :
    cut a (ramp a ++ d) i i = 1 := by
  have ha : 0 < a := by omega
  rw [cut, trim_first ha]
  have hia : i ≤ a := by omega
  by_cases h : i = 0
  · subst i
    simp [trim, ent, raw_ramp a d 0 ha]
  · have hp : 0 < i := by omega
    simp [trim, ent, raw_ramp a d i hi, h, hp, hia]

lemma cut_zero {a : ℕ} (d : List ℕ) {i j : ℕ} (hi : i < a) (hij : i < j) :
    cut a (ramp a ++ d) i j = 0 := by
  have ha : 0 < a := by omega
  have hj : 0 < j := by omega
  have hja : j ≠ 0 := by omega
  have hia : i ≤ a := by omega
  rw [cut, trim_first ha]
  by_cases h : j ≤ a <;>
    simp [trim, ent, raw_ramp a d j hi, raw_below _ hij, hij.le, hja, hj, hia, h]

lemma cut_shift {a : ℕ} (ha : 0 < a) (d : List ℕ) (i j : ℕ) :
    cut a (ramp a ++ d) (a + i) (a + j) = trim d i j := by
  rw [cut, trim_first ha]
  have hp : a + i ≠ 0 := by omega
  have hq : 0 < a + j := by omega
  have hi : a + i ≤ a ↔ i = 0 := by omega
  have hj : a + j ≤ a ↔ j = 0 := by omega
  simp only [trim, ent, raw_shift, hp, false_and, if_false, sub_zero, hq, true_and, hi, hj]
  by_cases hi' : i = 0 <;> by_cases hj' : j = 0 <;>
    simp [hi', hj']

lemma trim_ramp (a : ℕ) (d : List ℕ) :
    df (trim (ramp a ++ d)) 0 (ramp a ++ d).length =
      df (trim d) 0 d.length := by
  cases a with
  | zero => rfl
  | succ a =>
    have ha : 0 < a + 1 := by omega
    simp only [List.length_append, ramp_length]
    rw [← df_cut, df_skip _ (a + 1) d.length 0
      (by intro i _ hi; exact cut_diag d (by omega))
      (by intro i j _ hi hij _; exact cut_zero d (by omega) hij)]
    simp only [Nat.zero_add, df, cut_shift ha]

lemma df_delta {R : Type*} [CommRing R] (f : ℕ → ℕ → R) (x : R) (n : ℕ) :
    df f 0 (n + 1) =
      df (fun i j => f i j - if i = 0 ∧ j = 0 then x else 0) 0 (n + 1) +
        x * df f 1 n := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i j => f i.val j.val)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i j =>
    f i.val j.val - if i.val = 0 ∧ j.val = 0 then x else 0)
  have hm (j : Fin (n + 1)) : B.submatrix Fin.succ j.succAbove =
      A.submatrix Fin.succ j.succAbove := by
    ext i k
    simp [A, B]
  have h0 : B 0 0 = A 0 0 - x := by simp [A, B]
  have hs (j : Fin n) : B 0 j.succ = A 0 j.succ := by simp [A, B]
  have hminor : (A.submatrix Fin.succ (Fin.succAbove (0 : Fin (n + 1)))).det = df f 1 n := by
    unfold df
    congr 1
    ext i j
    simp [A, Nat.add_comm]
  simp only [df, Nat.zero_add]
  change A.det = B.det + x * df f 1 n
  rw [Matrix.det_succ_row_zero A, Matrix.det_succ_row_zero B,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hm, h0, hs, Fin.val_zero, pow_zero, one_mul, hminor]
  ring

lemma raw_cons (a : ℕ) (d : List ℕ) (i j : ℕ) :
    raw (a :: d) (1 + i) (1 + j) = raw d i j := by
  unfold raw
  rw [show getElem? (a :: d) (1 + i) = getElem? d i by
    rw [Nat.add_comm]; rfl]
  simp only [show 1 + i ≤ 1 + j ∧ 1 + j < 1 + i + (getElem? d i).getD 0 ↔
    i ≤ j ∧ j < i + (getElem? d i).getD 0 by omega]

lemma df_ent_cons (a : ℕ) (d : List ℕ) :
    df (ent (a :: d)) 0 (a :: d).length =
      df (trim (a :: d)) 0 (a :: d).length + X * df (ent d) 0 d.length := by
  have h : df (ent (a :: d)) 1 d.length = df (ent d) 0 d.length := by
    simp [df, ent, raw_cons]
  rw [← h]
  exact df_delta (ent (a :: d)) X d.length

lemma series_pos (b : List ℕ) (x : ℕ) (hx : x ∈ series b) : 0 < x := by
  simp only [series, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨a, ha, i, hi, rfl⟩ | rfl <;> omega

lemma trim_series (b : List ℕ) :
    df (trim (series b)) 0 (series b).length = 1 := by
  induction b with
  | nil =>
    change df (trim [1]) 0 (0 + 1) = 1
    rw [df_expand _ 0 0 (by omega)]
    have he : df (trim [1]) 1 0 = 1 := Matrix.det_isEmpty
    rw [he, mul_one]
    simp [trim, ent, raw]
  | cons a b ih =>
    have h : series (a :: b) = ramp a ++ series b := by
      simp [series, ramp_range, List.append_assoc]
    rw [h, trim_ramp, ih]

lemma cartan_raw (c : List ℕ) (i j : Fin c.length) :
    cartan c i j = raw c i.val j.val := by
  simp [cartan, raw]

lemma cartan_det (c : List ℕ) (hc : ∀ x ∈ c, 0 < x) : (cartan c).det = 1 := by
  have ht : (cartan c).IsUpperTriangular := by
    intro i j h
    exact (cartan_raw c i j).trans (raw_below c h)
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i hi
  have hh : 0 < c.get i := hc _ (List.get_mem _ _)
  simpa [cartan] using (Nat.ne_of_gt hh)

lemma df_charpoly (c : List ℕ) (hc : ∀ x ∈ c, 0 < x) :
    (coxeter c).charpoly = df (ent c) 0 c.length := by
  let D := (cartan c).map (C : ℤ →+* ℤ[X])
  have hd : D.det = 1 := by
    change ((C : ℤ →+* ℤ[X]).mapMatrix (cartan c)).det = 1
    rw [← RingHom.map_det, cartan_det c hc, map_one]
  have hu : IsUnit (cartan c).det := by rw [cartan_det c hc]; exact isUnit_one
  have hm : (cartan c) * coxeter c = -(cartan c).transpose := by
    rw [coxeter, mul_neg, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  have hp : D * (coxeter c).map (C : ℤ →+* ℤ[X]) =
      -((cartan c).transpose.map (C : ℤ →+* ℤ[X])) := by
    dsimp [D]
    rw [← Matrix.map_mul, hm, Matrix.map_neg]
    exact map_neg (C : ℤ →+* ℤ[X])
  have he : D * (coxeter c).charmatrix =
      Matrix.of (fun i j : Fin c.length => ent c i.val j.val) := by
    change D * (Matrix.diagonal (fun _ => X) - (coxeter c).map (C : ℤ →+* ℤ[X])) = _
    rw [mul_sub, hp, sub_neg_eq_add]
    ext i j
    simp [Matrix.mul_diagonal, D, ent, cartan_raw, mul_comm]
  simpa only [Matrix.charpoly, df, Nat.zero_add, Matrix.det_mul, hd, one_mul]
    using congrArg Matrix.det he

end Mo484461

open Mo484461

theorem OMA.solution : type_of% @OMA.S_mo_484461.main := by
  intro b hb
  have hp := series_pos b
  have ht : ∀ x ∈ (series b).tail, 0 < x := by
    intro x hx
    exact hp x (List.mem_of_mem_tail hx)
  rw [df_charpoly _ hp, df_charpoly _ ht]
  have htrim := trim_series b
  have hn : series b ≠ [] := by simp [series]
  cases h : series b with
  | nil => exact (hn h).elim
  | cons a d =>
    rw [h] at htrim
    rw [df_ent_cons, htrim]
    rfl
