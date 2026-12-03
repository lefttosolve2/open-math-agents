import OMAStatements.S_arxiv_2403_03754

open Matrix Finset Polynomial OMA.S_arxiv_2403_03754

namespace OMA.X_arxiv_2403_03754

abbrev P := ℤ[X]

noncomputable def geometric (j : ℕ) : P := (1 - X) * X ^ j

noncomputable def initialProduct (n k : ℕ) : Matrix (Fin n) (Fin n) P :=
  ((List.range k).map (fun l => sigma n (l + 1))).prod

noncomputable def prefixEntry {n : ℕ} (k : ℕ) (i j : Fin n) : P :=
  if (i : ℕ) = 0 then
    if (j : ℕ) < k then geometric j else if (j : ℕ) = k then X ^ k else 0
  else if (i : ℕ) ≤ k then
    if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
  else if (j : ℕ) = (i : ℕ) then 1 else 0

lemma apply_sigma {n k : ℕ} (hk : k + 1 < n) (B : Matrix (Fin n) (Fin n) P)
    (i j : Fin n) :
    (B * sigma n (k + 1)) i j =
      if (j : ℕ) = k then
        B i ⟨k, by omega⟩ * (1 - X) + B i ⟨k + 1, hk⟩
      else if (j : ℕ) = k + 1 then B i ⟨k, by omega⟩ * X else B i j := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) = k
  · rw [if_pos hj]
    have h (l : Fin n) :
        sigma n (k + 1) l j = (if l = a then 1 - X else 0) +
          (if l = b then 1 else 0) := by
      have ha : l = a ↔ (l : ℕ) = k := Fin.ext_iff
      have hb : l = b ↔ (l : ℕ) = k + 1 := Fin.ext_iff
      have he : (l : ℕ) + 1 = k + 1 ↔ (l : ℕ) = k := by omega
      have hf : k ≠ k + 1 := by omega
      simp only [sigma, ha, hb, hj, he, hf, eq_self, and_true, and_false, if_false]
      split_ifs <;> (try omega) <;> ring
    simp_rw [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp [a, b]
  · rw [if_neg hj]
    by_cases hj' : (j : ℕ) = k + 1
    · rw [if_pos hj']
      have h (l : Fin n) : sigma n (k + 1) l j = if l = a then X else 0 := by
        have ha : l = a ↔ (l : ℕ) = k := Fin.ext_iff
        simp only [sigma, ha, hj']
        split_ifs <;> simp_all <;> (try omega) <;> rfl
      simp_rw [h, mul_ite, mul_zero]
      simp [a]
    · rw [if_neg hj']
      have h (l : Fin n) : sigma n (k + 1) l j = if l = j then 1 else 0 := by
        simp only [sigma, Fin.ext_iff]
        split_ifs <;> (try omega) <;> rfl
      simp_rw [h, mul_ite, mul_zero]
      simp

set_option maxHeartbeats 4000000 in
lemma prefix_eq {n : ℕ} (k : ℕ) (hk : k < n) (i j : Fin n) :
    initialProduct n k i j = prefixEntry k i j := by
  induction k generalizing i j with
  | zero =>
    simp only [initialProduct, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply,
      prefixEntry, Fin.ext_iff]
    split_ifs <;> (try omega) <;> simp
  | succ k ih =>
    have hbound : k < n := by omega
    rw [show initialProduct n (k + 1) = initialProduct n k * sigma n (k + 1) by
      simp [initialProduct, List.range_succ, List.prod_append]]
    rw [apply_sigma hk]
    simp only [ih hbound, prefixEntry]
    split_ifs <;> (try omega) <;> simp_all [geometric, pow_succ] <;> ring

noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) P := initialProduct n (n - 1)

lemma B_head {n : ℕ} (hn : 0 < n) (j : Fin n) :
    B n ⟨0, hn⟩ j = if (j : ℕ) + 1 = n then X ^ (j : ℕ) else geometric j := by
  have hj := j.isLt
  rw [B, prefix_eq _ (by omega), prefixEntry]
  simp only [Fin.val_mk, if_true]
  by_cases h : (j : ℕ) + 1 = n
  · rw [if_pos h, if_neg (show ¬ (j : ℕ) < n - 1 by omega),
      if_pos (show (j : ℕ) = n - 1 by omega)]
    exact congrArg (fun m : ℕ => (X : P) ^ m) (by omega)
  · rw [if_neg h, if_pos (show (j : ℕ) < n - 1 by omega)]

lemma B_shift {n : ℕ} {i : Fin n} (hi : 0 < (i : ℕ)) (j : Fin n) :
    B n i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  have h := i.isLt
  rw [B, prefix_eq _ (by omega), prefixEntry, if_neg hi.ne', if_pos (by omega)]

lemma B_head_eq {n : ℕ} (hn : 0 < n) :
    B n ⟨0, hn⟩ = (fun j : Fin n => geometric j) + X ^ n • Pi.single ⟨n - 1, by omega⟩ 1 := by
  funext j
  rw [B_head hn]
  have hj := j.isLt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> (try omega) <;> simp [geometric]
  have he : n = (j : ℕ) + 1 := by omega
  rw [congrArg (fun m : ℕ => (X : P) ^ m) he, pow_succ]
  ring

lemma B_row_delta {n : ℕ} {i : Fin n} (hi : 0 < (i : ℕ)) :
    B n i = Pi.single ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ 1 := by
  ext j
  rw [B_shift hi]
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> (try omega) <;> rfl

lemma B_invariant {n : ℕ} (hn : 0 < n) :
    (fun j : Fin n => geometric j) ᵥ* B n = fun j : Fin n => geometric j := by
  funext j
  let z : Fin n := ⟨0, hn⟩
  have h (k : Fin n) : B n k j =
      (if k = z then B n z j else 0) + (if (k : ℕ) = (j : ℕ) + 1 then 1 else 0) := by
    by_cases hk : (k : ℕ) = 0
    · have hz : k = z := Fin.ext hk
      subst k
      simp [z]
    · rw [B_shift (Nat.pos_of_ne_zero hk)]
      simp only [show k ≠ z from fun he => hk (congrArg Fin.val he), if_false, zero_add]
      exact if_congr eq_comm rfl rfl
  change ∑ k : Fin n, geometric k * B n k j = _
  rw [show (∑ k : Fin n, geometric k * B n k j) =
    ∑ k : Fin n, geometric k *
      ((if k = z then B n z j else 0) + (if (k : ℕ) = (j : ℕ) + 1 then 1 else 0)) by
        exact Finset.sum_congr rfl fun k _ => congrArg (geometric k * ·) (h k)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hj : (j : ℕ) + 1 < n
  · let k : Fin n := ⟨(j : ℕ) + 1, hj⟩
    have hs : ∑ x : Fin n, (if (x : ℕ) = (j : ℕ) + 1 then geometric x * 1 else 0) =
        geometric k := by
      change ∑ x : Fin n, (if (x : ℕ) = (k : ℕ) then geometric x * 1 else 0) = _
      simp only [← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
    rw [hs, B_head hn, if_neg (by omega)]
    simp [geometric, z, k, pow_succ]
    ring
  · have hh : ∀ x : Fin n, (x : ℕ) ≠ (j : ℕ) + 1 := by intro x; have := x.isLt; omega
    simp only [hh, if_false, Finset.sum_const_zero, add_zero]
    change geometric 0 * B n ⟨0, hn⟩ j = geometric j
    rw [B_head hn, if_pos (show (j : ℕ) + 1 = n by have := j.isLt; omega)]
    simp [geometric]

lemma head_power {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (B n ^ k) ⟨0, hn⟩ =
      (fun j : Fin n => geometric j) + X ^ n • Pi.single ⟨n - k, by omega⟩ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa using B_head_eq hn
    · let i : Fin n := ⟨n - k, by omega⟩
      let j : Fin n := ⟨n - (k + 1), by omega⟩
      have hij : (⟨(i : ℕ) - 1, by dsimp [i]; omega⟩ : Fin n) = j := by
        apply Fin.ext
        dsimp [i, j]
        omega
      rw [pow_succ]
      change (B n ^ k) ⟨0, hn⟩ ᵥ* B n = _
      rw [ih (by omega) (by omega), add_vecMul, smul_vecMul, B_invariant hn,
        single_vecMul, one_smul]
      change (fun j : Fin n => geometric j) + X ^ n • B n i = _
      rw [B_row_delta (by dsimp [i]; omega), hij]

lemma shift_power {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) (hi : (i : ℕ) ≤ k) :
    (B n ^ k) i = (B n ^ (k - (i : ℕ))) ⟨0, hn⟩ := by
  induction k generalizing i with
  | zero =>
    have hi' : i = ⟨0, hn⟩ := Fin.ext (by change (i : ℕ) = 0; omega)
    subst i
    rfl
  | succ k ih =>
    by_cases hz : (i : ℕ) = 0
    · have hi' : i = ⟨0, hn⟩ := Fin.ext hz
      subst i
      rfl
    · let t : Fin n := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      rw [pow_succ', show k + 1 - (i : ℕ) = k - (t : ℕ) by dsimp [t]; omega]
      change B n i ᵥ* (B n ^ k) = _
      rw [B_row_delta (Nat.pos_of_ne_zero hz), single_vecMul, one_smul]
      exact ih t (by dsimp [t]; omega)

end OMA.X_arxiv_2403_03754

open OMA.X_arxiv_2403_03754

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  have hi := i.isLt
  change (B n ^ n) i j = _
  have hrow := shift_power (by omega : 0 < n) n i (by omega)
  rw [head_power (by omega : 0 < n) (n - (i : ℕ)) (by omega) (by omega)] at hrow
  have he : (⟨n - (n - (i : ℕ)), by omega⟩ : Fin n) = i := Fin.ext (by
    change n - (n - (i : ℕ)) = (i : ℕ)
    omega)
  rw [he] at hrow
  rw [show (B n ^ n) i j = _ from congrFun hrow j]
  by_cases hij : i = j
  · subst j
    simp only [if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    have hsum : ∑ m : Fin n, (X : P) ^ (m : ℕ) = ∑ m ∈ range n, (X : P) ^ m :=
      Fin.sum_univ_eq_sum_range (fun m => (X : P) ^ m) n
    have hsum' := Finset.sum_erase_add (f := fun m : Fin n => (X : P) ^ (m : ℕ))
      univ (mem_univ i)
    have hgeom := geom_sum_mul_neg (X : P) n
    rw [← hsum, ← hsum'] at hgeom
    rw [geometric]
    linear_combination hgeom
  · simp [hij, geometric, Ne.symm hij, mul_comm]
