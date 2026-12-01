import OMAStatements.S_mo_34826

open OMA.S_mo_34826

private theorem proper_divisor_bounds {n d : ℕ} (hd : d ∈ n.divisors.erase 1) :
    0 < n / d ∧ n / d < n := by
  have hm := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)
  have hn : 0 < n := Nat.pos_of_ne_zero hm.2
  have hp : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    exact hm.2 (by simpa [hz] using hm.1)
  have hne := Finset.ne_of_mem_erase hd
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hm.1) hp, Nat.div_lt_self hn (by omega)⟩

private theorem dilation_one {R : Type*} [CommRing R] (p : LaurentPolynomial R) :
    dilate 1 p = p := by
  simp [dilate]

private theorem step_apply {R : Type*} [CommRing R] (P : ℕ → LaurentPolynomial R) (m : ℕ) :
    step P m = ∑ d ∈ m.divisors.erase 1, weight d * dilate d (P (m / d)) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L h n hn
  let P : ℕ → LaurentPolynomial R := fun j => (F j).toLaurent
  let Q : ℕ → LaurentPolynomial R := fun j => (L j).toLaurent
  have hPQ (m : ℕ) (hm : 0 < m) : Q m = P m + step P m := by
    have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hm⟩
    have hw : weight (R := R) 1 = 1 := by simp [weight]
    have hs := Finset.add_sum_erase m.divisors
      (fun d => weight d * dilate d (P (m / d))) h1
    calc
      Q m = ∑ d ∈ m.divisors, weight (R := R) d * dilate d (P (m / d)) := (h m hm).symm
      _ = P m + step P m := by
        simpa only [hw, Nat.div_one, dilation_one, one_mul, step_apply] using hs.symm
  have hIter (k : ℕ) (m : ℕ) (hm : 0 < m) :
      (step^[k] Q) m = (step^[k] P) m + (step^[k + 1] P) m := by
    induction k generalizing m with
    | zero => simpa using hPQ m hm
    | succ k ih =>
      have heq (T : ℕ → LaurentPolynomial R) (i : ℕ) :
          (step^[i + 1] T) m = ∑ d ∈ m.divisors.erase 1,
            weight d * dilate d ((step^[i] T) (m / d)) := by
        rw [Function.iterate_succ_apply', step_apply]
      rw [heq Q k, heq P k, heq P (k+1), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      rw [ih (m / d) (proper_divisor_bounds hd).1, map_add, mul_add]
  have hZero (k : ℕ) (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) : (step^[k] P) m = 0 := by
    induction k generalizing m with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply', step_apply]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hp, hl⟩ := proper_divisor_bounds hd
      rw [ih (m / d) hp (by omega), map_zero, mul_zero]
  let A : ℕ → LaurentPolynomial R := fun k => (-1 : LaurentPolynomial R)^k * (step^[k] P) n
  have hsum (k : ℕ) : (-1 : LaurentPolynomial R)^k * (step^[k] Q) n = A k - A (k+1) := by
    rw [hIter k n hn]
    simp only [A, pow_succ]
    ring
  change P n = ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R)^k * (step^[k] Q) n
  simp only [hsum, Finset.sum_range_sub']
  simp [A, hZero n n hn le_rfl]
