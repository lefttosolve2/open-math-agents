import OMAStatements.S_mo_336335
import Mathlib

open Matrix OMA.S_mo_336335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  classical
  intro h
  obtain ⟨C, P, hC, h⟩ := h 2
  obtain ⟨B, hB⟩ := exists_nat_gt (4*C)
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (max B P)
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (p+1)
  have hpq : p < q := by omega
  have hc := (Nat.coprime_primes pq pp).mpr hpq.ne'
  have hbz := Nat.gcd_eq_gcd_ab q p
  rw [hc.gcd_eq_one] at hbz
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![Nat.gcdA q p, (p:ℤ); -Nat.gcdB q p, (q:ℤ)]
  have hdet : A.det = 1 := by
    simp [A, Matrix.det_fin_two]
    push_cast at hbz
    linarith [hbz]
  let primes : Fin 2 → ℕ := ![p,q]
  let N : Fin 2 → ℕ := ![1,p]
  have hpr (i : Fin 2) : (primes i).Prime ∧ P ≤ primes i := by
    have hx : P ≤ p := (le_max_right _ _).trans hp
    fin_cases i
    · exact ⟨pp,hx⟩
    · exact ⟨pq,hx.trans hpq.le⟩
  have hinj : Function.Injective primes := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hpq.ne hij)
    · exact False.elim (hpq.ne hij.symm)
    · rfl
  have hpmin i : p ≤ primes i := by fin_cases i <;> first | exact le_rfl | exact hpq.le
  obtain ⟨σ, hσ⟩ := h A primes N (by simp [hdet]) hpr hinj
  let make (j : Fin (p+1)) : Points A primes N := by
    let x (i : Fin 2) : Fin (N i+1) :=
      if h : i = 0 then 0 else Fin.cast (by
        have he : i = 1 := by fin_cases i <;> simp_all
        subst i
        rfl) j
    have hx0 : (x 0).val = 0 := by simp [x]
    have hx1 : (x 1).val = j.val := by simp [x]
    refine ⟨x, fun i => ?_⟩
    fin_cases i <;> simp [A, primes, hx0, hx1, Fin.sum_univ_two]
  have hf : Function.Injective make := by
    intro i j h
    apply Fin.ext
    simpa [make] using congrArg (fun x : Points A primes N => (x.val 1).val) h
  let : Finite (Points A primes N) := by unfold Points; infer_instance
  have hcount := Nat.card_le_card_of_injective make hf
  rw [Nat.card_fin] at hcount
  have hN (i : Fin 2) : N i ≤ p := by
    fin_cases i
    · exact pp.pos
    · exact le_rfl
  have ht (i : Fin 2) : (N i : ℝ) / (primes (σ i) : ℝ) + 1 ≤ 2 := by
    have hpR : (N i : ℝ) ≤ primes (σ i) := by exact_mod_cast (hN i).trans (hpmin (σ i))
    have he : (N i : ℝ) / primes (σ i) ≤ 1 :=
      (div_le_one (by exact_mod_cast (hpr (σ i)).1.pos)).mpr hpR
    linarith
  have hprod : (∏ i, ((N i : ℝ) / (primes (σ i) : ℝ) + 1)) ≤ 4 := by
    rw [Fin.prod_univ_two]
    exact (mul_le_mul (ht 0) (ht 1) (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hCd := mul_le_mul_of_nonneg_left hprod hC
  have hBc : (B:ℝ) ≤ p := by exact_mod_cast (le_max_left B P).trans hp
  have hcard : (p+1:ℕ) ≤ (Nat.card (Points A primes N) : ℝ) := by exact_mod_cast hcount
  simp only [hdet, Int.natAbs_one, Nat.cast_one, mul_one] at hσ
  push_cast at hcard
  linarith
