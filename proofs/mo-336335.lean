import OMAStatements.S_mo_336335

open Matrix
open scoped BigOperators

namespace OMA.X_mo_336335

open OMA.S_mo_336335

lemma no_bound : ¬ (type_of% @OMA.S_mo_336335.main) := by
  intro h
  obtain ⟨C,P,hC,h⟩ := h 2
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * C)
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (max P m)
  obtain ⟨q,hq,hqq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : p < q := by omega
  have hcop : p.Coprime q := (hpp.coprime_iff_not_dvd).mpr
    (fun hd => hpq.ne ((Nat.prime_dvd_prime_iff_eq hpp hqq).mp hd))
  let a := Nat.gcdA p q
  let b := Nat.gcdB p q
  have hab : (p : ℤ) * a + (q : ℤ) * b = 1 := by
    have hh := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at hh
    exact hh.symm
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(p : ℤ) * a; 1, (q : ℤ) * b]
  let primes : Fin 2 → ℕ := ![p,q]
  let N : Fin 2 → ℕ := ![1,p]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [A]
    linarith
  have hpr (i : Fin 2) : (primes i).Prime ∧ P ≤ primes i := by
    fin_cases i
    · exact ⟨hpp,show P ≤ p by omega⟩
    · exact ⟨hqq,show P ≤ q by omega⟩
  have hl (i : Fin 2) : p ≤ primes i := by
    fin_cases i
    · exact le_rfl
    · exact hpq.le
  have hinj : Function.Injective primes := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hpq.ne he) |
      exact False.elim (hpq.ne he.symm)
  let X (t : Fin (p+1)) (i : Fin 2) : Fin (N i + 1) :=
    if hi : i = 1 then t.cast (by subst i; rfl) else 0
  let f : Fin (p+1) → Points A primes N := fun t =>
    ⟨X t, by
      intro i
      fin_cases i
      · refine ⟨-a * (t.val : ℤ), ?_⟩
        simp [Fin.sum_univ_two, A, primes, X]
        ring
      · refine ⟨b * (t.val : ℤ), ?_⟩
        simp [Fin.sum_univ_two, A, primes, X]
        ring⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Fin.ext
    simpa [f,X] using congrArg (fun z : Points A primes N => (z.val 1).val) he
  let : Finite (Points A primes N) := inferInstanceAs
    (Finite {x : (i : Fin 2) → Fin (N i + 1) // _})
  have hc : p + 1 ≤ Nat.card (Points A primes N) := by
    classical
    simpa using Nat.card_le_card_of_injective f hf
  obtain ⟨σ,hσ⟩ := h A primes N (by simpa [hdet]) hpr hinj
  have hpb (i : Fin 2) : (p : ℝ) ≤ (primes i : ℝ) := by exact_mod_cast hl i
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hb0 (i : Fin 2) : (0 : ℝ) < primes i := hp0.trans_le (hpb i)
  have hf0 : (N 0 : ℝ) / (primes (σ 0) : ℝ) + 1 ≤ 2 := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hh := (div_le_one (hb0 (σ 0))).mpr (h1.trans (hpb (σ 0)))
    change 1 / (primes (σ 0) : ℝ) ≤ 1 at hh
    norm_num [N] at hh ⊢
    linarith
  have hf1 : (N 1 : ℝ) / (primes (σ 1) : ℝ) + 1 ≤ 2 := by
    have hh := (div_le_one (hb0 (σ 1))).mpr (hpb (σ 1))
    change (p : ℝ) / (primes (σ 1) : ℝ) + 1 ≤ 2
    linarith
  have hp4 : (∏ i, ((N i : ℝ) / (primes (σ i) : ℝ) + 1)) ≤ 4 := by
    rw [Fin.prod_univ_two]
    have hh := mul_le_mul hf0 hf1
      (by positivity : 0 ≤ (N 1 : ℝ) / (primes (σ 1) : ℝ) + 1) (by norm_num)
    norm_num at hh
    exact hh
  have hC4 : (Nat.card (Points A primes N) : ℝ) ≤ 4 * C := by
    refine hσ.trans ?_
    simp only [hdet, Int.natAbs_one, Nat.cast_one, mul_one]
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hp4 hC)
  have hl' : (p + 1 : ℝ) ≤ (Nat.card (Points A primes N) : ℝ) := by exact_mod_cast hc
  have hm' : (m : ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
  linarith

end OMA.X_mo_336335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  exact OMA.X_mo_336335.no_bound
