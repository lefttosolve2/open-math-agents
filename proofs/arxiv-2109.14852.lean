import OMAStatements.S_arxiv_2109_14852

open scoped BigOperators
open OMA.S_arxiv_2109_14852

private abbrev P := Equiv.Perm (Fin 3)

private def swap12 : P := Equiv.swap 1 2

private theorem gcdResidue : Nat.gcdA 2 5 % 5 = 3 := by
  have h := Nat.gcd_eq_gcd_ab 2 5
  rw [show Nat.gcd 2 5 = 1 by decide] at h
  norm_num at h
  omega

private theorem yReduce (k : ℕ) (i j : Fin 3) :
    y (5 * k + 3) 5 2 0 i j = y 3 5 2 0 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [y, gcdResidue] <;> omega

private theorem xReduce (k : ℕ) (i j : Fin 3) :
    x (5 * k + 3) 5 2 0 i j = (k : ℤ) * (i : ℕ) + x 3 5 2 0 i j := by
  unfold x
  rw [yReduce k i j]
  fin_cases i <;> fin_cases j <;> norm_num [y, gcdResidue] <;> omega

private theorem atZero (k : ℕ) (j : Fin 3) : 0 ≤ x (5 * k + 3) 5 2 0 0 j ↔ j = 0 := by
  have h := xReduce k (0 : Fin 3) j
  simp at h
  rw [h]
  fin_cases j <;> norm_num [x, y, gcdResidue]

private theorem costReduce (k : ℕ) (τ : P) :
    cost (5 * k + 3) 5 2 0 τ = cost 3 5 2 0 τ := by
  unfold cost
  exact Finset.sum_congr rfl (fun i _ => yReduce k i (τ i))

private theorem fixedOr : ∀ τ : P, τ 0 = 0 → τ = 1 ∨ τ = swap12 := by
  decide

private theorem minId : ∀ σ : P, cost 3 5 2 0 (1 : P) ≤ cost 3 5 2 0 σ := by
  simp only [cost, y, Fin.sum_univ_three]
  simp_rw [show Nat.gcdA 2 5 % ((5 : ℕ) : ℤ) = 3 from gcdResidue]
  decide

private theorem minSwap : ∀ σ : P, cost 3 5 2 0 swap12 ≤ cost 3 5 2 0 σ := by
  simp only [cost, y, Fin.sum_univ_three]
  simp_rw [show Nat.gcdA 2 5 % ((5 : ℕ) : ℤ) = 3 from gcdResidue]
  decide

private theorem idNonnegative (k : ℕ) :
    ∀ i : Fin 3, 0 ≤ x (5 * k + 3) 5 2 0 i i := by
  intro i
  rw [xReduce]
  fin_cases i <;> norm_num [x, y, gcdResidue]

private theorem swapNonnegative (k : ℕ) (hk : 1 ≤ k) :
    ∀ i : Fin 3, 0 ≤ x (5 * k + 3) 5 2 0 i (swap12 i) := by
  intro i
  rw [xReduce]
  have h₀ : swap12 0 = 0 := by decide
  have h₁ : swap12 1 = 2 := by decide
  have h₂ : swap12 2 = 1 := by decide
  fin_cases i <;>
    norm_num [h₀, h₁, h₂, x, y, gcdResidue] <;> omega

private theorem onlyTwo (k : ℕ) (hk : 1 ≤ k) (τ : P) :
    admissible (5 * k + 3) 5 2 0 τ ↔ τ = 1 ∨ τ = swap12 := by
  refine ⟨fun h => fixedOr τ ((atZero k (τ 0)).mp (h.2 0)), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨fun σ => by rw [costReduce, costReduce]; exact minId σ,
      by simpa using idNonnegative k⟩
  · exact ⟨fun σ => by rw [costReduce, costReduce]; exact minSwap σ,
      swapNonnegative k hk⟩

private theorem factProducts (k : ℕ) (hk : 1 ≤ k) :
    (↑(∏ i : Fin 3, (x (5 * k + 3) 5 2 0 i ((1 : P) i)).toNat.factorial *
      (y (5 * k + 3) 5 2 0 i ((1 : P) i)).toNat.factorial) : ZMod (5 * k + 3)) =
    (↑(∏ i : Fin 3, (x (5 * k + 3) 5 2 0 i (swap12 i)).toNat.factorial *
      (y (5 * k + 3) 5 2 0 i (swap12 i)).toNat.factorial) : ZMod (5 * k + 3)) := by
  have h₀ : swap12 0 = 0 := by decide
  have h₁ : swap12 1 = 2 := by decide
  have h₂ : swap12 2 = 1 := by decide
  have hy11 : y 3 5 2 0 1 1 = 1 := by norm_num [x, y, gcdResidue]
  have hy22 : y 3 5 2 0 2 2 = 2 := by norm_num [x, y, gcdResidue]
  have hy12 : y 3 5 2 0 1 2 = 3 := by norm_num [x, y, gcdResidue]
  have hy21 : y 3 5 2 0 2 1 = 0 := by norm_num [x, y, gcdResidue]
  have hx11 : x 3 5 2 0 1 1 = 0 := by norm_num [x, y, gcdResidue]
  have hx22 : x 3 5 2 0 2 2 = 0 := by norm_num [x, y, gcdResidue]
  have hx12 : x 3 5 2 0 1 2 = -1 := by norm_num [x, y, gcdResidue]
  have hx21 : x 3 5 2 0 2 1 = 1 := by norm_num [x, y, gcdResidue]
  have hy00 : y 3 5 2 0 0 0 = 0 := by norm_num [x, y, gcdResidue]
  have hx00 : x 3 5 2 0 0 0 = 0 := by norm_num [x, y, gcdResidue]
  simp only [Fin.prod_univ_three, Equiv.Perm.one_apply, h₀, h₁, h₂, xReduce, yReduce]
  simp only [show ((0 : Fin 3) : ℕ) = 0 by rfl,
    show ((1 : Fin 3) : ℕ) = 1 by rfl, show ((2 : Fin 3) : ℕ) = 2 by rfl,
    Nat.cast_ofNat]
  rw [hx00, hy00, hx11, hy11, hx22, hy22, hx12, hy12, hx21, hy21]
  simp only [Nat.cast_zero, Nat.cast_one]
  have hk1 : ((k : ℤ) * 1 + -1).toNat = k - 1 := by omega
  have hk2 : ((k : ℤ) * 2 + 0).toNat = 2 * k := by omega
  have hk3 : ((k : ℤ) * 2 + 1).toNat = 2 * k + 1 := by omega
  rw [hk1, hk2, hk3]
  simp only [show Int.toNat 0 = 0 from rfl, show Int.toNat 1 = 1 from rfl,
    show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl]
  norm_num [Nat.factorial_succ]
  have hc : (5 : ZMod (5 * k + 3)) * k + 3 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_self (5 * k + 3))
  have hfact : (k.factorial : ZMod (5 * k + 3)) = (k : ZMod (5 * k + 3)) *
      ((k - 1).factorial : ℕ) := by
    have he := Nat.factorial_succ (k - 1)
    rw [Nat.sub_add_cancel hk] at he
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod (5 * k + 3))) he
  rw [hfact]
  linear_combination -2 * ((k - 1).factorial : ZMod (5 * k + 3)) *
    ((2 * k).factorial : ZMod (5 * k + 3)) * hc

private theorem hasseZero (k : ℕ) (hk : 1 ≤ k) : hasse (5 * k + 3) 5 2 0 3 = 0 := by
  classical
  have hSet : Finset.univ.filter (admissible (m := 3) (5 * k + 3) 5 2 0) =
      ({1, swap12} : Finset P) := by
    ext τ
    simpa using onlyTwo k hk τ
  have hne : (1 : P) ≠ swap12 := by decide
  unfold hasse
  rw [hSet, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  unfold summand
  rw [factProducts k hk]
  simp [swap12, show (1 : Fin 3) ≠ 2 by decide]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_14852.main) := by
  intro main
  obtain ⟨B, hB⟩ := main 1 5 (by decide) (by decide)
  obtain ⟨p, hpLarge, hp, hpMod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 27) (q := 5) (a := 3) (by decide) (by decide)
  have hpB : p > B := lt_of_le_of_lt (le_max_left _ _) hpLarge
  have hp27 : 27 < p := lt_of_le_of_lt (le_max_right _ _) hpLarge
  have hp5 : p.Coprime (1 * 5) := by
    norm_num
    exact hp.coprime_iff_not_dvd.2 (by intro H; have := Nat.le_of_dvd (by decide : 0 < 5) H; omega)
  have h := hB p hpB hp hp5 2 (by decide) (by decide) (by decide) (by simpa using hp27)
    0 (by decide) (by decide) 3 (by decide) (by decide)
  obtain ⟨k, hk⟩ : ∃ k, p = 5 * k + 3 := ⟨p / 5, by change p % 5 = 3 at hpMod; omega⟩
  subst p
  apply h
  simpa using hasseZero k (by omega)
