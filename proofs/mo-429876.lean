import OMAStatements.S_mo_429876

open OMA.S_mo_429876

lemma tor_rho_sq {d : ℕ} (x y : Tor d) :
    rho x y ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  unfold rho
  apply Real.sq_sqrt
  positivity

lemma tor_rho_sq_bound {d : ℕ} (x y : Tor d) :
    rho x y ^ 2 ≤ (d : ℝ) * (1/2)^2 := by
  rw [tor_rho_sq]
  calc
    _ ≤ ∑ _j : Fin d, (1/2 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply pow_le_pow_left₀ dist_nonneg
      rw [dist_eq_norm]
      simpa using (AddCircle.norm_le_half_period (1 : ℝ)
        (x := x j - y j) one_ne_zero)
    _ = _ := by simp

lemma tor_half_dist : dist (↑((1 : ℝ)/2) : AddCircle (1 : ℝ)) 0 = 1/2 := by
  rw [dist_eq_norm, sub_zero]
  simpa using AddCircle.norm_half_period_eq (1 : ℝ)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429876.main) := by
  rintro ⟨C, hC, H⟩
  let k := ⌈C * Real.log (2 : ℝ) / (1/2 : ℝ)^2⌉₊
  let N := 4*k+1
  let x : Fin 2 → Tor N := fun i _ => if i = 0 then ↑((1 : ℝ)/2) else 0
  obtain ⟨n, hn, f, hf⟩ := H 2 N (by decide) (1/2) (by norm_num) (by norm_num) x
  change n ≤ k at hn
  have hc (j : Fin N) : dist (x 0 j) (x 1 j) = 1/2 := by
    simpa [x] using tor_half_dist
  have hs : rho (x 0) (x 1) ^ 2 = (N : ℝ) * (1/2)^2 := by
    rw [tor_rho_sq]
    simp_rw [hc]
    simp
  have hl := (hf 0 1).1
  have hsq := pow_le_pow_left₀ (by
    apply mul_nonneg
    · norm_num
    · exact Real.sqrt_nonneg _) hl 2
  rw [mul_pow, hs] at hsq
  have hu := tor_rho_sq_bound (f (x 0)) (f (x 1))
  have hn' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  dsimp only [N] at hsq
  push_cast at hsq
  nlinarith
