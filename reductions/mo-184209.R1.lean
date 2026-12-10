import OMAStatements.S_mo_184209

-- Credit: @para1lel
-- Rationality means that actual distances, including diagonals, are rational.

namespace OMA.R_mo_184209_R1

open scoped BigOperators

/- One fixed tolerance on an increasing family of integer grids suffices.
   An integer scale permits the approximants to have integer distances. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, 0 < k ∧
    ∃ Q : (Fin 2 → Fin (2 * N + 1)) → EuclideanSpace ℝ (Fin 2),
      (∀ u, dist (Q u)
        ((k : ℝ) • WithLp.toLp 2 (fun i => ((u i).val : ℝ) - N)) < k) ∧
      ∀ u v, ∃ a : ℤ, dist (Q u) (Q v) = a

def H2 : Prop :=
  ∀ (n : ℕ) (Q : Fin n → EuclideanSpace ℝ (Fin 2)),
    (∀ i j, ∃ q : ℚ, dist (Q i) (Q j) = q) →
      ∃ k : ℕ, 0 < k ∧ ∀ i j, ∃ a : ℤ, (k : ℝ) * dist (Q i) (Q j) = a

theorem clear_distance_denominators : H2 := by
  classical
  intro n Q hQ
  choose q hq using hQ
  let den (t : Fin n × Fin n) : ℕ := (q t.1 t.2).den
  let k := ∏ t, den t
  have hk : 0 < k := Finset.prod_pos fun t _ => (q t.1 t.2).den_pos
  refine ⟨k, hk, fun i j => ?_⟩
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j))
  refine ⟨(a : ℤ) * (q i j).num, ?_⟩
  rw [hq, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  have hk' : (k : ℝ) = ((q i j).den : ℝ) * a := by
    exact_mod_cast ha
  rw [hk']
  have hd : ((q i j).den : ℝ) ≠ 0 := by exact_mod_cast (q i j).den_ne_zero
  field_simp

private theorem dist_dilation (r : ℝ) (hr : 0 ≤ r) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (r • x) (r • y) = r * dist x y := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem nearby_grid {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ N : ℕ, ∃ f : Fin n → (Fin 2 → Fin (2 * N + 1)),
      ∀ i, dist (WithLp.toLp 2 (fun j => ((f i j).val : ℝ) - N)) (P i) < 2 := by
  classical
  let N := Finset.univ.sup (fun t : Fin n × Fin 2 => ⌈|P t.1 t.2|⌉₊)
  have hbound (i : Fin n) (j : Fin 2) : |P i j| ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup
      (f := fun t : Fin n × Fin 2 => ⌈|P t.1 t.2|⌉₊) (Finset.mem_univ (i, j))))
  have hlow (i : Fin n) (j : Fin 2) : -(N : ℤ) ≤ ⌊P i j⌋ :=
    Int.le_floor.mpr (by simpa using (abs_le.mp (hbound i j)).1)
  have hupp (i : Fin n) (j : Fin 2) : ⌊P i j⌋ ≤ (N : ℤ) := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact (Int.floor_le (P i j)).trans (abs_le.mp (hbound i j)).2
  let f (i : Fin n) (j : Fin 2) : Fin (2 * N + 1) :=
    ⟨(⌊P i j⌋ + (N : ℤ)).toNat, by have := hlow i j; have := hupp i j; omega⟩
  have hf (i : Fin n) (j : Fin 2) : ((f i j).val : ℝ) - N = (⌊P i j⌋ : ℝ) := by
    have h : ((f i j).val : ℤ) = ⌊P i j⌋ + (N : ℤ) := by
      apply Int.toNat_of_nonneg
      have := hlow i j
      omega
    have h' := congrArg (fun x : ℤ => (x : ℝ)) h
    push_cast at h'
    linarith
  refine ⟨N, f, fun i => ?_⟩
  have hd (j : Fin 2) : dist (((f i j).val : ℝ) - N) (P i j) < 1 := by
    rw [hf, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (P i j)]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j => ((f i j).val : ℝ) - N)
  have hsq := PiLp.dist_sq_eq_of_L2 x (P i)
  rw [Fin.sum_univ_two] at hsq
  have hd' (j : Fin 2) : dist (x j) (P i j) ^ 2 < 1 := by
    have hj : dist (x j) (P i j) < 1 := hd j
    nlinarith [dist_nonneg (x := x j) (y := P i j)]
  change dist x (P i) < 2
  nlinarith [hd' 0, hd' 1]

theorem main : H1 → H2 → type_of% @OMA.S_mo_184209.main := by
  intro hGrid _ n P ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  have hm' : (0 : ℝ) < m := (div_pos (by norm_num) hε).trans hm
  have hεm : 3 < ε * (m : ℝ) := by
    simpa only [mul_comm ε (m : ℝ)] using (div_lt_iff₀ hε).mp hm
  obtain ⟨N, f, hf⟩ := nearby_grid (fun i => (m : ℝ) • P i)
  obtain ⟨k, hk, Q, hQ, hInt⟩ := hGrid N
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let r : ℝ := ((k : ℝ) * m)⁻¹
  have hr : 0 < r := inv_pos.mpr (mul_pos hk' hm')
  have hrk : r * k = (m : ℝ)⁻¹ := by
    dsimp [r]
    field_simp
  have hcancel (i : Fin n) : r • ((k : ℝ) • ((m : ℝ) • P i)) = P i := by
    rw [smul_smul, hrk, inv_smul_smul₀ hm'.ne']
  refine ⟨fun i => r • Q (f i), ?_, ?_⟩
  · intro i
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j => ((f i j).val : ℝ) - N)
    have hg : dist (Q (f i)) ((k : ℝ) • u) < k := hQ (f i)
    have hf' : dist u ((m : ℝ) • P i) < 2 := hf i
    have hdist : dist (Q (f i)) ((k : ℝ) • ((m : ℝ) • P i)) < 3 * k := by
      apply (dist_triangle _ ((k : ℝ) • u) _).trans_lt
      rw [dist_dilation _ hk'.le]
      nlinarith [mul_lt_mul_of_pos_left hf' hk']
    rw [dist_comm (P i), ← hcancel i, dist_dilation _ hr.le]
    calc
      _ < r * (3 * k) := mul_lt_mul_of_pos_left hdist hr
      _ = 3 / (m : ℝ) := by rw [mul_left_comm, hrk, div_eq_mul_inv]
      _ < ε := (div_lt_iff₀ hm').mpr hεm
  · intro i j
    obtain ⟨a, ha⟩ := hInt (f i) (f j)
    refine ⟨(a : ℚ) / ((k : ℚ) * m), ?_⟩
    rw [dist_dilation _ hr.le, ha, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_natCast, div_eq_mul_inv]
    exact mul_comm _ _

theorem grid_criterion : (type_of% @OMA.S_mo_184209.main) ↔ H1 := by
  refine ⟨?_, fun h => main h clear_distance_denominators⟩
  intro h N
  classical
  let e := Fintype.equivFin (Fin 2 → Fin (2 * N + 1))
  let P (i : Fin (Fintype.card (Fin 2 → Fin (2 * N + 1)))) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j => ((e.symm i j).val : ℝ) - N)
  obtain ⟨Q, hQ, hR⟩ := h _ P 1 zero_lt_one
  obtain ⟨k, hk, hI⟩ := clear_distance_denominators _ Q hR
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨k, hk, fun u => (k : ℝ) • Q (e u), ?_, ?_⟩
  · intro u
    have hu : P (e u) = WithLp.toLp 2 (fun j => ((u j).val : ℝ) - N) := by
      dsimp [P]
      rw [e.symm_apply_apply]
    rw [← hu, dist_dilation _ hk'.le]
    simpa only [mul_one, dist_comm (Q (e u)) (P (e u))] using
      mul_lt_mul_of_pos_left (hQ (e u)) hk'
  · intro u v
    rw [dist_dilation _ hk'.le]
    exact hI (e u) (e v)

end OMA.R_mo_184209_R1
