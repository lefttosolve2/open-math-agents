import OMAStatements.S_mo_376909

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  let q : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  let δ : ℕ → ℝ := fun n => if n = 1 then (3 / 4 : ℝ) else 0
  let p : ℕ → ℝ := fun n => (1 / 4 : ℝ) * q n + δ n
  have hgeom0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  have hq : HasSum q 1 := by
    have h := hgeom0.mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    dsimp [q]
    rw [pow_succ']
  have hgeom1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    norm_num at h
    exact h
  have hq1 : HasSum (fun n : ℕ => (n : ℝ) * q n) 1 := by
    have h := hgeom1.mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    dsimp [q]
    rw [pow_succ']
    ring
  have hq2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * q n) 3 := by
    have hsq : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * q (n + 1) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * q n) + (n : ℝ) * q n + (1 / 2 : ℝ) * q n := by
      intro n
      dsimp [q]
      push_cast
      rw [pow_succ' (1 / 2 : ℝ) (n + 1)]
      ring
    have hgeom2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * q n) := by
      have hdom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (hdom.mul_left 16)
      have h5 : (n : ℝ) ≤ 5 * (6 / 5 : ℝ) ^ n := by
        induction n with
        | zero => norm_num
        | succ k ih =>
          push_cast
          have hge : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          nlinarith
      have h6 : (n : ℝ) ^ 2 ≤ 25 * ((6 / 5 : ℝ) ^ n) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) - 5 * (6 / 5 : ℝ) ^ n)]
      have h7 : ((6 / 5 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n = (18 / 25 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
        norm_num
      have h8 : (18 / 25 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      calc
        (n : ℝ) ^ 2 * q n
            = ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
              dsimp [q]; rw [pow_succ]; ring
        _ ≤ (25 * ((6 / 5 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
              gcongr
        _ = (25 / 2 : ℝ) * (((6 / 5 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
        _ = (25 / 2 : ℝ) * (18 / 25 : ℝ) ^ n := by rw [h7]
        _ ≤ 16 * (3 / 4 : ℝ) ^ n := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]
    obtain ⟨S, hS⟩ := hgeom2
    have hS_shift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * q (n + 1)) S := by
      have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n : ℝ) ^ 2 * q n)).mpr hS
      simpa using this
    have hS_eq : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * q (n + 1))
        ((1 / 2 : ℝ) * S + 1 + (1 / 2 : ℝ) * 1) := by
      have hcomb := ((hS.mul_left (1 / 2 : ℝ)).add hq1).add (hq.mul_left (1 / 2 : ℝ))
      refine hcomb.congr_fun fun n => hsq n
    have hS_val : S = 3 := by
      have heq := hS_shift.unique hS_eq
      linarith
    rwa [hS_val] at hS
  have hδ : HasSum δ (3 / 4 : ℝ) := by
    have h := hasSum_ite_eq (1 : ℕ) (3 / 4 : ℝ)
    refine h.congr_fun fun n => ?_
    simp [δ]
  have hδ1 : HasSum (fun n : ℕ => (n : ℝ) * δ n) (3 / 4 : ℝ) := by
    have h := hasSum_ite_eq (1 : ℕ) (3 / 4 : ℝ)
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 1 <;> simp [δ, hn]
  have hδ2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * δ n) (3 / 4 : ℝ) := by
    have h := hasSum_ite_eq (1 : ℕ) (3 / 4 : ℝ)
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 1 <;> simp [δ, hn]
  refine ⟨p, 1, 3 / 2, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro n
    dsimp [p]
    have hq_pos : 0 < (1 / 4 : ℝ) * q n := by positivity
    have hδ_nonneg : 0 ≤ δ n := by
      dsimp [δ]
      split_ifs <;> norm_num
    linarith
  · have h := (hq.mul_left (1 / 4 : ℝ)).add hδ
    norm_num at h
    exact h
  · have h := (hq1.mul_left (1 / 4 : ℝ)).add hδ1
    norm_num at h
    refine h.congr_fun fun n => ?_
    dsimp [p]
    ring
  · have h := (hq2.mul_left (1 / 4 : ℝ)).add hδ2
    norm_num at h
    refine h.congr_fun fun n => ?_
    dsimp [p]
    ring
