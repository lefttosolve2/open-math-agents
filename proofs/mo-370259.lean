import OMAStatements.S_mo_370259

/-!
Disproof. Take `Λ = span {e₀, e₁}` (determinant `1`) and the box `R = (k³, 1, 1)`. The vectors
`(a, 1, 0)` with `0 ≤ a < k³` lie in `Λ`, are primitive (their second coordinate is `1`) and lie in
the box, so the count is at least `k³`, while the proposed bound is
`C ((k³)^(2/3) / 1 + 1) = C (k² + 1)`, which is smaller once `k > 2|C| + 2`.
-/

open OMA.S_mo_370259

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370259.main) := by
  rintro ⟨C, hC⟩
  set k : ℕ := ⌈|C|⌉₊ + 2 with hk
  set N : ℕ := k ^ 3 with hN
  let u : Fin 3 → ℤ := ![1, 0, 0]
  let v : Fin 3 → ℤ := ![0, 1, 0]
  have hli : LinearIndependent ℤ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [u, v] at h0 h1
    exact ⟨h0, h1⟩
  let R : Fin 3 → ℝ := ![(N : ℝ), 1, 1]
  have hk1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hR : ∀ i, 1 ≤ R i := by
    intro i
    fin_cases i
    · show (1 : ℝ) ≤ (N : ℝ)
      have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    · show (1 : ℝ) ≤ 1; exact le_rfl
    · show (1 : ℝ) ≤ 1; exact le_rfl
  have hb := hC u v hli R hR
  -- the determinant is 1
  have hdet : latDet u v = 1 := by
    simp [latDet, dot, u, v, Fin.sum_univ_three]
  -- the count is at least N
  let f : ℕ → (Fin 3 → ℤ) := fun a => ![(a : ℤ), 1, 0]
  have hfinj : Function.Injective f := by
    intro a b hab
    have := congrFun hab 0
    simpa [f] using this
  have hsub : f '' (Finset.range N : Set ℕ) ⊆
      {x : Fin 3 → ℤ | x ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) ∧
        IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ R i} := by
    rintro _ ⟨a, ha, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio] at ha
    refine ⟨?_, ?_, ?_⟩
    · have : f a = (a : ℤ) • u + (1 : ℤ) • v := by
        funext i; fin_cases i <;> simp [f, u, v]
      rw [this]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rintro ⟨r, hr, y, hy⟩
      have h1 := congrFun hy 1
      simp [f] at h1
      have : (r : ℤ) ∣ 1 := ⟨y 1, h1⟩
      have : r ∣ 1 := by exact_mod_cast this
      have := Nat.le_of_dvd one_pos this
      omega
    · intro i
      fin_cases i
      · show |((a : ℤ) : ℝ)| ≤ (N : ℝ)
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast ha.le
      · show |((1 : ℤ) : ℝ)| ≤ 1; simp
      · show |((0 : ℤ) : ℝ)| ≤ 1; simp
  have hfin : Set.Finite {x : Fin 3 → ℤ | x ∈ Submodule.span ℤ ({u, v} : Set (Fin 3 → ℤ)) ∧
        IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ R i} := by
    apply (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(N : ℤ)) N)
      (fun _ => Set.finite_Icc _ _)).subset
    intro x hx i _
    have h := hx.2.2 i
    have hRi : R i ≤ N := by
      fin_cases i
      · exact le_rfl
      · show (1 : ℝ) ≤ N
        have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this
      · show (1 : ℝ) ≤ N
        have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this
    have h' : |(x i : ℝ)| ≤ (N : ℝ) := h.trans hRi
    rw [abs_le] at h'
    constructor
    · have : (-(N : ℝ)) ≤ (x i : ℝ) := h'.1
      exact_mod_cast this
    · exact_mod_cast h'.2
  have hcount : (N : ℝ) ≤ (count u v R : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_image_of_injective _ hfinj, Set.ncard_coe_finset, Finset.card_range] at h1
    have h2 : N ≤ count u v R := h1
    exact_mod_cast h2
  -- the bound
  have hprod : (R 0 * R 1 * R 2) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ 2 := by
    show ((N : ℝ) * 1 * 1) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ 2
    rw [mul_one, mul_one, hN, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hprod, hdet, div_one] at hb
  have hNk : (N : ℝ) = (k : ℝ) ^ 3 := by rw [hN, Nat.cast_pow]
  have hkC : |C| + 2 ≤ (k : ℝ) := by
    rw [hk]; push_cast
    linarith [Nat.le_ceil |C|]
  have hCa : C ≤ |C| := le_abs_self C
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have : C * ((k : ℝ) ^ 2 + 1) < (k : ℝ) ^ 3 := by
    have e1 : C * ((k : ℝ) ^ 2 + 1) ≤ |C| * ((k : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hCa (by positivity)
    have e2 : |C| * ((k : ℝ) ^ 2 + 1) ≤ |C| * (2 * (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    have e3 : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 := by ring
    have e4 : (|C| + 2) * (k : ℝ) ^ 2 ≤ (k : ℝ) * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hkC (by positivity)
    nlinarith [abs_nonneg C]
  linarith
