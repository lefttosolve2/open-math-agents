import OMAStatements.S_mo_446963

open OMA.S_mo_446963

namespace OMA.P_mo_446963

section Generic

variable {A : Type*} [Ring A] {x d : A}

/-- `∂ x^(j+1) = x^(j+1) ∂ + (j+1) x^j`. -/
lemma F1 (h : d * x = x * d + 1) (j : ℕ) :
    d * x ^ (j + 1) = x ^ (j + 1) * d + (j + 1) • x ^ j := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    calc d * x ^ (j + 1 + 1) = (d * x ^ (j + 1)) * x := by rw [pow_succ x (j + 1), mul_assoc]
      _ = (x ^ (j + 1) * d + (j + 1) • x ^ j) * x := by rw [ih]
      _ = x ^ (j + 1) * (d * x) + (j + 1) • (x ^ j * x) := by
          rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = x ^ (j + 1) * (x * d + 1) + (j + 1) • x ^ (j + 1) := by rw [h, ← pow_succ]
      _ = x ^ (j + 1 + 1) * d + (j + 1 + 1) • x ^ (j + 1) := by
          rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, succ_nsmul _ (j + 1)]
          abel

/-- `x ∂^(k+1) = ∂^(k+1) x - (k+1) ∂^k`. -/
lemma F2 (h : d * x = x * d + 1) (k : ℕ) :
    x * d ^ (k + 1) = d ^ (k + 1) * x - (k + 1) • d ^ k := by
  have hxd : x * d = d * x - 1 := by rw [h]; abel
  induction k with
  | zero => simp [hxd]
  | succ k ih =>
    calc x * d ^ (k + 1 + 1) = (x * d ^ (k + 1)) * d := by rw [pow_succ d (k + 1), mul_assoc]
      _ = (d ^ (k + 1) * x - (k + 1) • d ^ k) * d := by rw [ih]
      _ = d ^ (k + 1) * (x * d) - (k + 1) • (d ^ k * d) := by
          rw [sub_mul, mul_assoc, smul_mul_assoc]
      _ = d ^ (k + 1) * (d * x - 1) - (k + 1) • d ^ (k + 1) := by rw [hxd, ← pow_succ]
      _ = d ^ (k + 1 + 1) * x - (k + 1 + 1) • d ^ (k + 1) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, succ_nsmul _ (k + 1)]
          abel

/-- `x^(k+1) ∂^k ∈ A₁ x`. -/
lemma I1 (h : d * x = x * d + 1) (k : ℕ) : x ^ (k + 1) * d ^ k ∈ Submodule.span A {x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1 + 1) * d ^ (k + 1) =
        (x ^ (k + 1) * d ^ (k + 1)) * x - (k + 1) • (x ^ (k + 1) * d ^ k) := by
      calc x ^ (k + 1 + 1) * d ^ (k + 1) = x ^ (k + 1) * (x * d ^ (k + 1)) := by
            rw [pow_succ x (k + 1), mul_assoc]
        _ = x ^ (k + 1) * (d ^ (k + 1) * x - (k + 1) • d ^ k) := by rw [F2 h k]
        _ = (x ^ (k + 1) * d ^ (k + 1)) * x - (k + 1) • (x ^ (k + 1) * d ^ k) := by
            rw [mul_sub, mul_smul_comm, mul_assoc]
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
      (nsmul_mem ih _)

/-- `(x ∂ + (n+1)) ∂^n = ∂^(n+1) x ∈ A₁ x`. -/
lemma I2 (h : d * x = x * d + 1) (n : ℕ) :
    (x * d + ((n + 1 : ℕ) : A)) * d ^ n ∈ Submodule.span A {x} := by
  have e : (x * d + ((n + 1 : ℕ) : A)) * d ^ n = d ^ (n + 1) * x := by
    rw [add_mul, mul_assoc, ← pow_succ' d n, F2 h n, ← nsmul_eq_mul]
    abel
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

variable [Algebra ℂ A]

/-- `x^k ∂^k ≡ c` modulo `A₁ x`, with `c ≠ 0`. -/
lemma I4 (h : d * x = x * d + 1) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ x ^ k * d ^ k - c • (1 : A) ∈ Submodule.span A {x} := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, hmem⟩ := ih
    refine ⟨-(((k : ℂ) + 1) * c), neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero k) hc),
      ?_⟩
    have e1 : x ^ (k + 1) * d ^ (k + 1) =
        (x ^ k * d ^ (k + 1)) * x - (k + 1) • (x ^ k * d ^ k) := by
      calc x ^ (k + 1) * d ^ (k + 1) = x ^ k * (x * d ^ (k + 1)) := by
            rw [pow_succ x k, mul_assoc]
        _ = x ^ k * (d ^ (k + 1) * x - (k + 1) • d ^ k) := by rw [F2 h k]
        _ = (x ^ k * d ^ (k + 1)) * x - (k + 1) • (x ^ k * d ^ k) := by
            rw [mul_sub, mul_smul_comm, mul_assoc]
    have e2 : x ^ (k + 1) * d ^ (k + 1) - (-(((k : ℂ) + 1) * c)) • (1 : A) =
        (x ^ k * d ^ (k + 1)) * x - (k + 1) • (x ^ k * d ^ k - c • (1 : A)) := by
      rw [e1]
      module
    rw [e2]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
      (nsmul_mem hmem _)

/-- `∂^k x^n ≡ c x^j` modulo `A₁ x^(n+1) + A₁ (x∂ + n + 1)` when `k + j = n`, with `c ≠ 0`. -/
lemma I3 (h : d * x = x * d + 1) (n : ℕ) : ∀ k j, k + j = n →
    ∃ c : ℂ, c ≠ 0 ∧ d ^ k * x ^ n - c • x ^ j ∈
      Submodule.span A {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A)} := by
  have hg : x * d + ((n + 1 : ℕ) : A) ∈
      Submodule.span A {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A)} :=
    Submodule.subset_span (by simp)
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [zero_add] at hj
    subst hj
    exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    intro j hj
    obtain ⟨c, hc, hmem⟩ := ih (j + 1) (by omega)
    refine ⟨-(((k : ℂ) + 1) * c), neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero k) hc),
      ?_⟩
    have e1 : d * x ^ (j + 1) = x ^ j * (x * d + ((n + 1 : ℕ) : A)) - (k + 1) • x ^ j := by
      rw [F1 h j, mul_add, ← mul_assoc, ← pow_succ, ← Nat.cast_comm, ← nsmul_eq_mul]
      have hn : n + 1 = (j + 1) + (k + 1) := by omega
      rw [hn, add_nsmul (x ^ j) (j + 1) (k + 1), ← add_assoc, add_sub_cancel_right]
    have e2 : d ^ (k + 1) * x ^ n - (-(((k : ℂ) + 1) * c)) • x ^ j =
        d * (d ^ k * x ^ n - c • x ^ (j + 1)) + c • (x ^ j * (x * d + ((n + 1 : ℕ) : A))) := by
      rw [pow_succ' d k, mul_assoc, mul_sub, mul_smul_comm, e1]
      module
    rw [e2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem)
      (Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ hg))

end Generic

/-- The defining relation of the Weyl algebra. -/
lemma rel_dx : d * x = x * d + 1 := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := weylRel)
    (x := FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) (y := FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 + 1)
    ⟨rfl, rfl⟩
  rw [map_mul, map_add, map_mul, map_one] at h
  exact h

end OMA.P_mo_446963

open OMA.P_mo_446963

theorem OMA.solution : type_of% @OMA.S_mo_446963.main := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h : d * x = x * d + 1 := rel_dx
  let f : A1 →ₗ[A1] A1 ⧸ Submodule.span A1 {x} :=
    (Submodule.span A1 {x}).mkQ ∘ₗ LinearMap.toSpanSingleton A1 A1 (d ^ n)
  have hf : ∀ P, f P = Submodule.Quotient.mk (P * d ^ n) := fun _ => rfl
  have hLker : Submodule.span A1 {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A1)} ≤
      LinearMap.ker f := by
    rw [Submodule.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero]
    rcases hg with rfl | rfl
    · exact I1 h n
    · exact I2 h n
  let Φ := (Submodule.span A1 {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A1)}).liftQ f hLker
  have hΦ : ∀ P, Φ (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P * d ^ n) :=
    fun _ => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker, hΦ, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc, hmem⟩ := I3 h n n 0 (by omega)
    have h1 : P * d ^ n * x ^ n ∈
        Submodule.span A1 {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A1)} := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
      rw [← ha, smul_eq_mul, mul_assoc, ← pow_succ']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have h2 := Submodule.smul_mem _ P hmem
    have h3 : c • P ∈ Submodule.span A1 {x ^ (n + 1), x * d + ((n + 1 : ℕ) : A1)} := by
      have e : c • P = P * d ^ n * x ^ n - P • (d ^ n * x ^ n - c • x ^ 0) := by
        rw [smul_eq_mul, pow_zero, mul_sub, mul_smul_comm, mul_one, mul_assoc]
        abel
      rw [e]
      exact Submodule.sub_mem _ h1 h2
    have h4 := Submodule.smul_of_tower_mem _ c⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h4
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, hc, hmem⟩ := I4 h n
    refine ⟨Submodule.Quotient.mk (c⁻¹ • (Q * x ^ n)), ?_⟩
    rw [hΦ, Submodule.Quotient.eq]
    have e : c⁻¹ • (Q * x ^ n) * d ^ n - Q = c⁻¹ • (Q • (x ^ n * d ^ n - c • (1 : A1))) := by
      rw [smul_eq_mul, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul,
        inv_mul_cancel₀ hc, one_smul, smul_mul_assoc, mul_assoc]
    rw [e]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ Q hmem)
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩
