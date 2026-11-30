import OMAStatements.S_arxiv_2606_28689

open OMA.S_arxiv_2606_28689 in
theorem nullc (n : ℕ) (i j : Fin n) (hij : i ≠ j) (s p q : ℝ) (h : s^2 = p^2+q^2)
    (ℓ : Fin (n+1) → ℝ) (hl : ℓ = s • (Pi.single 0 1 : Fin (n+1) → ℝ) + p • Pi.single i.succ 1 + q • Pi.single j.succ 1) :
    mink n ℓ ℓ = 0 := by
  subst hl
  have h1 : ∀ k : Fin n, ((s • (Pi.single 0 1 : Fin (n+1) → ℝ) + p • Pi.single i.succ 1 + q • Pi.single j.succ 1 : Fin (n+1) → ℝ) k.succ)^2
      = p^2 * (if k = i then 1 else 0) + q^2 * (if k = j then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [Fin.succ_ne_zero, hij, hij.symm]
    · by_cases hk2 : k = j
      · subst hk2; simp [Pi.single_apply, Fin.succ_ne_zero, hij, hk]
      · simp [Pi.single_apply, Fin.succ_ne_zero, hk, hk2, (Fin.succ_injective _).ne hk, (Fin.succ_injective _).ne hk2]
  unfold mink
  simp only [← sq, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Pi.single_apply, h]

open OMA.S_arxiv_2606_28689 in
theorem nulli (n : ℕ) (i : Fin n) (s p : ℝ) (h : s^2 = p^2)
    (ℓ : Fin (n+1) → ℝ) (hl : ℓ = s • (Pi.single 0 1 : Fin (n+1) → ℝ) + p • Pi.single i.succ 1) :
    mink n ℓ ℓ = 0 := by
  subst hl
  have h1 : ∀ k : Fin n, ((s • (Pi.single 0 1 : Fin (n+1) → ℝ) + p • Pi.single i.succ 1 : Fin (n+1) → ℝ) k.succ)^2
      = p^2 * (if k = i then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [Pi.single_apply, Fin.succ_ne_zero]
    · simp [Pi.single_apply, Fin.succ_ne_zero, hk, (Fin.succ_injective _).ne hk]
  unfold mink
  simp only [← sq, h1, ← Finset.mul_sum]
  simp [Pi.single_apply, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n hn T hT h
  set e : Fin (n+1) → (Fin (n+1) → ℝ) := fun k => Pi.single k 1 with he
  set a := T (e 0) (e 0) with ha
  have key1 : ∀ i : Fin n, T (e 0) (e i.succ) = 0 ∧ T (e i.succ) (e i.succ) = -a := by
    intro i
    have A := h (1 • e 0 + 1 • e i.succ) (by simp [he]) (nulli n i 1 1 (by norm_num) _ rfl)
    have B := h (1 • e 0 + (-1) • e i.succ) (by simp [he]) (nulli n i 1 (-1) (by norm_num) _ rfl)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hT (e i.succ) (e 0)] at A B
    constructor <;> linarith
  have key2 : ∀ i j : Fin n, i ≠ j → T (e i.succ) (e j.succ) = 0 := by
    intro i j hij
    have A := h (5 • e 0 + 3 • e i.succ + 4 • e j.succ) (by simp [he]) (nullc n i j hij 5 3 4 (by norm_num) _ rfl)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hT (e i.succ) (e 0), hT (e j.succ) (e 0), hT (e j.succ) (e i.succ)] at A
    have := key1 i
    have := key1 j
    linarith
  refine ⟨-a, fun x y => ?_⟩
  have hx : ∀ x : Fin (n+1) → ℝ, x = ∑ k, x k • e k := by
    intro x; ext m; simp [he, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx x, hx y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := n), OMA.S_arxiv_2606_28689.mink]
  have k0 : ∀ i : Fin n, T (e i.succ) (e 0) = 0 := fun i => by rw [hT]; exact (key1 i).1
  have k3 : ∀ j : Fin n, ∑ i : Fin n, x i.succ * T (e i.succ) (e j.succ) = x j.succ * (-a) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [(key1 j).2]
    · intro i _ hij; rw [key2 i j hij, mul_zero]
    · simp
  simp only [k0, k3, fun i : Fin n => (key1 i).1, mul_zero, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
  rw [← ha, mul_add, Finset.mul_sum, mul_neg, neg_mul]
  have : ∀ j : Fin n, y j.succ * (x j.succ * -a) = -a * (x j.succ * y j.succ) := fun j => by ring
  simp only [this, ← Finset.mul_sum]
  ring
