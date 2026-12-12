import OMAStatements.S_mo_393807

open OMA.S_mo_393807 Finset

namespace OMA.R_mo_393807_R1

/-!
A table of vectors answers any list of requests for unit vectors using
disjoint subsums. It can encode a block of signed updates to arbitrary
bins, even when all the updates in a given row hit the same bin.
The second step asks for integer tests built from such blocks. The tests
need only detect a nonzero row sum. The number of updates in each row
and the number of bins of a block are both m, at cost at most w inputs
up to a fixed factor, provided m^(b+1) ≤ w^b.
-/

def H1 : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
    k ^ b ≤ D * n ^ (b + 1) ∧
    ∃ c : Fin k → Fin n → ℝ, ∀ a : Fin n → Fin n,
      ∃ S : Fin n → Finset (Fin k), (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        ∀ i l, ∑ t ∈ S i, c t l = if a i = l then 1 else 0

def H2 : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∃ (g : ℕ) (m w : Fin g → ℕ),
      (∀ a, 1 ≤ m a ∧ (m a) ^ (b + 1) ≤ (w a) ^ b) ∧
      ((∑ a, w a : ℕ) : ℝ) ≤ C * n * Real.log n ∧
      ∃ (addr : ∀ a, Fin n → Fin (m a) → Fin (m a))
        (pos : ∀ a, Fin n → Fin (m a) → Fin n)
        (sgn : ∀ a, Fin n → Fin (m a) → ℤ),
        (∀ a i j, sgn a i j = -1 ∨ sgn a i j = 0 ∨ sgn a i j = 1) ∧
        ∀ z : Fin n → Fin n → ℤ,
          (∀ a l, (∑ i, ∑ j, if addr a i j = l then
            sgn a i j * z i (pos a i j) else 0) = 0) →
          ∀ i, ∑ j, z i j = 0

/-- A nonzero quotient class can be detected on one basis coordinate.
We work over the rationals even when the entries of the matrices are real. -/
lemma separate {V : Type} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (x : V) (hx : x ∉ W) :
    ∃ φ : V →ₗ[ℚ] ℚ, (∀ y ∈ W, φ y = 0) ∧ φ x ≠ 0 := by
  classical
  let basis := Module.Free.chooseBasis ℚ (V ⧸ W)
  have some_coord : ∃ i, basis.coord i (W.mkQ x) ≠ 0 := by
    by_contra! h
    apply hx
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply basis.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact h i
  obtain ⟨i, hi⟩ := some_coord
  refine ⟨(basis.coord i).comp W.mkQ, ?_, hi⟩
  intro y hy
  rw [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]

lemma clear_denominators {I : Type} [Fintype I] (r : I → ℚ) :
    ∃ (d : ℚ) (z : I → ℤ), d ≠ 0 ∧ ∀ i, (z i : ℚ) = d * r i := by
  classical
  let D := ∏ i, (r i).den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Rat.den_ne_zero _
  have ex (i : I) : ∃ a : ℤ, (a : ℚ) = D * r i := by
    obtain ⟨k, hk⟩ : (r i).den ∣ D := dvd_prod_of_mem (fun j ↦ (r j).den) (mem_univ i)
    refine ⟨(k : ℤ) * (r i).num, ?_⟩
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (k : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  choose z hz using ex
  exact ⟨D, z, by exact_mod_cast hd, hz⟩

/-- The integer nullspace test gives real span membership.
Apply a separating functional to the matrix units and clear denominators. -/
lemma detect {n g : ℕ} (m : Fin g → ℕ)
    (f : ∀ a, Fin n → Fin (m a) → Fin (m a))
    (p : ∀ a, Fin n → Fin (m a) → Fin n) (s : ∀ a, Fin n → Fin (m a) → ℤ)
    (test : ∀ z : Fin n → Fin n → ℤ,
      (∀ a l, (∑ i, ∑ j, if f a i j = l then s a i j * z i (p a i j) else 0) = 0) →
      ∀ i, ∑ j, z i j = 0)
    (W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (mem : ∀ a l, (∑ i, ∑ j, if f a i j = l then
      s a i j • Matrix.single i (p a i j) (1 : ℝ) else 0) ∈ W) (u : Fin n) :
    outputMat u ∈ W := by
  classical
  by_contra hu
  obtain ⟨φ, hφ, hne⟩ := separate (W.restrictScalars ℚ) (outputMat u) hu
  obtain ⟨d, z, hd, hz⟩ := clear_denominators
    (fun ij : Fin n × Fin n ↦ φ (Matrix.single ij.1 ij.2 (1 : ℝ)))
  have scale (i j : Fin n) : (z (i, j) : ℚ) = d * φ (Matrix.single i j (1 : ℝ)) := hz (i, j)
  have zero (a : Fin g) (l : Fin (m a)) :
      (∑ i, ∑ j, if f a i j = l then s a i j * z (i, p a i j) else 0) = 0 := by
    have e := congrArg (fun x : ℚ ↦ d * x) (hφ _ (mem a l))
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, scale]
    simp only [map_sum, apply_ite φ, map_zsmul, map_zero] at e
    simp only [zsmul_eq_mul, mul_sum, mul_ite, mul_zero] at e
    simpa only [mul_left_comm d] using e
  have zsum := test (fun i j ↦ z (i, j)) zero u
  have out : outputMat u = ∑ j, Matrix.single u j (1 : ℝ) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, outputMat, ite_and, eq_comm]
  apply hne
  apply (mul_eq_zero.mp (show d * φ (outputMat u) = 0 from ?_)).resolve_left hd
  rw [out, map_sum, mul_sum]
  simpa only [Int.cast_sum, scale, Int.cast_zero] using congrArg (Int.cast : ℤ → ℚ) zsum

/-- In one block, arbitrary signed updates to m bins in each row can be
synthesized using k admissible matrices. Each row asks for its own list of
bin addresses, and different rows can use the same table in parallel. -/
lemma pack {n m k : ℕ} (c : Fin k → Fin m → ℝ)
    (hc : ∀ a : Fin m → Fin m, ∃ S : Fin m → Finset (Fin k),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i l, ∑ t ∈ S i, c t l = if a i = l then 1 else 0)
    (f : Fin n → Fin m → Fin m) (p : Fin n → Fin m → Fin n)
    (s : Fin n → Fin m → ℤ) (hs : ∀ i j, s i j = -1 ∨ s i j = 0 ∨ s i j = 1) :
    ∃ A : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ t, IsInput (A t)) ∧
      ∀ l, (∑ i, ∑ j, if f i j = l then s i j • Matrix.single i (p i j) (1 : ℝ)
        else 0) = ∑ t, c t l • A t := by
  classical
  choose S hd hr using fun i ↦ hc (f i)
  let X (i : Fin n) (j : Fin m) := s i j • Matrix.single i (p i j) (1 : ℝ)
  let A (t : Fin k) := ∑ i, ∑ j, if t ∈ S i j then X i j else 0
  refine ⟨A, ?_, ?_⟩
  · intro t
    have entry (i b : Fin n) :
        A t i b = ∑ j, if t ∈ S i j then X i j i b else 0 := by
      simp only [A, Matrix.sum_apply]
      rw [Fintype.sum_eq_single i]
      · apply sum_congr rfl
        intro j _
        split <;> rfl
      · intro u h
        apply sum_eq_zero
        intro j _
        split
        · simp [X, h]
        · rfl
    have row (i : Fin n) : ∃ v : ℝ, ∃ b : Fin n, (v = -1 ∨ v = 0 ∨ v = 1) ∧
        ∀ a, A t i a = if b = a then v else 0 := by
      by_cases h : ∃ j, t ∈ S i j
      · obtain ⟨j, hj⟩ := h
        refine ⟨s i j, p i j, ?_, ?_⟩
        · rcases hs i j with h | h | h <;> simp [h]
        intro a
        rw [entry, Fintype.sum_eq_single j, if_pos hj]
        · simp [X, Matrix.single_apply, zsmul_eq_mul]
        intro l hl
        exact if_neg fun ht ↦ disjoint_left.mp (hd i l j hl) ht hj
      refine ⟨0, i, Or.inr (Or.inl rfl), ?_⟩
      intro a
      push Not at h
      simp [entry, h]
    constructor
    · intro i a
      obtain ⟨v, b, hv, eq⟩ := row i
      rw [eq]
      split
      · exact hv
      · exact Or.inr (Or.inl rfl)
    · intro i a b ha hb
      obtain ⟨v, u, _, eq⟩ := row i
      rw [eq] at ha hb
      exact (of_not_not fun h : u ≠ a ↦ ha (if_neg h)).symm.trans
        (of_not_not fun h : u ≠ b ↦ hb (if_neg h))
  · intro l
    simp only [A, smul_sum]
    rw [sum_comm (f := fun t i ↦ ∑ j, c t l • (if t ∈ S i j then X i j else 0))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm (f := fun t j ↦ c t l • (if t ∈ S i j then X i j else 0))]
    refine sum_congr rfl fun j _ ↦ ?_
    have hf : (univ.filter fun t ↦ t ∈ S i j) = S i j := by ext; simp
    simp only [smul_ite, smul_zero, ← sum_filter, hf, ← sum_smul, hr]
    split <;> simp [X]

/-- Each block uses at most a constant times its prescribed weight. -/
lemma price {k m w D b : ℕ} (hb : 1 ≤ b) (hk : k ^ b ≤ D * m ^ (b + 1))
    (hm : m ^ (b + 1) ≤ w ^ b) : k ≤ (D + 1) * w := by
  apply (Nat.pow_le_pow_iff_left (by omega : b ≠ 0)).mp
  rw [mul_pow]
  refine hk.trans (Nat.mul_le_mul ?_ hm)
  exact (Nat.le_succ D).trans (Nat.le_self_pow (by omega : b ≠ 0) _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_393807.main := by
  classical
  intro tables blocks
  obtain ⟨b, hb, C, hx⟩ := blocks
  obtain ⟨D, ht⟩ := tables b hb
  refine ⟨(D + 1 : ℝ) * C, ?_⟩
  intro n hn
  obtain ⟨g, m, w, hm, budget, f, p, s, hs, test⟩ := hx n hn
  choose k hk c hc using fun a ↦ ht (m a) (hm a).1
  choose A hA ha using fun a ↦ pack (c a) (hc a) (f a) (p a) (s a) (hs a)
  let T := Σ a, Fin (k a)
  let e := Fintype.equivFin T
  let M (i : Fin (Fintype.card T)) := A (e.symm i).1 (e.symm i).2
  refine ⟨Fintype.card T, ?_, M, fun i ↦ hA _ _, ?_⟩
  · have bound : Fintype.card T ≤ (D + 1) * ∑ a, w a := by
      simp only [T, Fintype.card_sigma, Fintype.card_fin, mul_sum]
      exact sum_le_sum fun a _ ↦ price hb (hk a) (hm a).2
    calc
      _ ≤ (D + 1 : ℝ) * ((∑ a, w a : ℕ) : ℝ) := by exact_mod_cast bound
      _ ≤ (D + 1 : ℝ) * (C * n * Real.log n) := mul_le_mul_of_nonneg_left budget (by positivity)
      _ = _ := by ring
  intro u
  apply detect m f p s test _ _ u
  intro a l
  rw [ha a l]
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨e ⟨a, t⟩, congrArg (fun x : T ↦ A x.1 x.2) (e.symm_apply_apply ⟨a, t⟩)⟩

end OMA.R_mo_393807_R1
