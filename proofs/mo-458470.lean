import OMAStatements.S_mo_458470
import Mathlib

private theorem formula {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (c d : k)
    (h : ∀ i j, M i j = d + if i = j then c else 0) (v : Fin n → k) :
    M.mulVec v = c • v + (d * ∑ i, v i) • (fun _ => (1 : k)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, h, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, ← Finset.mul_sum]
  ring

private theorem comm_of_formula {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (c d : k) (h : ∀ v, M.mulVec v = c • v + (d * ∑ i, v i) • (fun _ => (1 : k)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n → k) : M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  rw [h, h]
  have : ∑ i, (v ∘ σ) i = ∑ i, v i := Equiv.sum_comp σ v
  rw [this]
  funext i
  simp

private theorem sides {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (c d : k) (h : ∀ v, M.mulVec v = c • v + (d * ∑ i, v i) • (fun _ => (1 : k))) :
    M.mulVec (fun _ => (1 : k)) = (c + d * n) • (fun _ => (1 : k)) ∧
      ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = c • v := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [h]
    funext i
    simp
  · rw [h, hv]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hnk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- every pair (a, b) gives the matrix b I + ((a - b) / n) J
  have build : ∀ a b : k, ∀ v : Fin (m + 2) → k,
      (Matrix.of fun i j => ((a - b) / ((m + 2 : ℕ) : k)) + if i = j then b else 0).mulVec v =
        b • v + ((a - b) / ((m + 2 : ℕ) : k) * ∑ i, v i) • (fun _ => (1 : k)) :=
    fun a b => formula _ b _ (fun i j => rfl)
  refine ⟨fun M => ⟨fun hc => ?_, fun ⟨a, b, h1, h2⟩ => ?_⟩, fun a b => ?_⟩
  · have hent : ∀ (σ : Equiv.Perm (Fin (m + 2))) i j, M (σ i) (σ j) = M i j := by
      intro σ i j
      have := congrFun (hc σ (Pi.single (σ j) 1)) i
      have e : (Pi.single (σ j) (1 : k) : Fin (m + 2) → k) ∘ σ = Pi.single j 1 := by
        funext x
        simp [Pi.single_apply, σ.injective.eq_iff]
      rw [e] at this
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this.symm
    have hform : ∀ i j, M i j = M 0 1 + if i = j then M 0 0 - M 0 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        have := hent (Equiv.swap 0 i) 0 0
        simp only [Equiv.swap_apply_left] at this
        rw [this]
        ring
      · simp only [hij, if_false, add_zero]
        set τ := Equiv.swap (0 : Fin (m + 2)) i
        have hτj : τ j ≠ 0 := by
          intro h0
          have : j = τ 0 := by rw [← h0, Equiv.swap_apply_self]
          rw [Equiv.swap_apply_left] at this
          exact hij this.symm
        have h10 : (1 : Fin (m + 2)) ≠ 0 := by simp
        have := hent (τ * Equiv.swap 1 (τ j)) 0 1
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h10.symm
          hτj.symm, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_self] at this
        exact this
    obtain ⟨hl, hh⟩ := sides M _ _ (formula M _ _ hform)
    exact ⟨_, _, hl, hh⟩
  · intro σ v
    apply comm_of_formula M b ((a - b) / ((m + 2 : ℕ) : k))
    intro w
    set s := ∑ i, w i
    set u : Fin (m + 2) → k := w - (s / ((m + 2 : ℕ) : k)) • (fun _ => (1 : k)) with hu
    have hw : w = u + (s / ((m + 2 : ℕ) : k)) • (fun _ => (1 : k)) := by rw [hu]; abel
    have hs : ∑ i, u i = 0 := by
      simp only [hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h2 _ hs, h1]
    funext i
    simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  · refine ⟨_, comm_of_formula _ _ _ (build a b), ?_⟩
    obtain ⟨hl, hh⟩ := sides _ _ _ (build a b)
    refine ⟨?_, hh⟩
    rw [hl]
    congr 1
    field_simp
    ring
