import OMAReductions.R_Erdos25_erdos_25_R1

-- Credit: @Oceanswave
/-! Canonical-`ℕ`-residue and Cauchy-completeness bridge (`Erdos25.erdos_25.R1.H1`). -/

open Filter Finset Real Nat Set
open scoped Topology Classical

private lemma int_modEq_iff_nat_mod {x n : ℕ} {a : ℤ} (hn : 0 < n) :
    ((x : ℤ) ≡ a [ZMOD (n : ℤ)]) ↔ x % n = (a % (n : ℤ)).toNat := by
  have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn_z.ne'
  rw [Int.ModEq]
  have hcast : (x : ℤ) % (n : ℤ) = ((x % n : ℕ) : ℤ) := by
    exact_mod_cast rfl
  rw [hcast]
  constructor
  · intro h
    have h1 := congrArg Int.toNat h
    rw [Int.toNat_natCast] at h1
    exact h1
  · intro h
    rw [h, Int.toNat_of_nonneg hnn]

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1.H1 := by
  intro h2 seq_n seq_a hpos hsm
  let r : ℕ → ℕ := fun i => (seq_a i % (seq_n i : ℤ)).toNat
  have hr : ∀ i, r i < seq_n i := by
    intro i
    have hn_z : (0 : ℤ) < (seq_n i : ℤ) := by exact_mod_cast hpos i
    have hlt : seq_a i % (seq_n i : ℤ) < (seq_n i : ℤ) := Int.emod_lt_of_pos (seq_a i) hn_z
    have hnn : 0 ≤ seq_a i % (seq_n i : ℤ) := Int.emod_nonneg (seq_a i) hn_z.ne'
    have hcast : (r i : ℤ) = seq_a i % (seq_n i : ℤ) := Int.toNat_of_nonneg hnn
    have : (r i : ℤ) < (seq_n i : ℤ) := hcast ▸ hlt
    exact_mod_cast this
  let A : Set ℕ := { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) }
  have hmem_iff : ∀ x : ℕ, x ∈ A ↔ ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i := by
    intro x
    simp only [A, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    have hlt : ((x : ℤ) < (seq_n i : ℤ)) ↔ x < seq_n i := by exact_mod_cast Iff.rfl
    rw [hlt, int_modEq_iff_nat_mod (hpos i)]
  let f : ℕ → ℝ := fun n => ∑ k ≤ n with k ∈ A, (k : ℝ)⁻¹ / Real.log n
  have hf_eq : ∀ n : ℕ, f n =
      ∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
        (k : ℝ)⁻¹ / Real.log n := by
    intro n
    dsimp only [f]
    congr 1
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right fun _ => hmem_iff k
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set K : ℕ := max 1 ⌈2 / ε⌉₊
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK_lt : 1 / (K : ℝ) < ε := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 2 / ε ≤ (K : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hε] at h3
      rw [div_lt_iff₀ hK_pos]
      linarith
    obtain ⟨N, hN⟩ := h2 seq_n r hpos hsm hr K hK1
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq, hf_eq m, hf_eq n]
    exact lt_of_le_of_lt (hN m n hm hn) hK_lt
  exact cauchySeq_tendsto_of_complete hcauchy
