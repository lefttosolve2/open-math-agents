import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1
import Mathlib

lemma erdos142_h2_next_mod (M x d i : ℕ) (hd : d < M) :
    (x + (i + 1) * d) % M = ((x + i * d) % M + d) % M := by
  rw [show x + (i + 1) * d = x + i * d + d by ring]
  rw [Nat.add_mod]
  rw [Nat.mod_eq_of_lt hd]

lemma erdos142_h2_step_classify (N k x d i : ℕ) (hN : 0 < N)
    (hd : d < 4 * N) (hi : i + 1 < k)
    (h : ∀ j < k, (x + j * d) % (4 * N) ∈ Finset.Icc 1 N) :
    (x + i * d) % (4 * N) + d ≤ N ∨
    4 * N ≤ (x + i * d) % (4 * N) + d := by
  let M := 4 * N
  have hM : 0 < M := by dsimp [M]; omega
  have hdM : d < M := by simpa [M] using hd
  have ha := Finset.mem_Icc.mp (h i (by omega))
  have hb := Finset.mem_Icc.mp (h (i + 1) hi)
  have ha' : (x + i * d) % M ≤ N := by simpa [M] using ha.2
  have hb' : 1 ≤ (x + (i + 1) * d) % M := by simpa [M] using hb.1
  have hb'' : (x + (i + 1) * d) % M ≤ N := by simpa [M] using hb.2
  have haM : (x + i * d) % M < M := Nat.mod_lt _ hM
  have hsumlt : (x + i * d) % M + d < 2 * M := by omega
  have heq := erdos142_h2_next_mod M x d i hdM
  have hmod : ((x + i * d) % M + d) % M = (x + i * d) % M + d ∨
      ((x + i * d) % M + d) % M = (x + i * d) % M + d - M := by
    by_cases hc : (x + i * d) % M + d < M
    · exact Or.inl (Nat.mod_eq_of_lt hc)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases hmod with hm | hm
  · left
    rw [heq, hm] at hb''
    simpa [M] using hb''
  · right
    rw [heq, hm] at hb'
    have hpos : 1 ≤ ((x + i * d) % M + d) - M := by omega
    have hge : M ≤ (x + i * d) % M + d := by omega
    simpa [M] using hge

lemma erdos142_h2_seq_forward (k d : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ j, j + 1 < k → r (j + 1) = r j + d) :
    ∀ i < k, r 0 + i * d = r i := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i < k := by omega
      have hs := hstep i hi
      have hf := ih hi'
      rw [hs, ← hf]
      ring

lemma erdos142_h2_seq_backward (k q : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ j, j + 1 < k → r j = r (j + 1) + q) :
    ∀ i < k, r (k - 1 - i) = r (k - 1) + i * q := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i < k := by omega
      have hidx1 : k - 1 - (i + 1) + 1 = k - 1 - i := by omega
      have hidx2 : k - 1 - (i + 1) + 1 < k := by omega
      have hs := hstep (k - 1 - (i + 1)) hidx2
      rw [hidx1] at hs
      have hf := ih hi'
      rw [hs, hf]
      ring

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1.H2
  intro N k x d hdpos hdlt h
  have hN : 0 < N := by omega
  by_cases hk : k ≤ 1
  · refine ⟨x % (4 * N), 1, by omega, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    refine ⟨0, by omega, ?_⟩
    simp
  · have hk2 : 2 ≤ k := by omega
    let M := 4 * N
    let r : ℕ → ℕ := fun j => (x + j * d) % M
    have hM : 0 < M := by dsimp [M]; omega
    have hdM : d < M := by simpa [M] using hdlt
    have hqpos : 0 < M - d := by omega
    have hmem : ∀ j < k, r j ∈ Finset.Icc 1 N := by
      intro j hj
      simpa [r, M] using h j hj
    by_cases hdN : d < N
    · have hstep : ∀ j, j + 1 < k → r (j + 1) = r j + d := by
        intro j hj
        have hjm := Finset.mem_Icc.mp (hmem j (by omega))
        have hsumlt : r j + d < M := by dsimp [M]; omega
        have hnext : r (j + 1) = (r j + d) % M := by
          simpa [r] using erdos142_h2_next_mod M x d j hdM
        rw [hnext, Nat.mod_eq_of_lt hsumlt]
      refine ⟨r 0, d, hdpos, ?_⟩
      intro i hi
      refine ⟨i, hi, ?_⟩
      have hseq := erdos142_h2_seq_forward k d r hstep i hi
      simpa [r, M] using hseq
    · have hdge : 3 * N ≤ d := by
        have hc0 := erdos142_h2_step_classify N k x d 0 hN hdlt (by omega) h
        have h0 := Finset.mem_Icc.mp (h 0 (by omega))
        rcases hc0 with hsmall | hlarge
        · have : d < N := by omega
          exact (hdN this).elim
        · omega
      have hstep : ∀ j, j + 1 < k → r j = r (j + 1) + (M - d) := by
        intro j hj
        have hjm := Finset.mem_Icc.mp (hmem j (by omega))
        have hnext : r (j + 1) = (r j + d) % M := by
          simpa [r] using erdos142_h2_next_mod M x d j hdM
        have hc := erdos142_h2_step_classify N k x d j hN hdlt hj h
        have hc' : r j + d ≤ N ∨ M ≤ r j + d := by
          simpa [r, M] using hc
        have hw : M ≤ r j + d := by
          rcases hc' with hsmall | hlarge
          · have : N < r j + d := by omega
            omega
          · exact hlarge
        have hrlt : r j < M := by
          simpa [r] using Nat.mod_lt (x + j * d) hM
        have hsublt : r j + d - M < M := by omega
        have hwrap : (r j + d) % M = r j + d - M := by
          rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt hsublt]
        rw [hnext, hwrap]
        omega
      refine ⟨r (k - 1), M - d, hqpos, ?_⟩
      intro i hi
      let t := k - 1 - i
      have ht : t < k := by dsimp [t]; omega
      refine ⟨t, ht, ?_⟩
      have hseq := erdos142_h2_seq_backward k (M - d) r hstep i hi
      simpa [r, M, t] using hseq.symm
