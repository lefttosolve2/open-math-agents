import OMAReductions.R_Erdos51_erdos_51_R1

-- Credit: @Oceanswave
/-! Recursive strictly-increasing sequence extraction and subtype-filter bridge
(`Erdos51.erdos_51.R1.H1`). -/

open Filter
open scoped Nat Classical

private lemma exists_gt_of_oracle
    (h2 : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k)
    (B K : ℕ) :
    ∃ a m : ℕ, B < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k := by
  let M_B : ℕ := (Finset.range (B + 1)).sup (fun x => sInf {k : ℕ | φ k = x})
  obtain ⟨a, m, ha_pos, hphi, hmul, hmin⟩ := h2 (max K (M_B + 1))
  have hBa : B < a := by
    by_contra hle
    push Not at hle
    have hmem : a ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
    have hsInf : sInf {k : ℕ | φ k = a} = m :=
      le_antisymm (Nat.sInf_le hphi) (le_csInf ⟨m, hphi⟩ fun k hk => hmin k hk)
    have hm_le : m ≤ M_B := by
      rw [← hsInf]
      exact Finset.le_sup (f := fun x => sInf {k : ℕ | φ k = x}) hmem
    have h1 : M_B + 1 ≤ max K (M_B + 1) := le_max_right _ _
    have h2' : max K (M_B + 1) ≤ max K (M_B + 1) * a := Nat.le_mul_of_pos_right _ ha_pos
    omega
  have hKa : K * a ≤ m := (Nat.mul_le_mul_right a (le_max_left K (M_B + 1))).trans hmul
  exact ⟨a, m, hBa, hphi, hKa, hmin⟩

private noncomputable def buildSeq
    (h2 : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k) :
    ℕ → ℕ
  | 0 => Classical.choose (exists_gt_of_oracle h2 0 0)
  | j + 1 => Classical.choose (exists_gt_of_oracle h2 (buildSeq h2 j) (j + 1))

private lemma buildSeq_strictMono
    (h2 : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k) :
    StrictMono (buildSeq h2) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have hspec := Classical.choose_spec (exists_gt_of_oracle h2 (buildSeq h2 j) (j + 1))
  obtain ⟨_, hlt, _⟩ := hspec
  exact hlt

private lemma buildSeq_spec
    (h2 : ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k)
    (j : ℕ) :
    0 < buildSeq h2 j ∧
    ∃ m : ℕ, φ m = buildSeq h2 j ∧ j * buildSeq h2 j ≤ m ∧ ∀ k : ℕ, φ k = buildSeq h2 j → m ≤ k := by
  cases j with
  | zero =>
    obtain ⟨m, hgt, hphi, hmul, hmin⟩ := Classical.choose_spec (exists_gt_of_oracle h2 0 0)
    exact ⟨hgt, m, hphi, hmul, hmin⟩
  | succ j =>
    obtain ⟨m, hgt, hphi, hmul, hmin⟩ :=
      Classical.choose_spec (exists_gt_of_oracle h2 (buildSeq h2 j) (j + 1))
    exact ⟨Nat.zero_lt_of_lt hgt, m, hphi, hmul, hmin⟩

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1.H1 := by
  intro h2
  let seq := buildSeq h2
  have hsm : StrictMono seq := buildSeq_strictMono h2
  let A : Set ℕ := Set.range seq
  let n : A → ℕ := fun a => sInf (φ ⁻¹' {(a : ℕ)})
  have hA_inf : A.Infinite := Set.infinite_range_of_injective hsm.injective
  have hleast : ∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a) := by
    intro a
    obtain ⟨j, hj⟩ := a.2
    obtain ⟨_, m, hphi, _, hmin⟩ := buildSeq_spec h2 j
    have hm_least : IsLeast (φ ⁻¹' {(a : ℕ)}) m := by
      refine ⟨?_, ?_⟩
      · show φ m = (a : ℕ)
        exact hphi.trans hj
      · intro k hk
        exact hmin k (hk.trans hj.symm)
    have hna : n a = m := hm_least.csInf_eq
    rwa [hna]
  refine ⟨A, n, hA_inf, hleast, ?_⟩
  rw [tendsto_atTop_atTop]
  intro b
  set J : ℕ := ⌈b⌉₊
  refine ⟨⟨seq J, ⟨J, rfl⟩⟩, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ := a.2
  have hJ_le_j : J ≤ j := by
    have hle : seq J ≤ seq j := by
      have ha' : seq J ≤ (a : ℕ) := ha
      rwa [← hj] at ha'
    exact hsm.le_iff_le.mp hle
  obtain ⟨hpos, m, hphi, hmul, hmin⟩ := buildSeq_spec h2 j
  have hm_eq : n a = m := by
    have h1 := hleast a
    have h2' : IsLeast (φ ⁻¹' {(a : ℕ)}) m := ⟨hphi.trans hj, fun k hk => hmin k (hk.trans hj.symm)⟩
    exact h1.unique h2'
  have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := by
    rw [← hj]
    exact_mod_cast hpos
  have hmul_r : (j : ℝ) * ((a : ℕ) : ℝ) ≤ (n a : ℝ) := by
    rw [hm_eq, ← hj]
    exact_mod_cast hmul
  have hj_le : (j : ℝ) ≤ (n a : ℝ) / ((a : ℕ) : ℝ) := (le_div_iff₀ ha_pos).mpr hmul_r
  have hb_le : b ≤ (J : ℝ) := Nat.le_ceil b
  have hJj_r : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJ_le_j
  exact hb_le.trans (hJj_r.trans hj_le)
