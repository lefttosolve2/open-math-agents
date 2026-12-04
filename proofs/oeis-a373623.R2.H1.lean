import OMAReductions.R_oeis_a373623_R2

/-!
Even coverage via recurrent even targets.
Uses the merged reduction by @minimumnz,
open-math-agents, Apache-2.0.
-/

open OMA.S_oeis_a373623
open OMA.R_oeis_a373623_R2

private theorem ec_mem_le_sum
    {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · simp
    · have hh := ih hy
      simp only [List.sum_cons]
      omega

private theorem ec_active :
    ∀ K : ℕ, ∃ k ≥ K, 2 ∣ target (terms k) := by
  intro K
  by_contra hno
  have htodd :
      ∀ k ≥ K, target (terms k) % 2 = 1 := by
    intro k hk
    have hnd : ¬ 2 ∣ target (terms k) :=
      fun hd => hno ⟨k, hk, hd⟩
    have hnz : target (terms k) % 2 ≠ 0 :=
      fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hveven :
      ∀ k ≥ K, ((terms k).headD 0) % 2 = 0 := by
    intro k hk
    have hi := (invariant k).2.2
    have ho := htodd k hk
    omega
  have hconst :
      ∀ k ≥ K, target (terms k) =
        target (terms K) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have heq :
          ((terms (k+1)).headD 0) % 2 =
            ((terms k).headD 0) % 2 := by
        rw [hveven (k+1) (by omega), hveven k hk]
      rw [tstep, if_pos heq]
      exact ih
  let T := target (terms K)
  let S := (terms K).sum
  let m := (2*S+3)*T
  have hT : 1 < T := (invariant K).2.1
  have hmul :
      2*S+3 ≤ (2*S+3)*T :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hbig : S < m := by
    dsimp [m]
    omega
  have hm : 0 < m := by omega
  have hmodT : T % 2 = 1 :=
    htodd K le_rfl
  have hsmallmod : (2*S+3) % 2 = 1 := by omega
  have hmodm : m % 2 = 1 := by
    change ((2*S+3)*T) % 2 = 1
    rw [Nat.mul_mod, hsmallmod, hmodT] <;> decide
  have hbase : m ∉ terms K := by
    intro hmem
    have hh : m ≤ S := ec_mem_le_sum hmem
    omega
  have hnever :
      ∀ k ≥ K, m ∉ terms k := by
    intro k hk hmem
    rcases mem_terms.mp hmem with h1 | h2 | ⟨j,hj,he⟩
    · exact hbase (mem_terms.mpr (Or.inl h1))
    · exact hbase (mem_terms.mpr (Or.inr (Or.inl h2)))
    · by_cases hjK : j ≤ K
      · exact hbase
          (mem_terms.mpr (Or.inr (Or.inr ⟨j,hjK,he⟩)))
      · have hh := hveven j (by omega)
        rw [he] at hh
        omega
  obtain ⟨N, hN⟩ := large m
  let k := max N K
  have hkK : K ≤ k := le_max_right _ _
  have hkN : N ≤ k := le_max_left _ _
  have hd₁ : T ∣ m := by
    dsimp [m]
    exact dvd_mul_left _ _
  have hd₂ : T ∣ target (terms k) := by
    rw [hconst k hkK] <;> exact dvd_rfl
  have hgd : T ∣ m.gcd (target (terms k)) :=
    Nat.dvd_gcd hd₁ hd₂
  have hgle : T ≤ m.gcd (target (terms k)) :=
    Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hm) hgd
  have heligible :
      0 < m ∧ m ∉ terms k ∧
        1 < m.gcd (target (terms k)) :=
    ⟨hm, hnever k hkK, lt_of_lt_of_le hT hgle⟩
  have hmin :
      ((terms (k+1)).headD 0) ≤ m :=
    (selected k).2 heligible
  have hlarge :
      m < ((terms (k+1)).headD 0) :=
    hN (k+1) (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a373623_R2.H1 := by
  intro m hm he
  have hd : 2 ∣ m := by
    rcases he with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  exact force_multiple
    (p := 2) (m := m)
    (by decide) hd (by omega)
    ec_active
