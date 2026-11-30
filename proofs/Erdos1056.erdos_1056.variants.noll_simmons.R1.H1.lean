import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1

/-!
# Proof of `OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1`

Proves the factorial telescoping identity
`(a - 1)! * ∏ n ∈ Finset.Ico a b, n = (b - 1)!` for `1 ≤ a ≤ b`, then inducts
over `i : Fin (k + 1)` to show `AllModProdEqualsOne p b` makes all `(b i - 1)!`
mutually congruent modulo `p`, yielding a strictly increasing sequence
`Q i = b i - 1 < p` of length `k + 1` (hence for all `k ≥ 2`).
-/

private lemma factorial_mul_prod_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1).factorial * ∏ n ∈ Finset.Ico a b, n = (b - 1).factorial := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, ← mul_assoc, ih]
    have hm1 : m = (m - 1) + 1 := by omega
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.factorial_succ]
    conv_rhs => rw [← hm1, mul_comm]

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1 := by
  intro hH2
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨p, hp, b, hb_mono, hb0, hblast, hall⟩ := hH2 (k - 1) (by omega)
  have hkk : (k - 1) + 1 = k := by omega
  let e : Fin k ≃o Fin ((k - 1) + 1) := Fin.castOrderIso hkk.symm
  let Q : Fin k → ℕ := fun i => b (e i) - 1
  have hb_ge1 : ∀ j : Fin ((k - 1) + 1), 1 ≤ b j := fun j =>
    le_trans hb0 (hb_mono.monotone (Fin.zero_le j))
  have hb_lep : ∀ j : Fin ((k - 1) + 1), b j ≤ p := fun j =>
    le_trans (hb_mono.monotone (by
      show j.1 ≤ k - 1
      omega)) hblast
  have hQ_mono : StrictMono Q := by
    intro i j hij
    have hlt : b (e i) < b (e j) := hb_mono (e.strictMono hij)
    have hi1 : 1 ≤ b (e i) := hb_ge1 (e i)
    dsimp only [Q]
    omega
  have hQ_lt : ∀ i : Fin k, Q i < p := by
    intro i
    have h1 := hb_ge1 (e i)
    have h2 := hb_lep (e i)
    dsimp only [Q]
    omega
  have hstep : ∀ m : ℕ, (hm : m < (k - 1) + 1) →
      (b ⟨m, hm⟩ - 1).factorial ≡ (b ⟨0, Nat.zero_lt_succ (k - 1)⟩ - 1).factorial [MOD p] := by
    intro m
    induction m with
    | zero => intro _; exact Nat.ModEq.refl _
    | succ m ih =>
      intro hm
      have hm0 : m < k - 1 := by omega
      have hprev := ih (by omega)
      have hmod1 : (∏ n ∈ Finset.Ico (b ⟨m, by omega⟩) (b ⟨m + 1, hm⟩), n) ≡ 1 [MOD p] := by
        have h := hall ⟨m, hm0⟩
        have hcast : (⟨m, hm0⟩ : Fin (k - 1)).castSucc = ⟨m, by omega⟩ := rfl
        have hsucc : (⟨m, hm0⟩ : Fin (k - 1)).castSucc + 1 = ⟨m + 1, hm⟩ := by
          apply Fin.ext
          have h1 : (1 : Fin ((k - 1) + 1)).val = 1 := by
            rw [Fin.val_one']
            exact Nat.mod_eq_of_lt (by omega)
          simp only [Fin.val_add, Fin.val_castSucc, h1]
          exact Nat.mod_eq_of_lt hm
        rw [hsucc, hcast] at h
        exact h
      have htele : (b ⟨m, by omega⟩ - 1).factorial *
          (∏ n ∈ Finset.Ico (b ⟨m, by omega⟩) (b ⟨m + 1, hm⟩), n) =
          (b ⟨m + 1, hm⟩ - 1).factorial :=
        factorial_mul_prod_Ico (hb_ge1 ⟨m, by omega⟩)
          (le_of_lt (hb_mono (show (⟨m, by omega⟩ : Fin ((k - 1) + 1)) < ⟨m + 1, hm⟩ by
            exact Nat.lt_succ_self m)))
      calc
        (b ⟨m + 1, hm⟩ - 1).factorial
            = (b ⟨m, by omega⟩ - 1).factorial *
                (∏ n ∈ Finset.Ico (b ⟨m, by omega⟩) (b ⟨m + 1, hm⟩), n) := htele.symm
        _ ≡ (b ⟨m, by omega⟩ - 1).factorial * 1 [MOD p] := Nat.ModEq.mul_left _ hmod1
        _ = (b ⟨m, by omega⟩ - 1).factorial := mul_one _
        _ ≡ (b ⟨0, Nat.zero_lt_succ (k - 1)⟩ - 1).factorial [MOD p] := hprev
  refine ⟨p, hp, Q, hQ_mono, hQ_lt, fun i j => ?_⟩
  exact (hstep (e i).1 (e i).2).trans (hstep (e j).1 (e j).2).symm
