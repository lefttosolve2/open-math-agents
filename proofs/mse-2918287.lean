import OMAStatements.S_mse_2918287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2918287.main := by
  intro U V hU0 hV0 hU hV
  have hinv : ∀ n, 0 < U n ∧ U n ≤ V n := by
    intro n
    induction n with
    | zero =>
      rw [hU0, hV0]
      norm_num
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hu := hU k
      have hp : 0 < U (k + 1) := by rw [hu]; linarith
      refine ⟨hp, ?_⟩
      rw [hV k, Real.le_sqrt' hp]
      have : U (k + 1) ≤ V k := by rw [hu]; linarith
      nlinarith
  have hVd : ∀ n, V (n + 1) ≤ V n := by
    intro n
    obtain ⟨h1, h2⟩ := hinv n
    have hu := hU n
    have h3 : U (n + 1) ≤ V n := by rw [hu]; linarith
    have h4 : 0 < U (n + 1) := by rw [hu]; linarith
    rw [hV n, Real.sqrt_le_left (by linarith)]
    nlinarith
  have hUi : ∀ n, U n ≤ U (n + 1) := by
    intro n
    rw [hU n]
    linarith [(hinv n).2]
  have hdiff : ∀ n, V n - U n ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hU0, hV0]
      norm_num
    | succ k ih =>
      rw [pow_succ]
      have h1 := hVd k
      have h2 := hU k
      linarith
  have hbdd : BddAbove (Set.range U) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := (hinv n).2
    have h2 : V n ≤ V 0 := antitone_nat_of_succ_le hVd (Nat.zero_le n)
    rw [hV0] at h2
    linarith
  have hUt := tendsto_atTop_ciSup (monotone_nat_of_le_succ hUi) hbdd
  have hd : Filter.Tendsto (fun n => V n - U n) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => by linarith [(hinv n).2]) hdiff
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨_, hUt, ?_⟩
  have := hUt.add hd
  simpa using this
