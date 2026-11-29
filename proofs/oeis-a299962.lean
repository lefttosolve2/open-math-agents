import OMAStatements.S_oeis_a299962

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a299962

namespace OMA.S_oeis_a299962.Proof

private lemma collatzStep_pos {m : ℕ} (hm : 0 < m) : 0 < collatzStep m := by
  unfold collatzStep
  split_ifs <;> omega

private lemma collatzStep_iterate_pos {m : ℕ} (hm : 0 < m) :
    ∀ j, 0 < (collatzStep^[j]) m
  | 0 => hm
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos (collatzStep_iterate_pos hm j)

private lemma collatzStep_eq_one {x : ℕ} (hx : 0 < x) (h : collatzStep x = 1) : x = 2 := by
  unfold collatzStep at h
  split_ifs at h <;> omega

private lemma count_ge (c : ℕ) : ∀ n, Nat.count (fun m => c ≤ m) n = n - c
  | 0 => by simp
  | n + 1 => by
    rw [Nat.count_succ, count_ge c n]
    split_ifs <;> omega

private lemma nth_ge (c t : ℕ) : Nat.nth (fun m => c ≤ m) t = c + t := by
  have h := Nat.nth_count (p := fun m => c ≤ m) (n := c + t) (by omega)
  rw [count_ge] at h
  simpa using h

end OMA.S_oeis_a299962.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299962.main := by
  intro hcc
  have hpred1 : (fun m => 0 < m ∧ visits m 1) = (fun m => 1 ≤ m) := by
    funext m
    apply propext
    constructor
    · rintro ⟨hm, -⟩
      omega
    · intro hm
      refine ⟨by omega, ?_⟩
      classical
      have hex := hcc m (by omega)
      exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hpred2 : (fun m => 0 < m ∧ visits m 2) = (fun m => 2 ≤ m) := by
    funext m
    apply propext
    constructor
    · rintro ⟨hm, j, hj, hmin⟩
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      cases j with
      | zero => simp at hj
      | succ j' => exact hmin 0 (Nat.zero_lt_succ j') rfl
    · intro hm
      refine ⟨by omega, ?_⟩
      classical
      have hex := hcc m (by omega)
      have hspec := Nat.find_spec hex
      have hpos : 0 < Nat.find hex := by
        by_contra h0
        have h0' : Nat.find hex = 0 := by omega
        rw [h0'] at hspec
        simp at hspec
        omega
      refine ⟨Nat.find hex - 1, ?_, fun i hi => Nat.find_min hex (by omega)⟩
      have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [← hsucc, Function.iterate_succ_apply'] at hspec
      exact OMA.S_oeis_a299962.Proof.collatzStep_eq_one
        (OMA.S_oeis_a299962.Proof.collatzStep_iterate_pos (by omega) _) hspec
  constructor
  · intro k hk
    unfold T
    rw [hpred1, OMA.S_oeis_a299962.Proof.nth_ge]
    omega
  · intro k hk
    unfold T
    rw [hpred2, OMA.S_oeis_a299962.Proof.nth_ge]
    omega
