import OMAStatements.S_mo_436347

open OMA.S_mo_436347

theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  let x : ℕ → Bool := fun i => if i < k then a.testBit i else false
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    simp [x, hi]
  · intro hml
    let m : ℕ := a % 2 ^ k
    let T : ℕ → ℕ × ℕ → Prop := fun n w => w = (k + n, m)
    have hT : IsTest T := by
      refine ⟨?_, ?_⟩
      · have hp : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.2 = (k + p.1, m)) :=
          PrimrecRel.comp Primrec.eq Primrec.snd
            ((Primrec.nat_add.comp (Primrec.const k) Primrec.fst).pair (Primrec.const m))
        rcases hp with ⟨_, hf⟩
        exact ComputablePred.to_re ⟨_, hf.to_comp⟩
      · intro n s hs
        have hsub : s ⊆ {(k + n, m)} := by
          intro w hw
          exact Finset.mem_singleton.mpr (hs w hw)
        calc ∑ w ∈ s, (1 / 2 : ℝ) ^ w.1
            ≤ ∑ w ∈ ({(k + n, m)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ) ^ w.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = (1 / 2 : ℝ) ^ (k + n) := by simp
          _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left n k)
    obtain ⟨n, hn⟩ := hml T hT
    apply hn (k + n, m) rfl
    intro i hi
    simp only [x, m, Nat.testBit_mod_two_pow]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik]
