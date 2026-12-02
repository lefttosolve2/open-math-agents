import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1

/-!
# Step `Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H3.R1.H2`: an expanding iteration stabilizes in time

Let `I ⊆ S ⊆ ℕ` be finite and `F` extensive on subsets of `S` and mapping them into `S`. Then the
chain `I ⊆ F I ⊆ F² I ⊆ … ⊆ S` is increasing; once it stops growing it stays constant, and each
strict step adds at least one element of `S \ I`. Hence after `d ≥ |S \ I|` steps the chain has
reached its final value, so `F^[k] I ⊆ F^[d] I` for every `k`.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1.H2 := by
  intro S I F hIS hF d hd k
  -- every iterate stays inside `S`
  have hsub : ∀ n, (F^[n]) I ⊆ S := by
    intro n
    induction n with
    | zero => simpa using hIS
    | succ n ih =>
      have h := (hF _ ih).2
      simpa [Function.iterate_succ_apply'] using h
  -- the chain is increasing
  have hstep : ∀ n, (F^[n]) I ⊆ (F^[n + 1]) I := by
    intro n
    have h := (hF _ (hsub n)).1
    simpa [Function.iterate_succ_apply'] using h
  have hmono : Monotone fun n => (F^[n]) I := monotone_nat_of_le_succ hstep
  -- once the chain stops growing, it stays constant
  have hstuck : ∀ j, (F^[j + 1]) I = (F^[j]) I → ∀ n, j ≤ n → (F^[n]) I = (F^[j]) I := by
    intro j hj n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h1 : (F^[n + 1]) I = F ((F^[n]) I) := Function.iterate_succ_apply' F n I
      have h2 : F ((F^[j]) I) = (F^[j + 1]) I := (Function.iterate_succ_apply' F j I).symm
      rw [h1, ih, h2, hj]
  -- `n` strict steps force the cardinality up by `n`
  have hstrict : ∀ n, (∀ j < n, (F^[j + 1]) I ≠ (F^[j]) I) → I.card + n ≤ ((F^[n]) I).card := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev : I.card + n ≤ ((F^[n]) I).card := ih (fun j hj => hn j (by omega))
      have hlt : ((F^[n]) I).card < ((F^[n + 1]) I).card := by
        refine Finset.card_lt_card ?_
        exact lt_of_le_of_ne (hstep n) (Ne.symm (hn n (by omega)))
      omega
  by_cases hkd : k ≤ d
  · exact hmono hkd
  · -- the chain has stabilized by step `d`
    replace hdk : d < k := Nat.lt_of_not_le hkd
    have hstab : (F^[d + 1]) I = (F^[d]) I := by
      by_contra hne
      have hall : ∀ j < d + 1, (F^[j + 1]) I ≠ (F^[j]) I := by
        intro j hj hjeq
        have h1 : (F^[d + 1]) I = (F^[j]) I := hstuck j hjeq (d + 1) (by omega)
        have h2 : (F^[d]) I = (F^[j]) I := hstuck j hjeq d (by omega)
        exact hne (h1.trans h2.symm)
      have h1 := hstrict (d + 1) hall
      have h2 : ((F^[d + 1]) I).card ≤ S.card := Finset.card_le_card (hsub (d + 1))
      have h3 : S.card = I.card + (S \ I).card := by
        have := Finset.card_sdiff_add_card_eq_card hIS
        omega
      omega
    refine hstuck d hstab k (le_of_lt hdk) ▸ ?_
    exact Finset.Subset.refl _
