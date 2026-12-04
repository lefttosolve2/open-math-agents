import OMAStatements.S_mo_394240

open Finset OMA.S_mo_394240

private def survives (ps : List ℕ) (a : ℕ) : Prop :=
  ∀ q ∈ ps, ¬ q ∣ a

private instance (ps : List ℕ) (a : ℕ) : Decidable (survives ps a) :=
  inferInstanceAs (Decidable (∀ q ∈ ps, ¬ q ∣ a))

private theorem roughSum_eq (ps : List ℕ) (N : ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) (hnodup : ps.Nodup) :
    roughSum ps N = ∑ a ∈ (range (N + 1)).filter (survives ps), a := by
  classical
  induction ps generalizing N with
  | nil =>
    have hs : (range (N + 1)).filter (survives []) = range (N + 1) :=
      filter_true_of_mem (by simp [survives])
    simp [roughSum, hs, Finset.sum_range_id, Nat.mul_comm]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have hps (q : ℕ) (hq : q ∈ ps) := hprime q (by simp [hq])
    obtain ⟨hpnot, hnd⟩ := List.nodup_cons.mp hnodup
    have hmul (a : ℕ) : survives ps (p * a) ↔ survives ps a := by
      unfold survives
      constructor
      · intro h q hq hd
        exact h q hq (dvd_mul_of_dvd_right hd p)
      · intro h q hq hd
        rcases (hps q hq).dvd_mul.mp hd with hqp | hqa
        · exact hpnot ((Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp hqp ▸ hq)
        · exact h q hq hqa
    let S := (range (N + 1)).filter (survives ps)
    have hremoved :
        (∑ a ∈ S.filter (p ∣ ·), a) =
          p * ∑ a ∈ (range (N / p + 1)).filter (survives ps), a := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (p * ·) (· / p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        simp only [S, mem_filter, mem_range] at ha ⊢
        have hle := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.le_of_lt_succ ha.1)
        rw [Nat.mul_comm a p] at hle
        exact ⟨⟨Nat.lt_succ_of_le hle, (hmul a).mpr ha.2⟩, dvd_mul_right p a⟩
      · intro a ha
        simp only [S, mem_filter, mem_range] at ha ⊢
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ ha.1.1)), ?_⟩
        exact (hmul (a / p)).mp (by simpa [Nat.mul_div_cancel' ha.2] using ha.1.2)
      · intro a _
        exact Nat.mul_div_cancel_left a hp.pos
      · intro a ha
        exact Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hkept : S.filter (fun a => ¬ p ∣ a) =
        (range (N + 1)).filter (survives (p :: ps)) := by
      ext a
      simp [S, survives, List.mem_cons, or_imp, forall_and, and_left_comm, and_comm]
    rw [roughSum, ih N hps hnd, ih (N / p) hps hnd, ← hremoved]
    rw [← hkept]
    have hpart := Finset.sum_filter_add_sum_filter_not S (p ∣ ·) (fun a => a)
    change (∑ a ∈ S, a) - (∑ a ∈ S.filter (p ∣ ·), a) = _
    omega

theorem OMA.solution : type_of% @OMA.S_mo_394240.main := by
  classical
  have hzero : (range 1).filter Nat.Prime = ∅ := filter_false_of_mem (by
    intro a ha
    have h : a = 0 := by simpa using ha
    exact h ▸ Nat.not_prime_zero)
  intro N
  cases N with
  | zero => simp only [Nat.zero_sub, Nat.sqrt_zero, hzero, sort_empty, roughSum,
      sum_empty, range_zero, filter_empty, Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_sub]
  | succ M =>
    by_cases hM : M = 0
    · subst M
      simp only [Nat.zero_add, Nat.succ_sub_one, Nat.sqrt_zero, hzero, sort_empty,
        roughSum, sum_empty, Nat.zero_mul, Nat.zero_div, Nat.zero_sub]
    simp only [Nat.add_one_sub_one]
    let small := (range (M.sqrt + 1)).filter Nat.Prime
    let large := ((range (M + 1)).filter Nat.Prime).filter (M.sqrt < ·)
    change (∑ p ∈ (range (M + 1)).filter Nat.Prime, p) =
      (∑ p ∈ small, p) + (roughSum (small.sort (· ≤ ·)) M - 1)
    rw [roughSum_eq _ _ (fun p hp => (mem_filter.mp ((mem_sort (· ≤ ·)).mp hp)).2) (small.sort_nodup _)]
    have hsurvivor : ∀ a, 2 ≤ a → a ≤ M →
        (survives (small.sort (· ≤ ·)) a ↔ Nat.Prime a ∧ M.sqrt < a) := by
      intro a ha haM
      simp only [survives, mem_sort (· ≤ ·), small, mem_filter, mem_range]
      constructor
      · intro h
        have hap : Nat.Prime a := by
          by_contra hn
          exact h a.minFac
            ⟨Nat.lt_succ_of_le
              (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans haM)),
              Nat.minFac_prime (by omega)⟩ (Nat.minFac_dvd a)
        refine ⟨hap, lt_of_not_ge fun hle => ?_⟩
        exact h a ⟨Nat.lt_succ_of_le hle, hap⟩ (dvd_refl a)
      · rintro ⟨hap, hs⟩ p ⟨hpM, hp⟩ hd
        have eq := (Nat.prime_dvd_prime_iff_eq hp hap).mp hd
        omega
    have hsurvSum :
        (∑ a ∈ (range (M + 1)).filter (survives (small.sort (· ≤ ·))), a) =
          1 + ∑ a ∈ large, a := by
      have hset : ((range (M + 1)).filter (survives (small.sort (· ≤ ·)))).erase 0 =
          insert 1 large := by
        ext a
        rcases a with _ | _ | a
        · simp [large]
        · have hs : survives (small.sort (· ≤ ·)) 1 := by
            intro q hq hd
            have hp := (mem_filter.mp ((mem_sort (· ≤ ·)).mp hq)).2
            exact hp.ne_one (Nat.dvd_one.mp hd)
          simp [hs, large, Nat.pos_of_ne_zero hM]
        · simp only [mem_erase, mem_filter, mem_range, mem_insert, large]
          constructor
          · rintro ⟨_, haM, hs⟩
            obtain ⟨hp, hgt⟩ := (hsurvivor (a + 2) (by omega) (by omega)).mp hs
            exact Or.inr ⟨⟨haM, hp⟩, hgt⟩
          · rintro (he | ⟨⟨haM, hp⟩, hgt⟩)
            · omega
            · exact ⟨by omega, haM,
                (hsurvivor (a + 2) (by omega) (by omega)).mpr ⟨hp, hgt⟩⟩
      have h1 : 1 ∉ large := by simp [large, Nat.not_prime_one]
      have he := Finset.sum_erase_add (s := (range (M + 1)).filter (survives (small.sort (· ≤ ·))))
        (a := 0) (f := fun a : ℕ => a)
      rw [← sum_insert (f := fun a : ℕ => a) h1, ← hset]
      by_cases h0 : 0 ∈ (range (M + 1)).filter (survives (small.sort (· ≤ ·)))
      · simpa using (he h0).symm
      · rw [erase_eq_of_notMem h0]
    have hsmall :
        ((range (M + 1)).filter Nat.Prime).filter (fun a => ¬ M.sqrt < a) = small := by
      ext a
      simp only [small, mem_filter, mem_range, not_lt]
      have h := Nat.sqrt_le_self M
      constructor
      · rintro ⟨⟨_, hp⟩, hle⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩
        exact ⟨⟨by omega, hp⟩, by omega⟩
    rw [hsurvSum]
    have hpart := Finset.sum_filter_add_sum_filter_not ((range (M + 1)).filter Nat.Prime)
      (M.sqrt < ·) (fun a => a)
    change (∑ a ∈ large, a) +
      (∑ a ∈ ((range (M + 1)).filter Nat.Prime).filter (fun a => ¬ M.sqrt < a), a) = _ at hpart
    rw [hsmall] at hpart
    omega
