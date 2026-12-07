import OMAStatements.S_oeis_a259614

open OMA.S_oeis_a259614

private theorem orbit_add (n i k : ℕ) :
    orbit n (i + k) = orbit (orbit n i) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg collatzStep ih

private theorem lastIndex {p : ℕ → Prop} [DecidablePred p] {s : ℕ}
    (h : ∃ i, i ≤ s ∧ p i) : ∃ i, i ≤ s ∧ p i ∧ ∀ j, i < j → j ≤ s → ¬ p j := by
  obtain ⟨i, hi, hp⟩ := h
  exact ⟨_, Nat.findGreatest_le _, Nat.findGreatest_spec hi hp,
    fun _ => Nat.findGreatest_is_greatest⟩

private theorem nonzeroMod {n z i : ℕ} (hz : isT (orbit n z)) (hi : z ≤ i) :
    orbit n i % 3 ≠ 0 := by
  induction hi with
  | refl => simp [isT] at hz; omega
  | step h ih => rw [orbit, collatzStep]; split <;> omega

/-- The last residue 3 modulo 4 would force another hit two steps later. -/
private theorem good {n s z : ℕ} (hs : FirstOne n s) (hz : LastHit n s z) :
    ∀ i, z < i → i ≤ s → orbit n i % 4 ≠ 3 := by
  by_contra! h
  obtain ⟨i, hi, ⟨hzi, hx⟩, hlast⟩ :=
    lastIndex (p := fun i => z < i ∧ orbit n i % 4 = 3)
      (by obtain ⟨i, hz, hi, hx⟩ := h; exact ⟨i, hi, hz, hx⟩)
  have h3 := nonzeroMod hz.2.1 hzi.le
  have h1 : orbit n (i + 1) = 3 * orbit n i + 1 := by
    rw [orbit, collatzStep, if_neg (by omega)]
  have h2 : orbit n (i + 2) = (3 * orbit n i + 1) / 2 := by
    rw [orbit, collatzStep, h1, if_pos (by omega)]
  have fin := hs.1
  have hb : i + 2 ≤ s := by
    by_contra! h
    rcases show i = s ∨ i + 1 = s by omega with he | he <;> rw [← he] at fin <;> omega
  have h4 : orbit n (i + 2) % 4 ≠ 3 := fun h => hlast _ (by omega) hb ⟨by omega, h⟩
  apply hz.2.2 _ (by omega) hb
  simp [isT]
  have := Nat.mod_add_div (orbit n i / 8) 3
  omega

/-- Discount the first two halvings of the rise from an odd term. -/
private def weight (x : ℕ) :=
  if x % 4 = 0 then x / 4 else if x % 2 = 0 then x / 2 else x

private theorem oddWeight {x : ℕ} (h : x % 2 = 1) : weight x = x := by
  unfold weight
  split_ifs <;> omega

private theorem stepWeight {x : ℕ} (h : x % 4 ≠ 3) (h1 : x ≠ 1) :
    weight (collatzStep x) ≤ weight x ∧
      (x % 2 = 1 → weight (collatzStep x) < weight x) := by
  unfold collatzStep weight
  split_ifs <;> omega

private theorem possible_last_iff {t stop : ℕ} (hstop : FirstOne t stop) :
    PossibleLast t ↔
      isT t ∧ ∀ j : Fin (stop + 1), 0 < j.val → ¬ isT (orbit t j) := by
  constructor
  · rintro ⟨n, finish, i, _, hfinish, hi, rfl⟩
    refine ⟨hi.2.1, ?_⟩
    have hbound : i + stop ≤ finish := by
      by_contra! h
      have hif : i ≤ finish := hi.1
      have hreach : orbit (orbit n i) (finish - i) = 1 := by
        rw [← orbit_add, Nat.add_sub_of_le hif]
        exact hfinish.1
      exact hstop.2 ⟨finish - i, by omega⟩ hreach
    intro j hj
    rw [← orbit_add]
    have hjbound := j.isLt
    exact hi.2.2 _ (by omega) (by omega)
  · rintro ⟨ht, hno⟩
    have htpos : t > 0 := by
      simp only [isT, Bool.or_eq_true, beq_iff_eq] at ht
      omega
    refine ⟨t, stop, 0, htpos, hstop, ⟨Nat.zero_le _, ht, ?_⟩, rfl⟩
    exact fun j hj hbound => hno ⟨j, by omega⟩ hj

private instance (n stop : ℕ) : Decidable (FirstOne n stop) := by
  unfold FirstOne
  infer_instance

/-- Returns the first step at 1, capped by the supplied fuel. -/
private def firstOneWithin : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 1 then 0 else 1 + firstOneWithin fuel (collatzStep n)

private def lastPrefix : List ℕ := [17, 53, 341, 1109, 1205]

private def hitCandidates : List ℕ :=
  (List.range 34).flatMap (fun k => [36 * k + 17, 36 * k + 29])

private theorem mem_hit_candidates {n : ℕ} (hn : n ≤ 1205) (h : isT n) :
    n ∈ hitCandidates := by
  simp only [isT, Bool.or_eq_true, beq_iff_eq] at h
  refine List.mem_flatMap.mpr ⟨n / 36, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Each candidate is tested through its certified first visit to 1. -/
private def prefixCertificate (n : ℕ) : Bool :=
  if n ≤ 1205 then
    let stop := firstOneWithin 150 n
    decide (FirstOne n stop ∧
      ((∀ j : Fin (stop + 1), 0 < j.val → ¬ isT (orbit n j)) ↔ n ∈ lastPrefix))
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem prefix_certificate :
    hitCandidates.all prefixCertificate = true := by decide

private theorem check_prefix (t : ℕ) (ht : t ≤ 1205) :
    PossibleLast t ↔ t ∈ lastPrefix := by
  by_cases h : isT t
  · have hcert := List.all_eq_true.mp prefix_certificate t (mem_hit_candidates ht h)
    have hc : FirstOne t (firstOneWithin 150 t) ∧
        ((∀ j : Fin (firstOneWithin 150 t + 1), 0 < j.val → ¬ isT (orbit t j)) ↔
          t ∈ lastPrefix) := by
      simpa [prefixCertificate, ht] using hcert
    rw [possible_last_iff hc.1, hc.2, and_iff_right h]
  · have hn : t ∉ lastPrefix := by
      intro hm
      have hall : lastPrefix.all isT = true := by decide
      exact h (List.all_eq_true.mp hall t hm)
    refine iff_of_false (fun hp => h ?_) hn
    obtain ⟨n, stop, i, _, _, hi, rfl⟩ := hp
    exact hi.2.1

theorem OMA.solution : type_of% @OMA.S_oeis_a259614.main := by
  intro _
  refine ⟨?_, check_prefix, 28, by decide, by decide, by decide, by decide,
    by decide, 3, by decide, by decide⟩
  intro n _ s hs h
  obtain ⟨z, hz⟩ := lastIndex h
  have hgood := good hs (show LastHit n s z from hz)
  refine ⟨z, hz, ?_, ?_⟩
  · intro i hzi hi ho
    have := hgood i hzi hi
    have := nonzeroMod hz.2.1 hzi.le
    exact ⟨by omega, hz.2.2 i hzi hi⟩
  · intro i j hzi hij hj hiOdd hjOdd
    have step (k : ℕ) (hk : z < k) (hb : k < s) :=
      stepWeight (hgood k hk hb.le) (hs.2 ⟨k, hb⟩)
    rw [← oddWeight hiOdd, ← oddWeight hjOdd]
    apply lt_of_le_of_lt _ ((step i hzi (by omega)).2 hiOdd)
    change weight (orbit n j) ≤ weight (orbit n (i + 1))
    clear hjOdd
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (step j (by omega) (by omega)).1.trans (ih (by omega))
