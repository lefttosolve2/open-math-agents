import OMAReductions.R_oeis_a335315_R1

-- Uses the merged reduction oeis-a335315.R1 by @perturbedmuffin (Apache-2.0).
open OMA.S_oeis_a335315 OMA.R_oeis_a335315_R1

-- Bit j in used records whether j has already occurred.
private def tracks (used : ℕ) (L : List ℕ) : Prop :=
  ∀ j, used.testBit j = true ↔ j ∈ L

private def eligible (used last m : ℕ) : Bool :=
  decide (0 < m) && !used.testBit m &&
    decide ((digitSum last + digitSum m) ∣ cat last m)

private theorem eligible_iff {used : ℕ} {L : List ℕ} (ht : tracks used L) (m : ℕ) :
    eligible used (L.getLastD 0) m = true ↔ 0 < m ∧ m ∉ L ∧
      (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m := by
  simp [eligible, and_assoc, Bool.eq_false_iff, ht m]

private def leastOK (used last m : ℕ) : Bool :=
  eligible used last m && (List.range m).all (fun j ↦ !eligible used last j)

private theorem next_of_leastOK {L : List ℕ} {used m : ℕ} (ht : tracks used L)
    (h : leastOK used (L.getLastD 0) m = true) : next L = m := by
  obtain ⟨hm, hmin⟩ := Bool.and_eq_true_iff.mp h
  have hmem : m ∈ {j : ℕ | 0 < j ∧ j ∉ L ∧
      (digitSum (L.getLastD 0) + digitSum j) ∣ cat (L.getLastD 0) j} :=
    (eligible_iff ht m).mp hm
  apply Nat.le_antisymm (Nat.sInf_le hmem)
  by_contra! hlt
  have hbad := List.all_eq_true.mp hmin (next L) (List.mem_range.mpr hlt)
  have hgood := (eligible_iff ht _).mpr (next_spec L)
  simp only [hgood, Bool.not_true, Bool.false_eq_true] at hbad

private def valid (used last : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => leastOK used last m && valid (used ||| 2 ^ m) m ms

private theorem checked_prefix (k used : ℕ) (ms : List ℕ) (ht : tracks used (terms k))
    (h : valid used ((terms k).getLastD 0) ms = true) :
    terms (k + ms.length) = terms k ++ ms := by
  induction ms generalizing k used with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := Bool.and_eq_true_iff.mp h
    have hs : terms (k + 1) = terms k ++ [m] := by
      rw [terms_succ, next_of_leastOK ht hm]
    have ht' : tracks (used ||| 2 ^ m) (terms (k + 1)) := by
      intro j
      simp only [hs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
        ht j, List.mem_append, List.mem_singleton]
      grind
    have hlast : (terms (k + 1)).getLastD 0 = m := by simp [hs, List.getLastD_eq_getLast?]
    have hrec := ih (k + 1) _ ht' (by rwa [hlast])
    simpa [hs, Nat.add_assoc, Nat.add_comm 1, List.append_assoc] using hrec

private def certificate : List ℕ :=
  [2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13,
   23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62,
   9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67,
   75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71,
   110, 61, 37, 49, 88, 83, 97, 96, 93, 69, 51, 87, 102, 78, 57, 114, 111, 104, 94,
   77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73, 134, 136, 89, 91]

set_option maxHeartbeats 4000000 in
private theorem certificate_valid : valid 2 1 certificate = true := by decide +kernel

private theorem certificate_covers : ∀ i : Fin 100, i.val + 1 ∈ 1 :: certificate := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a335315_R1.H1 := by
  intro m hm h100
  have ht : tracks (2 ^ 1) (terms 0) := by
    intro j
    simpa only [terms, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton] using
      (eq_comm (a := 1) (b := j))
  have hterms : terms 116 = 1 :: certificate := checked_prefix 0 _ certificate ht certificate_valid
  have hmem : m ∈ terms 116 := by
    rw [hterms]
    have hc := certificate_covers ⟨m - 1, by omega⟩
    simpa [Nat.sub_add_cancel hm] using hc
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have hi' := hi
  rw [terms_length] at hi'
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (i + 1) 116 (by omega) (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
  exact he
