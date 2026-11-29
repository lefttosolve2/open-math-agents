import OMAStatements.S_oeis_a259614

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a259614_Proof

open OMA.S_oeis_a259614

private lemma isT_iff (m : ℕ) : isT m = true ↔ m % 36 = 17 ∨ m % 36 = 29 := by
  simp [isT]

private lemma isT_odd {m : ℕ} (h : isT m = true) : m % 2 = 1 := by
  rw [isT_iff] at h
  omega

private lemma orbit_succ (n i : ℕ) : orbit n (i + 1) = collatzStep (orbit n i) := rfl

private lemma orbit_add (n i k : ℕ) : orbit n (i + k) = orbit (orbit n i) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [← Nat.add_assoc, orbit_succ, ih]

private lemma orbit_one_add (n k : ℕ) : orbit n (k + 1) = orbit (collatzStep n) k := by
  simpa [Nat.add_comm, orbit] using orbit_add n 1 k

private lemma collatzStep_even {m : ℕ} (h : m % 2 = 0) : collatzStep m = m / 2 := by
  simp [collatzStep, h]

private lemma collatzStep_odd {m : ℕ} (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : m % 2 ≠ 0 := by omega
  simp [collatzStep, hne]

private lemma collatzStep_mod3_ne_zero {m : ℕ} (h : m % 3 ≠ 0) :
    (collatzStep m) % 3 ≠ 0 := by
  unfold collatzStep
  split_ifs with he
  · omega
  · omega

private lemma orbit_mod3_ne_zero_after_lastHit {n stop z : ℕ}
    (hLast : LastHit n stop z) : ∀ i, z < i → (orbit n i) % 3 ≠ 0 := by
  have hstep1 : (orbit n (z + 1)) % 3 ≠ 0 := by
    have hodd : (orbit n z) % 2 = 1 := isT_odd hLast.2.1
    rw [orbit_succ, collatzStep_odd hodd]
    omega
  have hind : ∀ k, (orbit n (z + 1 + k)) % 3 ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hstep1
    | succ k ih =>
      rw [← Nat.add_assoc, orbit_succ]
      exact collatzStep_mod3_ne_zero ih
  intro i hi
  have hEq : i = z + 1 + (i - (z + 1)) := by omega
  rw [hEq]
  exact hind (i - (z + 1))

private lemma odd_mod4_eq_one_after_lastHit {n stop z : ℕ}
    (hFirst : FirstOne n stop) (hLast : LastHit n stop z) :
    ∀ i, z < i → i ≤ stop → (orbit n i) % 2 = 1 → (orbit n i) % 4 = 1 := by
  have hmod3 := orbit_mod3_ne_zero_after_lastHit hLast
  suffices h : ∀ d i, stop - i = d → z < i → i ≤ stop → (orbit n i) % 2 = 1 →
      (orbit n i) % 4 = 1 by
    intro i hz hi hodd
    exact h (stop - i) i rfl hz hi hodd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i hd hz hi hodd
    by_contra hne
    set u := orbit n i with hu_def
    have hu4 : u % 4 = 3 := by omega
    have hu3 : u % 3 ≠ 0 := hmod3 i hz
    have hi_lt : i < stop := by
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · have h1 : u = 1 := hFirst.1
        omega
      · exact hlt
    have h1 : orbit n (i + 1) = 3 * u + 1 := by
      rw [orbit_succ, ← hu_def, collatzStep_odd hodd]
    have hi1_lt : i + 1 < stop := by
      have hi1_le : i + 1 ≤ stop := hi_lt
      rcases Nat.eq_or_lt_of_le hi1_le with heq | hlt
      · have hstop1 : orbit n (i + 1) = 1 := by rw [heq]; exact hFirst.1
        omega
      · exact hlt
    have hi2_le : i + 2 ≤ stop := hi1_lt
    have h2 : orbit n (i + 2) = (3 * u + 1) / 2 := by
      rw [orbit_succ, h1, collatzStep_even (by omega)]
    set v := orbit n (i + 2) with hv_def
    have hv_odd : v % 2 = 1 := by omega
    have hv4 : v % 4 = 1 :=
      ih (stop - (i + 2)) (by omega) (i + 2) rfl (by omega) hi2_le hv_odd
    have hvT : isT (orbit n (i + 2)) = true := by
      rw [← hv_def, isT_iff]
      omega
    exact hLast.2.2 (i + 2) (by omega) hi2_le hvT

private lemma orbit_le_of_all_even {n a b : ℕ} (hab : a ≤ b)
    (heven : ∀ m, a ≤ m → m < b → (orbit n m) % 2 = 0) :
    orbit n b ≤ orbit n a := by
  have hind : ∀ k, (∀ m, a ≤ m → m < a + k → (orbit n m) % 2 = 0) →
      orbit n (a + k) ≤ orbit n a := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hle : orbit n (a + k) ≤ orbit n a :=
        ih (fun m hm1 hm2 => hk m hm1 (by omega))
      have hev : (orbit n (a + k)) % 2 = 0 := hk (a + k) (by omega) (by omega)
      rw [← Nat.add_assoc, orbit_succ, collatzStep_even hev]
      exact le_trans (Nat.div_le_self _ _) hle
  have hEq : b = a + (b - a) := by omega
  rw [hEq]
  exact hind (b - a) (fun m hm1 hm2 => heven m hm1 (by omega))

private lemma odd_strict_decr_after_lastHit {n stop z : ℕ}
    (hFirst : FirstOne n stop)
    (hmod4 : ∀ i, z < i → i ≤ stop → (orbit n i) % 2 = 1 → (orbit n i) % 4 = 1) :
    ∀ i j, z < i → i < j → j ≤ stop → (orbit n i) % 2 = 1 → (orbit n j) % 2 = 1 →
      orbit n j < orbit n i := by
  suffices h : ∀ d i j, j - i = d → z < i → i < j → j ≤ stop →
      (orbit n i) % 2 = 1 → (orbit n j) % 2 = 1 → orbit n j < orbit n i by
    intro i j hzi hij hj hi hj_odd
    exact h (j - i) i j rfl hzi hij hj hi hj_odd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd hzi hij hj hi_odd hj_odd
    by_cases hmid : ∃ m, i < m ∧ m < j ∧ (orbit n m) % 2 = 1
    · rcases hmid with ⟨m, him, hmj, hm_odd⟩
      have h1 : orbit n m < orbit n i :=
        ih (m - i) (by omega) i m rfl hzi him (by omega) hi_odd hm_odd
      have h2 : orbit n j < orbit n m :=
        ih (j - m) (by omega) m j rfl (by omega) hmj hj hm_odd hj_odd
      exact lt_trans h2 h1
    · simp only [not_exists, not_and] at hmid
      set u := orbit n i with hu_def
      have hu4 : u % 4 = 1 := hmod4 i hzi (by omega) hi_odd
      have hu_ne1 : u ≠ 1 := hFirst.2 ⟨i, by omega⟩
      have hu_ge5 : 5 ≤ u := by omega
      have h1 : orbit n (i + 1) = 3 * u + 1 := by
        rw [orbit_succ, ← hu_def, collatzStep_odd hi_odd]
      have h2 : orbit n (i + 2) = (3 * u + 1) / 2 := by
        rw [orbit_succ, h1, collatzStep_even (by omega)]
      have h3 : orbit n (i + 3) = (3 * u + 1) / 4 := by
        rw [orbit_succ, h2, collatzStep_even (by omega)]
        omega
      have hj_ne1 : j ≠ i + 1 := by
        intro heq; rw [heq, h1] at hj_odd; omega
      have hj_ne2 : j ≠ i + 2 := by
        intro heq; rw [heq, h2] at hj_odd; omega
      have hj_ge3 : i + 3 ≤ j := by omega
      have heven : ∀ m, i + 3 ≤ m → m < j → (orbit n m) % 2 = 0 := by
        intro m hm1 hm2
        have hne : (orbit n m) % 2 ≠ 1 := hmid m (by omega) hm2
        omega
      have hle : orbit n j ≤ orbit n (i + 3) := orbit_le_of_all_even hj_ge3 heven
      omega

private lemma part1 :
    ∀ n : ℕ, 0 < n → ∀ stop, FirstOne n stop →
      (∃ i, i ≤ stop ∧ isT (orbit n i)) →
      ∃ z, LastHit n stop z ∧
        (∀ i, z < i → i ≤ stop → (orbit n i) % 2 = 1 →
          ((orbit n i) % 12 = 1 ∨ (orbit n i) % 12 = 5) ∧ ¬ isT (orbit n i)) ∧
        (∀ i j, z < i → i < j → j ≤ stop → (orbit n i) % 2 = 1 →
          (orbit n j) % 2 = 1 → orbit n j < orbit n i) := by
  intro n _hn stop hFirst hHit
  let S : Finset ℕ := (Finset.range (stop + 1)).filter (fun i => isT (orbit n i))
  have hS : S.Nonempty := by
    rcases hHit with ⟨i, hi, hTi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hTi⟩⟩
  let z := S.max' hS
  have hz_mem : z ∈ S := Finset.max'_mem S hS
  have hz_le : z ≤ stop := by
    have := (Finset.mem_filter.mp hz_mem).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
  have hz_T : isT (orbit n z) = true := (Finset.mem_filter.mp hz_mem).2
  have hLast : LastHit n stop z := by
    refine ⟨hz_le, hz_T, ?_⟩
    intro j hzj hj hTj
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hTj⟩
    have hj_le : j ≤ z := Finset.le_max' S j hj_mem
    omega
  have hmod3 := orbit_mod3_ne_zero_after_lastHit hLast
  have hmod4 := odd_mod4_eq_one_after_lastHit hFirst hLast
  refine ⟨z, hLast, ?_, odd_strict_decr_after_lastHit hFirst hmod4⟩
  intro i hzi hi hodd
  refine ⟨?_, hLast.2.2 i hzi hi⟩
  have h3 := hmod3 i hzi
  have h4 := hmod4 i hzi hi hodd
  omega

private def isValidLastFromZero (t stop : ℕ) : Bool :=
  (0 < t) && isT t && (orbit t stop == 1) &&
  (List.range stop).all (fun j => orbit t j != 1) &&
  (List.range stop).all (fun j => !isT (orbit t (j + 1)))

private lemma possibleLast_of_isValidLastFromZero {t stop : ℕ}
    (h : isValidLastFromZero t stop = true) : PossibleLast t := by
  unfold isValidLastFromZero at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨htpos, htT⟩, hstop1⟩, hno1⟩, hnoT⟩
  refine ⟨t, stop, 0, htpos, ?_, ?_, rfl⟩
  · refine ⟨hstop1, ?_⟩
    intro j
    exact hno1 j.1 j.2
  · refine ⟨Nat.zero_le stop, htT, ?_⟩
    intro j hjpos hjle hTj
    have hEq : j = (j - 1) + 1 := by omega
    rw [hEq] at hTj
    have hfalse := hnoT (j - 1) (by omega)
    rw [hfalse] at hTj
    exact Bool.false_ne_true hTj

private def hitsTBeforeOneAux (cur : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if cur == 1 then false
    else if isT (collatzStep cur) then true
    else hitsTBeforeOneAux (collatzStep cur) fuel

private lemma hitsTBeforeOneAux_sound (t fuel : ℕ)
    (h : hitsTBeforeOneAux t fuel = true) :
    ∃ k, 0 < k ∧ isT (orbit t k) = true ∧ ∀ m < k, orbit t m ≠ 1 := by
  induction fuel generalizing t with
  | zero => simp [hitsTBeforeOneAux] at h
  | succ fuel ih =>
    unfold hitsTBeforeOneAux at h
    by_cases h1 : t = 1
    · subst h1; simp at h
    · have h1b : (t == 1) = false := beq_false_of_ne h1
      rw [h1b] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hT : isT (collatzStep t) = true
      · refine ⟨1, by omega, hT, ?_⟩
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        exact h1
      · rw [if_neg hT] at h
        rcases ih (collatzStep t) h with ⟨k, hkpos, hkT, hkno1⟩
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [orbit_one_add]
          exact hkT
        · intro m hm
          cases m with
          | zero => exact h1
          | succ m =>
            rw [orbit_one_add]
            exact hkno1 m (by omega)

private lemma not_possibleLast_of_hitsTBeforeOneAux {t fuel : ℕ}
    (h : hitsTBeforeOneAux t fuel = true) : ¬ PossibleLast t := by
  rintro ⟨n, stop, i, _hn, hFirst, hLast, hiEq⟩
  rcases hitsTBeforeOneAux_sound t fuel h with ⟨k, hkpos, hkT, hkno1⟩
  have hik_le : i + k ≤ stop := by
    by_contra hgt
    have hlt : stop < i + k := by omega
    have hmi : stop - i < k := by omega
    have hEq : i + (stop - i) = stop := by
      have := hLast.1
      omega
    have horb1 : orbit t (stop - i) = 1 := by
      rw [← hiEq, ← orbit_add, hEq]
      exact hFirst.1
    exact hkno1 (stop - i) hmi horb1
  have hTj : isT (orbit n (i + k)) = true := by
    rw [orbit_add, hiEq]
    exact hkT
  exact hLast.2.2 (i + k) (by omega) hik_le hTj

private def checkResidue (r count : ℕ) : Bool :=
  (List.range count).all fun k =>
    if 36 * k + r ∈ [17, 53, 341, 1109, 1205] then true
    else hitsTBeforeOneAux (36 * k + r) 30

private lemma checkMod17_true : checkResidue 17 34 = true := by decide

private lemma checkMod29_true : checkResidue 29 33 = true := by decide

private lemma good_valid :
    isValidLastFromZero 17 12 = true ∧
    isValidLastFromZero 53 11 = true ∧
    isValidLastFromZero 341 11 = true ∧
    isValidLastFromZero 1109 18 = true ∧
    isValidLastFromZero 1205 18 = true := by decide

private lemma part2 :
    ∀ t : ℕ, t ≤ 1205 → (PossibleLast t ↔ t ∈ [17, 53, 341, 1109, 1205]) := by
  intro t ht
  constructor
  · intro hP
    by_contra hmem
    have hTi : isT t = true := by
      rcases hP with ⟨n, stop, i, _hn, _hFirst, hLast, hiEq⟩
      rw [← hiEq]; exact hLast.2.1
    rw [isT_iff] at hTi
    rcases hTi with h17 | h29
    · have hk_lt : t / 36 < 34 := by omega
      have ht_eq : 36 * (t / 36) + 17 = t := by omega
      have hres := List.all_eq_true.mp checkMod17_true (t / 36) (List.mem_range.mpr hk_lt)
      rw [ht_eq, if_neg hmem] at hres
      exact not_possibleLast_of_hitsTBeforeOneAux hres hP
    · have hk_lt : t / 36 < 33 := by omega
      have ht_eq : 36 * (t / 36) + 29 = t := by omega
      have hres := List.all_eq_true.mp checkMod29_true (t / 36) (List.mem_range.mpr hk_lt)
      rw [ht_eq, if_neg hmem] at hres
      exact not_possibleLast_of_hitsTBeforeOneAux hres hP
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases good_valid with ⟨h17, h53, h341, h1109, h1205⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact possibleLast_of_isValidLastFromZero h17
    · exact possibleLast_of_isValidLastFromZero h53
    · exact possibleLast_of_isValidLastFromZero h341
    · exact possibleLast_of_isValidLastFromZero h1109
    · exact possibleLast_of_isValidLastFromZero h1205

private lemma part3 :
    ∃ stop, FirstOne 950 stop ∧
      oddTrajectory 950 stop = [475, 713, 535, 803, 1205, 113, 85, 1] ∧
      (oddTrajectory 950 stop).filter isT = [713, 1205] ∧
      803 % 24 = 11 ∧ SecondTypePreimage (oddTrajectory 950 stop) 803 1205 := by
  refine ⟨28, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · decide
  · decide
  · decide
  · exact ⟨Or.inl (by decide), 3, by decide, by decide⟩

end OMA.S_oeis_a259614_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a259614.main := by
  intro _hCollatz
  exact ⟨OMA.S_oeis_a259614_Proof.part1,
    OMA.S_oeis_a259614_Proof.part2,
    OMA.S_oeis_a259614_Proof.part3⟩
