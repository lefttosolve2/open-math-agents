import OMAReductions.R_oeis_a246646_R1

/-!
Endpoint multiplicity for a sieved modified Collatz table.

Helper arguments adapted from the merged main-branch reduction
reductions/oeis-a246646.R1.lean, Apache-2.0.
The final argument injects occurrences into two predecessor classes.
Credit: @AlexZander-666
-/

namespace A246646Endpoint

open OMA.S_oeis_a246646

private theorem orbit_add_aux (x i j : ℕ) :
    orbit x (i + j) = orbit (orbit x i) j := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    change step (orbit x (i + j)) =
      step (orbit (orbit x i) j)
    rw [ih]

private theorem before_mono_aux
    {seed length : ℕ → ℕ} {r s x : ℕ}
    (hrs : r ≤ s)
    (h : Earlier seed length r x) :
    Earlier seed length s x := by
  obtain ⟨c, hc, hx⟩ := h
  exact ⟨c, hc.trans_le hrs, hx⟩

private theorem seed_cell_aux
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    {r : ℕ} (hr : 0 < r) :
    HasValue seed length (seed r) (r, 0) := by
  refine ⟨hr, ?_, rfl⟩
  by_cases h : r = 1
  · subst r
    rw [ht.2.1]
    decide
  · change 0 < length r
    exact Nat.zero_lt_of_lt
      (ht.2.2 r (by omega)).2.2.2.1

private theorem row1_has_aux
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length) :
    HasValue seed length 2 (1, 0) ∧
      HasValue seed length 1 (1, 1) := by
  have h := ht.1
  have h' := ht.2.1
  norm_num [HasValue, h, h', orbit, step]

private theorem seed_unique_aux
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (he : seed r = seed s) :
    r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exfalso
    apply (ht.2.2 s (by omega)).2.1
    exact ⟨(r, 0), h, he ▸ seed_cell_aux ht hr⟩
  · exact h
  · exfalso
    apply (ht.2.2 r (by omega)).2.1
    exact ⟨(s, 0), h, he.symm ▸ seed_cell_aux ht hs⟩

private theorem nonlast_unique_aux
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    {r s i j x : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (hi : i + 1 < length r)
    (hj : j + 1 < length s)
    (hri : orbit (seed r) i = x)
    (hsj : orbit (seed s) j = x) :
    (r, i) = (s, j) := by
  have cross (r s i j : ℕ)
      (hr : 0 < r) (h : r < s)
      (hi : i + 1 < length r)
      (hj : j + 1 < length s)
      (hri : orbit (seed r) i = x)
      (hsj : orbit (seed s) j = x) : False :=
    (ht.2.2 s (by omega)).2.2.2.2.2 j hj
      ⟨(r, i), h, hr,
        show i < length r by omega,
        hri.trans hsj.symm⟩
  have hrs : r = s := by
    rcases lt_trichotomy r s with h | h | h
    · exact (cross r s i j hr h hi hj hri hsj).elim
    · exact h
    · exact (cross s r j i hs h hj hi hsj hri).elim
  subst s
  have inj (i j : ℕ)
      (hlt : i < j)
      (hj : j + 1 < length r)
      (heq : orbit (seed r) i = orbit (seed r) j) :
      False := by
    by_cases h1 : r = 1
    · have hh : length r = 2 := h1 ▸ ht.2.1
      omega
    · let d := length r - 1 - j
      have hd : j + d = length r - 1 := by
        dsimp [d]
        omega
      have hd' : i + d + 1 < length r := by
        dsimp [d]
        omega
      have hrule := ht.2.2 r (by omega)
      apply hrule.2.2.2.2.2 (i + d) hd'
      rw [orbit_add_aux, heq, ← orbit_add_aux, hd]
      exact hrule.2.2.2.2.1
  rcases lt_trichotomy i j with h | h | h
  · exact (inj i j h hj (hri.trans hsj.symm)).elim
  · subst j
    rfl
  · exact (inj j i h hi (hsj.trans hri.symm)).elim

private theorem no_odd_predecessor_aux
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    {r s j : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (hj : j + 1 < length s)
    (hodd : orbit (seed s) j % 2 = 1)
    (hx : step (orbit (seed s) j) = seed r) :
    False := by
  have hylt : orbit (seed s) j < seed r := by
    unfold step at hx
    rw [if_neg (by omega)] at hx
    omega
  have hypos : 0 < orbit (seed s) j := by
    omega
  by_cases h1 : r = 1
  · subst r
    have hy : orbit (seed s) j = 1 := by
      rw [ht.1] at hylt
      omega
    by_cases hs1 : s = 1
    · subst s
      have hl := ht.2.1
      have hj0 : j = 0 := by omega
      simp [hj0, orbit, ht.1] at hy
    · apply (ht.2.2 s (by omega)).2.2.2.2.2 j hj
      exact ⟨(1, 1), by omega,
        hy.symm ▸ (row1_has_aux ht).2⟩
  · obtain ⟨_, hfresh, hleast, _, _, _⟩ :=
      ht.2.2 r (by omega)
    by_cases hlt : s < r
    · exact hfresh
        ⟨(s, j + 1), hlt, hs, hj,
          by simpa only [orbit] using hx⟩
    · have hy : Earlier seed length r (orbit (seed s) j) := by
        by_contra h
        have hh := hleast _ hypos h
        omega
      exact
        (ht.2.2 s (by omega)).2.2.2.2.2 j hj
          (before_mono_aux (by omega) hy)

private theorem step_inj_of_parity_aux
    {a b : ℕ}
    (h : a % 2 = b % 2)
    (he : step a = step b) :
    a = b := by
  unfold step at he
  rw [← h] at he
  split at he <;> omega

private def occurrenceClass
    (seed : ℕ → ℕ) (c : ℕ × ℕ) : Prop :=
  c.2 = 0 ∨ orbit (seed c.1) (c.2 - 1) % 2 = 1

private theorem occurrence_class_injective
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    {x : ℕ} {c d : ℕ × ℕ}
    (hc : HasValue seed length x c)
    (hd : HasValue seed length x d)
    (he : occurrenceClass seed c ↔ occurrenceClass seed d) :
    c = d := by
  obtain ⟨r, i⟩ := c
  obtain ⟨s, j⟩ := d
  obtain ⟨hr, hi, hri⟩ := hc
  obtain ⟨hs, hj, hsj⟩ := hd
  change 0 < r at hr
  change 0 < s at hs
  change i < length r at hi
  change j < length s at hj
  change orbit (seed r) i = x at hri
  change orbit (seed s) j = x at hsj
  cases i with
  | zero =>
    change seed r = x at hri
    cases j with
    | zero =>
      change seed s = x at hsj
      have hrs : r = s :=
        seed_unique_aux ht hr hs (hri.trans hsj.symm)
      subst s
      rfl
    | succ j =>
      change step (orbit (seed s) j) = x at hsj
      have hodd : orbit (seed s) j % 2 = 1 := by
        have hh : occurrenceClass seed (s, j + 1) :=
          he.mp (Or.inl rfl)
        simpa [occurrenceClass] using hh
      exact
        (no_odd_predecessor_aux ht hr hs
          (by omega) hodd (hsj.trans hri.symm)).elim
  | succ i =>
    change step (orbit (seed r) i) = x at hri
    cases j with
    | zero =>
      change seed s = x at hsj
      have hodd : orbit (seed r) i % 2 = 1 := by
        have hh : occurrenceClass seed (r, i + 1) :=
          he.mpr (Or.inl rfl)
        simpa [occurrenceClass] using hh
      exact
        (no_odd_predecessor_aux ht hs hr
          (by omega) hodd (hri.trans hsj.symm)).elim
    | succ j =>
      change step (orbit (seed s) j) = x at hsj
      have hiff :
          orbit (seed r) i % 2 = 1 ↔
            orbit (seed s) j % 2 = 1 := by
        simpa [occurrenceClass] using he
      have hpar :
          orbit (seed r) i % 2 =
            orbit (seed s) j % 2 := by
        by_cases h : orbit (seed r) i % 2 = 1
        · exact h.trans (hiff.mp h).symm
        · have h' : orbit (seed s) j % 2 ≠ 1 := by
            intro hh
            exact h (hiff.mpr hh)
          omega
      have hpre :
          orbit (seed r) i = orbit (seed s) j :=
        step_inj_of_parity_aux hpar (hri.trans hsj.symm)
      have hpair : (r, i) = (s, j) :=
        nonlast_unique_aux ht hr hs
          (by omega) (by omega) hpre rfl
      have hrs : r = s := congrArg Prod.fst hpair
      have hij : i = j := congrArg Prod.snd hpair
      subst s
      subst j
      rfl

theorem endpoint_multiplicity
    {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length)
    (r : ℕ) (hr : 1 < r) :
    ∃ first second : ℕ × ℕ,
      first ≠ second ∧
      ∀ cell : ℕ × ℕ,
        HasValue seed length
          (orbit (seed r) (length r - 1)) cell ↔
          cell = first ∨ cell = second := by
  classical
  let x := orbit (seed r) (length r - 1)
  have hlen : 1 < length r :=
    (ht.2.2 r hr).2.2.2.1
  have hearlier : Earlier seed length r x :=
    (ht.2.2 r hr).2.2.2.2.1
  obtain ⟨first, hfirstrow, hfirst⟩ := hearlier
  let second : ℕ × ℕ := (r, length r - 1)
  have hsecond : HasValue seed length x second := by
    refine ⟨?_, ?_, rfl⟩
    · change 0 < r
      omega
    · change length r - 1 < length r
      omega
  have hne : first ≠ second := by
    intro heq
    have hh : first.1 = second.1 :=
      congrArg Prod.fst heq
    change first.1 = r at hh
    omega
  have hclasses :
      ¬ (occurrenceClass seed first ↔
        occurrenceClass seed second) := by
    intro hh
    exact hne
      (occurrence_class_injective ht hfirst hsecond hh)
  refine ⟨first, second, hne, ?_⟩
  intro cell
  change HasValue seed length x cell ↔
    cell = first ∨ cell = second
  constructor
  · intro hc
    by_cases hh :
        occurrenceClass seed cell ↔ occurrenceClass seed first
    · exact Or.inl
        (occurrence_class_injective ht hc hfirst hh)
    · right
      apply occurrence_class_injective ht hc hsecond
      by_cases ha : occurrenceClass seed cell
      · have hb : ¬ occurrenceClass seed first := by
          intro hb
          apply hh
          exact Iff.intro
            (fun _ => hb)
            (fun _ => ha)
        have hd : occurrenceClass seed second := by
          by_cases hd : occurrenceClass seed second
          · exact hd
          · exfalso
            apply hclasses
            exact Iff.intro
              (fun h => False.elim (hb h))
              (fun h => False.elim (hd h))
        exact Iff.intro
          (fun _ => hd)
          (fun _ => ha)
      · have hb : occurrenceClass seed first := by
          by_cases hb : occurrenceClass seed first
          · exact hb
          · exfalso
            apply hh
            exact Iff.intro
              (fun h => False.elim (ha h))
              (fun h => False.elim (hb h))
        have hd : ¬ occurrenceClass seed second := by
          intro hd
          apply hclasses
          exact Iff.intro
            (fun _ => hd)
            (fun _ => hb)
        exact Iff.intro
          (fun h => False.elim (ha h))
          (fun h => False.elim (hd h))
  · intro hh
    rcases hh with h | h
    · rw [h]
      exact hfirst
    · rw [h]
      exact hsecond

end A246646Endpoint

theorem OMA.solution : OMA.R_oeis_a246646_R1.H2 := by
  intro seed length ht r hr
  exact A246646Endpoint.endpoint_multiplicity ht r hr
