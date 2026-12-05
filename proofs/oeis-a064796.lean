import OMAStatements.S_oeis_a064796

open OMA.S_oeis_a064796 (f)

-- The upper bound uses the alternating arrangement from the original proof (PR #32471).

private theorem closedForm (n : ℕ) :
    f n = ((n + 1) / 2) * (n + 2 - (n + 1) / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [f, if_neg (by omega), show (2*k+1)/2 = k by omega,
      show 2*k+2-k = k+2 by omega, show 2*k*(2*k+4) = k*(k+2)*4 by ring]
    simp
  · rw [f, if_pos (by omega), show (2*k+1+1)/2 = k+1 by omega,
      show 2*k+1+2-(k+1) = k+2 by omega,
      show (2*k+1+1)*(2*k+1+3) = (k+1)*(k+2)*4 by ring]
    simp

private theorem rotateVal {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have := i.isLt
    rw [show i.val + 1 = n by omega, Nat.mod_self]

private def zigzag {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2, by
    have hi := i.isLt
    split <;> omega⟩

private theorem zigzagInjective (n : ℕ) : Function.Injective (@zigzag n) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg Fin.val h
  change (if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2) =
    (if j.val % 2 = 0 then j.val / 2 else n - 1 - j.val / 2) at he
  split at he <;> split at he <;> omega

private noncomputable def zigzagPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective zigzag ⟨zigzagInjective n,
    Finite.surjective_of_injective (zigzagInjective n)⟩

private theorem zigzagVal {n : ℕ} (i : Fin n) :
    (zigzag i).val + 1 =
      if i.val % 2 = 0 then i.val / 2 + 1 else n - i.val / 2 := by
  have hi := i.isLt
  by_cases h : i.val % 2 = 0
  · simp [zigzag, h]
  · simp [zigzag, h]
    omega

private theorem productBound (n u v : ℕ) (hu : u ≤ (n + 1) / 2)
    (hv : u + v ≤ n + 2) : u * v ≤ f n := by
  let m := (n + 1) / 2
  let w := n + 2 - m
  rw [closedForm]
  change u * v ≤ m * w
  have hsum : u + v ≤ m + w := by omega
  have huw : u ≤ w := by omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le huw
  change m = u + a at ha
  rw [ha, hb] at hsum ⊢
  nlinarith only [Nat.mul_le_mul_left u hsum, Nat.zero_le (a * b)]

-- Alternate the smallest and largest remaining values around the circle.
private theorem zigzagBound (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    ((zigzagPerm n i : ℕ) + 1) * ((zigzagPerm n (finRotate n i) : ℕ) + 1) ≤ f n := by
  let j := finRotate n i
  change ((zigzag i).val + 1) * ((zigzag j).val + 1) ≤ f n
  have hi := i.isLt
  have hj := j.isLt
  have hr := rotateVal i
  change j.val = _ at hr
  by_cases h : i.val + 1 < n
  · rw [if_pos h] at hr
    by_cases hp : i.val % 2 = 0
    · have hq : j.val % 2 ≠ 0 := by omega
      rw [zigzagVal i, zigzagVal j, if_pos hp, if_neg hq]
      exact productBound n _ _ (by omega) (by omega)
    · have hq : j.val % 2 = 0 := by omega
      rw [zigzagVal i, zigzagVal j, if_neg hp, if_pos hq, Nat.mul_comm]
      exact productBound n _ _ (by omega) (by omega)
  · rw [if_neg h] at hr
    have hq : j.val % 2 = 0 := by omega
    rw [zigzagVal j, if_pos hq, hr, Nat.mul_comm]
    exact productBound n _ _ (by omega) (by omega)

-- A nonempty set of positions closed under cyclic succession is the entire circle.
private lemma orbit {n : ℕ} (s : Set (Fin n)) (hs : Set.MapsTo (finRotate n) s s)
    {i : Fin n} (hi : i ∈ s) (j : Fin n) : j ∈ s := by
  have := i.neZero
  have h := hs.iterate (j - i).val hi
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply] at h
  simpa using h

private theorem arrangementLowerBound (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ i : Fin n, f n ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1) := by
  classical
  let m := (n + 1) / 2
  let cut : Fin n := ⟨m - 1, by omega⟩
  -- In one-based labels, small entries are below m and large entries are at least n+2-m.
  -- Reflection pairs the two sets, and the label m belongs to neither.
  let labels := Finset.Iio cut
  let small := labels.map σ.symm.toEmbedding
  let large := labels.map (Fin.revPerm.trans σ.symm).toEmbedding
  have sm (i) : i ∈ small ↔ (σ i).val < m - 1 := by
    simp [small, labels, Finset.mem_map_equiv, Fin.lt_def, cut]
  have lg (i) : i ∈ large ↔ n + 2 - m ≤ (σ i).val + 1 := by
    rw [Finset.mem_map_equiv, Finset.mem_Iio]
    change n - ((σ i).val + 1) < m - 1 ↔ _
    omega
  by_contra! fail
  let r := finRotate n
  have neighbors (i) : (i ∈ large → r i ∈ small) ∧ (r i ∈ large → i ∈ small) := by
    rw [lg, sm, lg, sm]
    have h := fail i
    rw [closedForm] at h
    change (σ i).val.succ * (σ (r i)).val.succ < m * (n + 2 - m) at h
    constructor <;> intro big <;> by_contra! outside
    · exact h.not_ge ((Nat.mul_comm m _).trans_le (Nat.mul_le_mul big (by omega)))
    · exact h.not_ge (Nat.mul_le_mul (by omega) big)
  -- Each large entry has a small predecessor. Equal sizes use up all small entries.
  have backward : large.map r.symm.toEmbedding = small := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (neighbors (r.symm i)).2 (by simpa using hi)
    · simp [large, small]
  let s : Set (Fin n) := {i | i ∈ small ∨ i ∈ large}
  have closed : Set.MapsTo r s s := by
    intro i hi
    rcases hi with hi | hi
    · right
      simpa [← backward, Finset.mem_map_equiv] using hi
    · exact Or.inl ((neighbors i).1 hi)
  let first : Fin n := ⟨0, by omega⟩
  have start : σ.symm first ∈ s := Or.inl ((sm _).2 (by simp [first]; omega))
  obtain lo | hi := orbit s closed start (σ.symm cut)
  · simp [sm, cut] at lo
  · have h := (lg _).1 hi
    simp [cut] at h
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a064796.main := by
  intro n hn
  refine ⟨arrangementLowerBound n hn, ?_⟩
  intro b hb
  obtain ⟨i, hi⟩ := hb (zigzagPerm n)
  exact hi.trans (zigzagBound n hn i)
