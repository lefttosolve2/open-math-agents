import OMAReductions.R_oeis_a322467_R1
import Mathlib.Tactic

/-! The repunits `1, 11, 111, ...` form an allowed sequence: their digit stream is all ones, so
every forced copy lands on ones. Each clause of `Allowed` only involves the terms up to the
index covering the copy position, so minimizing one coordinate at a time (the construction of
the merged `oeis-a377182.R1.H1`) keeps an allowed witness, and the limit sequence is allowed and
lexicographically least. The existence of the minimum was also checked by @vavo
(note #1698225). -/

namespace A322467H1
open OMA.S_oeis_a322467

/-- A non-dependent form of `DigitAt`. -/
def At (a : ℕ → ℕ) (k d : ℕ) : Prop :=
  ∃ i j : ℕ, startOf a i + j = k ∧ (digits (a i))[j]? = some d

theorem digitAt_iff (a : ℕ → ℕ) (k d : ℕ) : DigitAt a k d ↔ At a k d := by
  constructor
  · rintro ⟨i, j, hk, hd⟩
    exact ⟨i, j.val, hk, List.getElem?_eq_some_iff.mpr ⟨j.isLt, by simpa using hd⟩⟩
  · rintro ⟨i, j, hk, hd⟩
    obtain ⟨hj, hd'⟩ := List.getElem?_eq_some_iff.mp hd
    exact ⟨i, ⟨j, hj⟩, hk, by simpa using hd'⟩

theorem allowed_iff (a : ℕ → ℕ) : Allowed a ↔ Function.Injective a ∧ (∀ i, 0 < a i) ∧
    ∀ i j d, (digits (a i))[j]? = some d →
      At a (startOf a (i + 1) + a i - 1 + j) d := by
  unfold Allowed
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h i j d hd
    obtain ⟨hj, hd'⟩ := List.getElem?_eq_some_iff.mp hd
    have := (digitAt_iff _ _ _).mp (h i ⟨j, hj⟩)
    simpa [hd'] using this
  · intro h i j
    rw [digitAt_iff]
    exact h i j.val _ (List.getElem?_eq_some_iff.mpr ⟨j.isLt, rfl⟩)

theorem startOf_succ (a : ℕ → ℕ) (i : ℕ) :
    startOf a (i + 1) = startOf a i + (digits (a i)).length := by
  unfold startOf
  rw [Finset.sum_range_succ]

theorem len_pos {x : ℕ} (hx : 0 < x) : 0 < (digits x).length := by
  unfold digits
  rw [List.length_reverse]
  exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))

theorem le_startOf (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (i : ℕ) : i ≤ startOf a i := by
  induction i with
  | zero => simp [startOf]
  | succ n ih =>
    rw [startOf_succ]
    have := len_pos (hpos n)
    omega

theorem cover (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (k : ℕ) :
    ∃ i, startOf a i ≤ k ∧ k < startOf a (i + 1) := by
  classical
  have ex : ∃ n, k < startOf a (n + 1) := ⟨k, by have := le_startOf a hpos (k + 1); omega⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | m
  · simp [startOf]
  · have := Nat.find_min ex (show m < Nat.find ex by omega)
    omega

theorem startOf_congr {f g : ℕ → ℕ} {N : ℕ} (h : ∀ t < N, f t = g t) {m : ℕ} (hm : m ≤ N) :
    startOf f m = startOf g m := by
  unfold startOf
  apply Finset.sum_congr rfl
  intro t ht
  rw [h t (by simp at ht; omega)]

theorem at_transfer {f g : ℕ → ℕ} {N : ℕ} (h : ∀ t < N, f t = g t) (hg : ∀ i, 0 < g i)
    {k d : ℕ} (hk : k < N) (hat : At g k d) : At f k d := by
  obtain ⟨i, j, hij, hd⟩ := hat
  have hi : i ≤ k := (le_startOf g hg i).trans (by omega)
  refine ⟨i, j, ?_, ?_⟩
  · rw [startOf_congr h (by omega : i ≤ N)]
    exact hij
  · rw [h i (by omega)]
    exact hd

/-- The repunit with `i + 1` ones. -/
def rep (i : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (i + 1) 1)

theorem digits_rep (i : ℕ) : digits (rep i) = List.replicate (i + 1) 1 := by
  unfold digits rep
  rw [Nat.digits_ofDigits 10 (by norm_num) _
    (fun l hl => by rw [List.eq_of_mem_replicate hl]; norm_num) (fun h => by simp)]
  simp

theorem rep_pos (i : ℕ) : 0 < rep i := by
  rcases Nat.eq_zero_or_pos (rep i) with h | h
  · have := congrArg List.length (digits_rep i)
    rw [h] at this
    simp [digits] at this
  · exact h

theorem rep_inj : Function.Injective rep := by
  intro i j h
  have := congrArg (fun x => (digits x).length) h
  simpa [digits_rep] using this

theorem rep_at (k : ℕ) : At rep k 1 := by
  obtain ⟨i, h1, h2⟩ := cover rep rep_pos k
  refine ⟨i, k - startOf rep i, by omega, ?_⟩
  rw [startOf_succ, digits_rep, List.length_replicate] at h2
  rw [digits_rep, List.getElem?_replicate, if_pos (by omega)]

theorem seed : Allowed rep := by
  rw [allowed_iff]
  refine ⟨rep_inj, rep_pos, ?_⟩
  intro i j d hd
  have hd1 : d = 1 := by
    rw [digits_rep, List.getElem?_replicate] at hd
    split_ifs at hd <;> simp_all
  subst hd1
  exact rep_at _

private abbrev W := {f : ℕ → ℕ // Allowed f}

private def permitted (w : W) (n k : ℕ) : Prop :=
  ∃ v : W, (∀ j < n, v.val j = w.val j) ∧ v.val n = k

private theorem inhabitedAt (w : W) (n : ℕ) : ∃ k, permitted w n k :=
  ⟨w.val n, w, fun _ _ => rfl, rfl⟩

private noncomputable def best (w : W) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (inhabitedAt w n)

private theorem attain (w : W) (n : ℕ) : permitted w n (best w n) := by
  classical
  exact Nat.find_spec (inhabitedAt w n)

private noncomputable def chain : ℕ → W
  | 0 => ⟨_, seed⟩
  | n+1 => (attain (chain n) n).choose

private theorem keep (n j : ℕ) (hj : j < n) : (chain (n+1)).val j = (chain n).val j :=
  (attain (chain n) n).choose_spec.1 j hj

private noncomputable def limitSeq (n : ℕ) : ℕ := (chain (n+1)).val n

private theorem stable (n j : ℕ) (h : j < n) : (chain n).val j = limitSeq j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
    · exact (keep n j hj).trans (ih hj)
    · rfl

private theorem validLimit : Allowed limitSeq := by
  have hpos : ∀ i, 0 < limitSeq i := fun i =>
    ((allowed_iff _).mp (chain (i+1)).property).2.1 i
  rw [allowed_iff]
  refine ⟨?_, hpos, ?_⟩
  · intro i j h
    apply ((allowed_iff _).mp (chain (i + j + 3)).property).1
    rwa [stable (i + j + 3) i (by omega), stable (i + j + 3) j (by omega)]
  · intro i j d hd
    obtain ⟨k, hk⟩ : ∃ k, k = startOf limitSeq (i + 1) + limitSeq i - 1 + j := ⟨_, rfl⟩
    have hv := (allowed_iff _).mp (chain (k + i + 2)).property
    have hd' : (digits ((chain (k + i + 2)).val i))[j]? = some d := by
      rw [stable (k + i + 2) i (by omega)]
      exact hd
    have h1 := hv.2.2 i j d hd'
    rw [startOf_congr (fun t ht => stable (k + i + 2) t ht) (by omega : i + 1 ≤ k + i + 2),
      stable (k + i + 2) i (by omega), ← hk] at h1
    rw [← hk]
    exact at_transfer (fun t ht => (stable (k + i + 2) t ht).symm) hv.2.1 (by omega) h1

theorem solve : OMA.R_oeis_a322467_R1.H1 := by
  classical
  refine ⟨limitSeq, validLimit, ?_⟩
  intro b hb
  by_cases same : limitSeq = b
  · exact Or.inl same
  right
  have ex : ∃ j, limitSeq j ≠ b j := by
    by_contra! h
    exact same (funext h)
  let i := Nat.find ex
  have earlier (j : ℕ) (hj : j < i) : limitSeq j = b j := by
    by_contra h
    exact (Nat.not_le_of_lt hj) (Nat.find_min' ex h)
  have allow : permitted (chain i) i (b i) := by
    refine ⟨⟨b, hb⟩, ?_, rfl⟩
    intro j hj
    exact (earlier j hj).symm.trans (stable i j hj).symm
  have low : best (chain i) i ≤ b i := Nat.find_min' (inhabitedAt (chain i) i) allow
  have eqbest : limitSeq i = best (chain i) i := (attain (chain i) i).choose_spec.2
  exact ⟨i, earlier, lt_of_le_of_ne (eqbest.le.trans low) (Nat.find_spec ex)⟩

end A322467H1

theorem OMA.solution : OMA.R_oeis_a322467_R1.H1 := A322467H1.solve
