import OMAReductions.R_Erdos472_erdos_472_R1
-- Step Erdos472.erdos_472.R1.H1: hypothesis H1 of reduction Erdos472.erdos_472.R1
-- Credit: @muhuuh

/-!
The bridge of reduction `Erdos472.erdos_472.R1`: a nonempty strictly increasing list of primes
whose deterministic greedy extension never stalls yields an Ulam prime extension.

The `k`-step extensions form a chain of prefixes; `q i` is the `i`-th entry of the `i`-step
extension. Because every extension stays strictly increasing, the first element `p` found by
`List.find?` is the least one making `last + p - 1` prime, which gives `IsLeast`.
-/

namespace Erdos472R1H1Aux

/-- One step of the deterministic greedy extension. -/
def step (prev : List ℕ) : List ℕ :=
  match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
  | some p => prev ++ [prev.getLastD 0 + p - 1]
  | none => prev

/-- The `k`-step extension. -/
def seq (L : List ℕ) (k : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) L (fun _ prev => step prev) k

lemma seq_zero (L : List ℕ) : seq L 0 = L := rfl

lemma seq_succ (L : List ℕ) (k : ℕ) : seq L (k + 1) = step (seq L k) := rfl

lemma find_min {f : ℕ → Bool} {p : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → l.find? f = some p → ∀ x ∈ l, f x = true → p ≤ x
  | [], _, h, _, _, _ => by simp at h
  | a :: t, hl, h, x, hx, hfx => by
    rw [List.pairwise_cons] at hl
    by_cases ha : f a = true
    · simp only [List.find?_cons, ha] at h
      cases h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_refl _
      · exact (hl.1 x hx).le
    · have ha' : f a = false := by simpa using ha
      simp only [List.find?_cons, ha'] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hfx ha
      · exact find_min hl.2 h x hx hfx

lemma le_getLastD_cons : ∀ (t : List ℕ) (a : ℕ), (a :: t).Pairwise (· < ·) →
    ∀ x ∈ a :: t, x ≤ t.getLastD a
  | [], a, _, x, hx => by simp at hx; simp [hx]
  | b :: t, a, hl, x, hx => by
    have hl' := List.pairwise_cons.mp hl
    have hab : a < b := hl'.1 b (by simp)
    have ih := le_getLastD_cons t b hl'.2
    simp only [List.getLastD_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab.le.trans (ih b (by simp))
    · exact ih x hx

lemma le_getLastD {l : List ℕ} (hl : l.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.getLastD 0 := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    simp only [List.getLastD_cons]
    exact le_getLastD_cons t a hl x hx

lemma step_spec (s : List ℕ) (hs : s.Pairwise (· < ·))
    (h : ∃ p ∈ s, (s.getLastD 0 + p - 1).Prime) :
    ∃ p ∈ s, step s = s ++ [s.getLastD 0 + p - 1] ∧ (s.getLastD 0 + p - 1).Prime ∧
      ∀ x ∈ s, (s.getLastD 0 + x - 1).Prime → p ≤ x := by
  obtain ⟨p0, hp0, hpp0⟩ := h
  cases hf : s.find? (fun p => decide (Nat.Prime (s.getLastD 0 + p - 1))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true hpp0) (hf p0 hp0)
  | some p =>
    refine ⟨p, List.mem_of_find?_eq_some hf, ?_, ?_, ?_⟩
    · simp only [step, hf]
    · have := List.find?_some hf
      simpa using this
    · intro x hx hxp
      exact find_min hs hf x hx (decide_eq_true hxp)

lemma step_prefix (s : List ℕ) : s <+: step s := by
  unfold step
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

lemma seq_prefix (L : List ℕ) {j k : ℕ} (h : j ≤ k) : seq L j <+: seq L k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (by rw [seq_succ]; exact step_prefix _)

lemma getElem?_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂[i]? = l₁[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

lemma inv (L : List ℕ) (hpr : ∀ p ∈ L, p.Prime) (hs : L.Pairwise (· < ·))
    (hk : ∀ k, ∃ p ∈ seq L k, ((seq L k).getLastD 0 + p - 1).Prime) :
    ∀ k, (∀ x ∈ seq L k, x.Prime) ∧ (seq L k).Pairwise (· < ·) ∧
      (seq L k).length = L.length + k := by
  intro k
  induction k with
  | zero => exact ⟨hpr, hs, rfl⟩
  | succ k ih =>
    obtain ⟨ihp, ihs, ihl⟩ := ih
    obtain ⟨p, hp, hstep, hprime, -⟩ := step_spec (seq L k) ihs (hk k)
    have hp2 := (ihp p hp).two_le
    rw [seq_succ, hstep]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ihp x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact hprime
    · rw [List.pairwise_append]
      refine ⟨ihs, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      have := le_getLastD ihs ha
      omega
    · simp [ihl]
      omega

end Erdos472R1H1Aux

open Erdos472R1H1Aux in
theorem OMA.solution : OMA.R_Erdos472_erdos_472_R1.H1 := by
  rintro ⟨L, hne, hpr, hs, hk⟩
  have hk' : ∀ k, ∃ p ∈ seq L k, ((seq L k).getLastD 0 + p - 1).Prime := fun k => hk k
  have I := inv L hpr hs hk'
  have hm : 0 < L.length := List.length_pos_of_ne_nil hne
  have agree : ∀ j i, i < (seq L j).length → (seq L j)[i]? = (seq L i)[i]? := by
    intro j i hi
    rcases le_total i j with hij | hji
    · have hi' : i < (seq L i).length := by rw [(I i).2.2]; omega
      exact getElem?_of_prefix (seq_prefix L hij) hi'
    · exact (getElem?_of_prefix (seq_prefix L hji) hi).symm
  refine ⟨L.length, fun i => ((seq L i)[i]?).getD 0, ⟨hm, ?_, ?_⟩, ?_⟩
  · intro i hi
    have e := agree 0 i (by rw [seq_zero]; exact hi)
    rw [seq_zero] at e
    show Nat.Prime (((seq L i)[i]?).getD 0)
    rw [← e, List.getElem?_eq_getElem hi]
    exact hpr _ (List.getElem_mem hi)
  · intro i j hij hj
    have hi : i < L.length := lt_trans hij hj
    have ei := agree 0 i (by rw [seq_zero]; exact hi)
    have ej := agree 0 j (by rw [seq_zero]; exact hj)
    rw [seq_zero] at ei ej
    show ((seq L i)[i]?).getD 0 < ((seq L j)[j]?).getD 0
    rw [← ei, ← ej, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    exact List.pairwise_iff_getElem.mp hs i j hi hj hij
  · intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = L.length + k := ⟨t - L.length, by omega⟩
    obtain ⟨hsp, hss, hsl⟩ := I k
    set s := seq L k with hsdef
    obtain ⟨p, hp, hstep, hprime, hmin⟩ := step_spec s hss (hk' k)
    have hp2 := (hsp p hp).two_le
    -- the value at index `t`
    have hqt : ((seq L (L.length + k))[L.length + k]?).getD 0 = s.getLastD 0 + p - 1 := by
      have e := agree (k + 1) (L.length + k) (by rw [(I (k + 1)).2.2]; omega)
      rw [← e, seq_succ, ← hsdef, hstep, List.getElem?_append_right (by omega), hsl]
      simp
    -- the value at index `t - 1`
    have hqprev : ((seq L (L.length + k - 1))[L.length + k - 1]?).getD 0 = s.getLastD 0 := by
      have e := agree k (L.length + k - 1) (by rw [← hsdef, hsl]; omega)
      rw [← e, ← hsdef, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hsl]
    -- values at indices `i < t`
    have hqi : ∀ i, i < L.length + k → ((seq L i)[i]?).getD 0 = s[i]?.getD 0 := by
      intro i hi
      rw [← agree k i (by rw [← hsdef, hsl]; exact hi)]
    constructor
    · rw [Set.mem_setOf_eq]
      unfold Erdos472.EligibleNextPrime
      dsimp only
      rw [hqt, hqprev]
      refine ⟨hprime, by omega, ?_⟩
      obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
      refine ⟨i, by rw [← hsl]; exact hi, ?_⟩
      rw [hqi i (by rw [← hsl]; exact hi), List.getElem?_eq_getElem hi]
      simp [hpi]
    · rintro r ⟨hrp, hlt, i, hi, hr⟩
      show ((seq L (L.length + k))[L.length + k]?).getD 0 ≤ r
      dsimp only at hr hlt
      rw [hqprev] at hr hlt
      rw [hqt]
      have hi' : i < s.length := by rw [hsl]; exact hi
      rw [hqi i hi, List.getElem?_eq_getElem hi'] at hr
      simp only [Option.getD_some] at hr
      have hle := hmin s[i] (List.getElem_mem hi') (by rw [← hr]; exact hrp)
      omega
