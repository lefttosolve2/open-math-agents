import OMAReductions.R_oeis_a357082_R1

/-! A finite certificate for A357082: each listed term is admissible and every smaller
number is ruled out, so `a 1, …, a 49` are computed exactly. They contain every `m` in
`[1, 30]`. Binary strings are evaluated through a fuelled copy of `Nat.digits 2`. -/
namespace A357082Certificate

open OMA.S_oeis_a357082

/-- Little-endian binary digits, with fuel. -/
private def bitsRev : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else (x % 2) :: bitsRev f (x / 2)

private theorem bitsRev_eq : ∀ f x : ℕ, x < 2 ^ f → bitsRev f x = Nat.digits 2 x
  | 0, x, h => by
    have hx : x = 0 := by simpa using h
    subst hx
    simp [bitsRev]
  | f + 1, x, h => by
    by_cases hx : x = 0
    · subst hx
      simp [bitsRev]
    · have h2 : x / 2 < 2 ^ f := by
        rw [pow_succ] at h
        omega
      simp only [bitsRev, if_neg hx]
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx), bitsRev_eq f (x / 2) h2]

private def binF (x : ℕ) : List ℕ := if x = 0 then [0] else (bitsRev x x).reverse

private theorem binF_eq (x : ℕ) : binF x = bin x := by
  unfold binF bin
  split_ifs with hx
  · rfl
  · rw [bitsRev_eq x x Nat.lt_two_pow_self]

/-- The admissibility test of `next` for a nonempty prefix. -/
private def fits (used : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ used ∧ ¬ (bin (used.getLastD 0 + k)).IsInfix (used.flatMap bin)

private def fastFits (used str : List ℕ) (last k : ℕ) : Bool :=
  decide (0 < k ∧ k ∉ used ∧ ¬ (binF (last + k)).IsInfix str)

private theorem fast_iff {used str : List ℕ} {last k : ℕ} (hlast : used.getLastD 0 = last)
    (hstr : str = used.flatMap bin) : fastFits used str last k = true ↔ fits used k := by
  subst hlast hstr
  simp only [fastFits, fits, decide_eq_true_eq, binF_eq]

private def valid (used str : List ℕ) (last : ℕ) : List ℕ → Bool
  | [] => true
  | k :: more =>
    fastFits used str last k &&
    ((List.range k).all fun j => !fastFits used str last j) &&
    valid (used ++ [k]) (str ++ binF k) k more

private theorem next_of_valid {used : List ℕ} {k : ℕ} (hne : used ≠ [])
    (hk : fits used k) (hm : ∀ j < k, ¬ fits used j) : next used = k := by
  unfold next
  rw [if_neg hne]
  change sInf {j | fits used j} = k
  apply le_antisymm (Nat.sInf_le hk)
  by_contra! h
  exact hm _ h (Nat.sInf_mem (show ({j | fits used j} : Set ℕ).Nonempty from ⟨k, hk⟩))

private theorem occurs {trace used str : List ℕ} {i last : ℕ}
    (hi : pre (i + 1) = used) (hlast : used.getLastD 0 = last)
    (hstr : str = used.flatMap bin) (ok : valid used str last trace = true) :
    ∀ m ∈ trace, ∃ n : ℕ, a (n + 1) = m := by
  induction trace generalizing i used str last with
  | nil => simp
  | cons k ks ih =>
    simp only [valid, Bool.and_eq_true] at ok
    obtain ⟨⟨hk, hs⟩, rest⟩ := ok
    have hne : used ≠ [] := by
      rw [← hi]
      exact OMA.R_oeis_a357082_R1.pre_ne_nil i
    have minimal : ∀ j < k, ¬ fits used j := by
      intro j hj E
      have U := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
      simp [(fast_iff hlast hstr).mpr E] at U
    have hnext := next_of_valid hne ((fast_iff hlast hstr).mp hk) minimal
    have ha : a (i + 1) = k := by
      show next (pre (i + 1)) = k
      rw [hi]
      exact hnext
    have hp : pre (i + 1 + 1) = used ++ [k] := by
      rw [OMA.R_oeis_a357082_R1.pre_succ, hi, ha]
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨i, ha⟩
    · apply ih hp (by simp)
        (by rw [hstr, List.flatMap_append, List.flatMap_singleton, binF_eq]) rest m hm

private def trace : List ℕ := [1, 2, 3, 4, 5, 10, 6, 9, 7, 17, 12, 20, 13, 16, 18, 11, 21, 15,
  19, 23, 38, 26, 8, 24, 37, 27, 34, 30, 31, 33, 32, 40, 36, 28, 44, 41, 35, 29, 43, 39, 25, 47,
  53, 51, 49, 42, 22, 50, 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a357082_R1.H1 := by
  intro m hm hb
  have covers : ∀ j : Fin 31, j.val = 0 ∨ j.val ∈ trace := by decide +kernel
  rcases covers ⟨m, by omega⟩ with h | h
  · have h0 : m = 0 := h
    omega
  · exact occurs (i := 0) (used := [0]) (str := [0]) (last := 0) (by rfl) rfl (by decide)
      (by decide +kernel : valid [0] [0] 0 trace = true) m h

end A357082Certificate

theorem OMA.solution : OMA.R_oeis_a357082_R1.H1 := A357082Certificate.result
