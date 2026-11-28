import OMAStatements.S_oeis_a138670

-- oeis-a138670
-- Credit: @kristianstoyl

/-!
A138670. Write `sigma` for the choral substitution `0 -> 001`, `1 -> 011` and `tau` for the gap
substitution `1 -> 12`, `2 -> 123`, `3 -> 1233`. With `phi : 0 -> 12, 1 -> 3` one has
`tau (phi x) = phi (sigma x)`, hence `gapWord (k+1) = phi (stewartWord k)`. In `sigma L` the
zeros sit at `3m` (always) and `3m+1` (when `L m = 0`), so the zero positions of `sigma L` are
the running sums of `phi L`. The words are stable under extension, which gives the statement.
-/

open OMA.S_oeis_a138670

namespace OMA.P_a138670

def phi (x : ℕ) : List ℕ := if x = 0 then [1, 2] else [3]

/-- Running sums: `rs s [x1, x2, ...] = [s, s + x1, s + x1 + x2, ...]` (one entry per element). -/
def rs : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, x :: xs => s :: rs (s + x) xs

lemma phi_sigma (x : ℕ) : (phi x).flatMap gapLetter = (stewartLetter x).flatMap phi := by
  by_cases h : x = 0
  · subst h; rfl
  · simp [phi, stewartLetter, h, gapLetter]

lemma gap_eq (k : ℕ) : gapWord (k + 1) = (stewartWord k).flatMap phi := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gapWord, ih, stewartWord, List.flatMap_assoc, List.flatMap_assoc]
    congr 1
    funext x
    exact phi_sigma x

lemma zp_cons0 (R : List ℕ) :
    zeroPositions (0 :: 0 :: 1 :: R) = 0 :: 1 :: (zeroPositions R).map (· + 3) := by
  simp [zeroPositions, List.map_map]

lemma zp_cons1 (R : List ℕ) :
    zeroPositions (0 :: 1 :: 1 :: R) = 0 :: (zeroPositions R).map (· + 3) := by
  simp [zeroPositions, List.map_map]

lemma key (L : List ℕ) : ∀ s, (zeroPositions (L.flatMap stewartLetter)).map (· + s) =
    rs s (L.flatMap phi) := by
  induction L with
  | nil => intro s; simp [zeroPositions, rs]
  | cons x L ih =>
    intro s
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases h : x = 0
    · have e1 : stewartLetter x = [0, 0, 1] := by simp [stewartLetter, h]
      have e2 : phi x = [1, 2] := by simp [phi, h]
      rw [e1, e2]
      simp only [List.cons_append, List.nil_append]
      rw [zp_cons0]
      simp only [List.map_cons, List.map_map, rs]
      rw [← ih (s + 1 + 2)]
      have e3 : (zeroPositions (L.flatMap stewartLetter)).map ((fun x => x + s) ∘ fun x => x + 3) =
          (zeroPositions (L.flatMap stewartLetter)).map (fun x => x + (s + 1 + 2)) := by
        apply List.map_congr_left
        intro y _
        simp only [Function.comp]
        omega
      rw [e3, Nat.zero_add, Nat.add_comm 1 s]
    · have e1 : stewartLetter x = [0, 1, 1] := by simp [stewartLetter, h]
      have e2 : phi x = [3] := by simp [phi, h]
      rw [e1, e2]
      simp only [List.cons_append, List.nil_append]
      rw [zp_cons1]
      simp only [List.map_cons, List.map_map, rs]
      rw [← ih (s + 3)]
      have e3 : (zeroPositions (L.flatMap stewartLetter)).map ((fun x => x + s) ∘ fun x => x + 3) =
          (zeroPositions (L.flatMap stewartLetter)).map (fun x => x + (s + 3)) := by
        apply List.map_congr_left
        intro y _
        simp only [Function.comp]
        omega
      rw [e3, Nat.zero_add]

lemma zp_eq (n : ℕ) : zeroPositions (stewartWord (n + 1)) = rs 0 (gapWord (n + 1)) := by
  rw [gap_eq, stewartWord, ← key (stewartWord n) 0]
  simp

lemma rs_getD (l : List ℕ) : ∀ (s n : ℕ), n < l.length →
    (rs s l).getD n 0 = s + ∑ i ∈ Finset.range n, l.getD i 0 := by
  induction l with
  | nil => intro s n h; simp at h
  | cons x xs ih =>
    intro s n h
    cases n with
    | zero => simp [rs]
    | succ m =>
      have hm : m < xs.length := by simpa using h
      rw [Finset.sum_range_succ']
      simp only [rs, List.getD_cons_succ, List.getD_cons_zero]
      rw [ih (s + x) m hm]
      omega

lemma len_sigma (L : List ℕ) : (L.flatMap stewartLetter).length = 3 * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have : (stewartLetter x).length = 3 := by
      unfold stewartLetter; split <;> rfl
    omega

lemma len_phi (L : List ℕ) : L.length ≤ (L.flatMap phi).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (phi x).length := by
      unfold phi; split <;> simp
    omega

lemma len_stewart (k : ℕ) : (stewartWord k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stewartWord, len_sigma, ih, pow_succ]; ring

lemma len_gap (k : ℕ) : k < (gapWord (k + 1)).length := by
  rw [gap_eq]
  have h1 := len_phi (stewartWord k)
  rw [len_stewart] at h1
  have h2 : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  omega

lemma gap_step (k : ℕ) : ∃ T, gapWord (k + 1) = gapWord k ++ T := by
  induction k with
  | zero => exact ⟨[2], rfl⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T.flatMap gapLetter, ?_⟩
    conv_lhs => rw [gapWord, hT, List.flatMap_append]
    rfl

lemma gap_ext (k d : ℕ) : ∃ T, gapWord (k + d) = gapWord k ++ T := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨U, hU⟩ := gap_step (k + d)
    exact ⟨T ++ U, by rw [← Nat.add_assoc, hU, hT, List.append_assoc]⟩

lemma gap_getD (i n : ℕ) (h : i < n) : (gapWord (n + 1)).getD i 0 = b i := by
  obtain ⟨T, hT⟩ := gap_ext (i + 1) (n - i)
  have e : i + 1 + (n - i) = n + 1 := by omega
  rw [e] at hT
  rw [hT, List.getD_append _ _ _ _ (len_gap i)]
  rfl

end OMA.P_a138670

open OMA.P_a138670 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138670.main := by
  intro n
  show (zeroPositions (stewartWord (n + 1))).getD n 0 = _
  rw [zp_eq, rs_getD _ 0 n (len_gap n), Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  exact gap_getD i n (Finset.mem_range.mp hi)
