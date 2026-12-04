import FormalConjectures.GreensOpenProblems.«15»

/-!
Green's Open Problem #15 (4-term progressions): a 136-Lipschitz function `ff : ℕ → ℤ` built from a
6-letter 4-uniform substitution (`HL`, `BL`) whose graph contains no 3-term (hence no 4-term) AP.
Instead of a 20,057-bit automaton table, `ff i + ff k = 2 * ff j` forces `letter i = letter j = letter k`
via `qq`, which together with `gg n % 3` and the base-4 residue class of `letter n` forces `i ≡ j ≡ k (mod 4)`
and then `letter (i/4) = letter (j/4) = letter (k/4)` mod 9, yielding an immediate descent on `i + j + k`.
-/

namespace Green15Solution

open scoped NNReal

private def HL : List (List ℕ) := [[0,2,0,1],[0,4,0,1],[0,2,5,1],[5,4,0,3],[5,2,5,3],[5,4,5,3]]
private def BL : List (List ℤ) := [[0,-3,-4,-7],[0,-3,-1,-4],[0,-3,-4,-1],[0,3,5,2],[0,3,2,5],[0,3,5,8]]
private def WL : List ℤ := [0,1,2,4,5,6]
private def QL : List ℤ := [0,1,3,4,9,10]

private def hh (a x : ℕ) : ℕ := (HL.getD a []).getD x 0
private def bb (a x : ℕ) : ℤ := (BL.getD a []).getD x 0
private def ww (a : ℕ) : ℤ := WL.getD a 0
private def qq (a : ℕ) : ℤ := QL.getD a 0

private def q1 (n : ℕ) : ℕ :=
  if n = 0 then 5 else hh (q1 (n / 4)) (n % 4)
termination_by n

private def gg (n : ℕ) : ℤ :=
  if n = 0 then 0 else 3 * gg (n / 4) + bb (q1 (n / 4)) (n % 4)
termination_by n

private lemma q2 : q1 0 = 5 := by rw [q1]; rfl
private lemma q3 : gg 0 = 0 := by rw [gg]; rfl

private lemma q4 (m j : ℕ) (hj : j < 4) : q1 (4 * m + j) = hh (q1 m) j := by
  by_cases h : 4 * m + j = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
    simp [q2, hh, HL]
  · rw [q1, if_neg h, show (4 * m + j) / 4 = m by omega, show (4 * m + j) % 4 = j by omega]

private lemma q5 (m j : ℕ) (hj : j < 4) : gg (4 * m + j) = 3 * gg m + bb (q1 m) j := by
  by_cases h : 4 * m + j = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
    simp [q3, q2, bb, BL]
  · rw [gg, if_neg h, show (4 * m + j) / 4 = m by omega, show (4 * m + j) % 4 = j by omega]

private lemma q6 : ∀ a < 6, ∀ x < 4, hh a x < 6 := by decide
private lemma q7 : ∀ a < 6, ∀ x < 3, bb a (x + 1) - bb a x = ww (hh a x) - 3 := by decide
private lemma q8 : ∀ a < 6, bb a 3 = 3 * ww a - 9 - ww (hh a 3) + 3 ∧ bb a 0 = 0 := by decide
private lemma q9 : ∀ a < 6, 0 ≤ qq a ∧ qq a ≤ 10 ∧ 0 ≤ ww a ∧ ww a ≤ 6 := by decide

private lemma q10 (n : ℕ) : q1 n < 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 4 ∧ n = 4 * m + j := ⟨n / 4, n % 4, by omega, by omega⟩
    rw [q4 m j hj]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [q2]; exact q6 5 (by decide) j hj
    · exact q6 _ (ih m (by omega)) j hj

private lemma q11 (n : ℕ) : gg (n + 1) - gg n = ww (q1 n) - 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 4 ∧ n = 4 * m + j := ⟨n / 4, n % 4, by omega, by omega⟩
    have hl := q10 m
    rcases (show j < 3 ∨ j = 3 by omega) with h3 | rfl
    · rw [show 4 * m + j + 1 = 4 * m + (j + 1) by omega, q5 m (j + 1) (by omega),
        q5 m j hj, q4 m j hj]
      linarith [q7 (q1 m) hl j h3]
    · rw [show 4 * m + 3 + 1 = 4 * (m + 1) + 0 by omega, q5 (m + 1) 0 (by decide),
        q5 m 3 (by decide), q4 m 3 (by decide)]
      have hm : gg (m + 1) - gg m = ww (q1 m) - 3 := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · have h1 := q5 0 1 (by decide)
          simp [q3, q2, bb, BL, ww, WL] at h1 ⊢; linarith
        · exact ih m (by omega)
      have h1 := (q8 (q1 m) hl).1
      have h0' := (q8 (q1 (m + 1)) (q10 _)).2
      linarith

private def ff (n : ℕ) : ℤ := 21 * (gg n + 3 * n) + qq (q1 n) - 10

private lemma q12 : LipschitzWith 136 ff := by
  have hlip (m d : ℕ) : |ff (m + d) - ff m| ≤ 136 * d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hs : |ff (m + d + 1) - ff (m + d)| ≤ 136 := by
        have := q11 (m + d)
        have := q9 _ (q10 (m + d + 1)); have := q9 _ (q10 (m + d))
        unfold ff; rw [abs_le]; push_cast; constructor <;> linarith
      rw [show m + (d + 1) = m + d + 1 by omega]; push_cast
      calc |ff (m + d + 1) - ff m|
        _ = |(ff (m + d + 1) - ff (m + d)) + (ff (m + d) - ff m)| := by ring_nf
        _ ≤ |ff (m + d + 1) - ff (m + d)| + |ff (m + d) - ff m| := abs_add_le _ _
        _ ≤ 136 * (d + 1) := by linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Int.dist_eq, Nat.dist_eq, abs_sub_comm (ff x : ℝ), abs_sub_comm (x : ℝ)]
  have h1 : (|ff (x + d) - ff x| : ℝ) ≤ (136 * (d : ℤ) : ℤ) := by exact_mod_cast hlip x d
  have h2 : |((x + d : ℕ) : ℝ) - (x : ℝ)| = (d : ℝ) := by
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
  simpa [h2] using h1

private def q13 (a x : ℕ) : Bool :=
  match a with | 0 | 5 => x == 0 || x == 2 | 2 | 4 => x == 1 | _ => x == 3

private def g3 (x : ℕ) : ℤ := if x < 2 then 0 else 2

private lemma q14 : ∀ a < 6, ∀ x < 4, q13 (hh a x) x = true := by decide
private lemma q15 : ∀ a < 6, ∀ x < 4, bb a x % 3 = g3 x := by decide

private lemma q16 (n : ℕ) : q13 (q1 n) (n % 4) = true := by
  have h := q4 (n / 4) (n % 4) (by omega)
  rw [show 4 * (n / 4) + n % 4 = n by omega] at h
  rw [h]; exact q14 _ (q10 _) _ (by omega)

private lemma q17 (n : ℕ) : gg n % 3 = g3 (n % 4) := by
  have h := q5 (n / 4) (n % 4) (by omega)
  rw [show 4 * (n / 4) + n % 4 = n by omega] at h
  rw [h, Int.mul_add_emod_self_left]; exact q15 _ (q10 _) _ (by omega)

private lemma q18 :
    (List.range 6).all (fun a => (List.range 4).all fun x => (List.range 4).all fun y => (List.range 4).all fun z =>
      !(q13 a x && q13 a y && q13 a z && decide ((x + z) % 4 = 2 * y % 4) && decide ((g3 x + g3 z) % 3 = 2 * g3 y % 3)) ||
      (x == y && y == z)) = true := by decide +kernel

private lemma q19 :
    (List.range 6).all (fun a => (List.range 6).all fun b => (List.range 6).all fun c => (List.range 4).all fun x =>
      !(hh a x == hh b x && hh b x == hh c x) ||
      (List.range 4).all fun u => (List.range 4).all fun v => (List.range 4).all fun w =>
        !(q13 a u && q13 b v && q13 c w && decide ((u + w) % 4 = 2 * v % 4) &&
          decide (((g3 u - 2 * g3 v + g3 w) * 3 + (bb a x - 2 * bb b x + bb c x)) % 9 = 0)) ||
        (a == b && b == c)) = true := by decide +kernel

private lemma q20 {a x y z : ℕ} (ha : a < 6) (hx : x < 4) (hy : y < 4) (hz : z < 4)
    (h1 : q13 a x = true) (h2 : q13 a y = true) (h3 : q13 a z = true)
    (h4 : (x + z) % 4 = 2 * y % 4) (h5 : (g3 x + g3 z) % 3 = 2 * g3 y % 3) : x = y ∧ y = z := by
  have h := List.all_eq_true.1 q18 a (List.mem_range.2 ha)
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h x hx y hy z hz; simp [h1, h2, h3, h4, h5] at h; exact h

private lemma q21 {a b c x u v w : ℕ} (ha : a < 6) (hb : b < 6) (hc : c < 6) (hx : x < 4)
    (h1 : hh a x = hh b x) (h2 : hh b x = hh c x) (hu : u < 4) (hv : v < 4) (hw : w < 4)
    (h3 : q13 a u = true) (h4 : q13 b v = true) (h5 : q13 c w = true)
    (h6 : (u + w) % 4 = 2 * v % 4)
    (h7 : ((g3 u - 2 * g3 v + g3 w) * 3 + (bb a x - 2 * bb b x + bb c x)) % 9 = 0) : a = b ∧ b = c := by
  have h := List.all_eq_true.1 q19 a (List.mem_range.2 ha)
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h b hb c hc x hx
  simp only [h1, h2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true, List.mem_range] at h
  have h := h u hu v hv w hw; simp [h3, h4, h5, h6, h7] at h; exact h

private lemma q22 : ∀ a < 6, ∀ b < 6, ∀ c < 6, qq a - 2 * qq b + qq c = 0 → a = b ∧ b = c := by decide

private lemma q23 (s i j k : ℕ) (hs : i + j + k = s)
    (h : i + k = 2 * j) (hg : gg i + gg k = 2 * gg j)
    (hl : q1 i = q1 j ∧ q1 j = q1 k) : i = j ∧ j = k := by
  induction s using Nat.strong_induction_on generalizing i j k with
  | _ s ih =>
    have hxyz : i % 4 = j % 4 ∧ j % 4 = k % 4 := by
      refine q20 (q10 i) (by omega) (by omega) (by omega)
        (q16 i) (hl.1 ▸ q16 j) (hl.1.trans hl.2 ▸ q16 k) (by omega) ?_
      have hi := q17 i; have hj := q17 j; have hk := q17 k; omega
    set x := i % 4; set i' := i / 4; set j' := j / 4; set k' := k / 4
    have hx : x < 4 := by omega
    have hi : i = 4 * i' + x := by omega
    have hj : j = 4 * j' + x := by omega
    have hk : k = 4 * k' + x := by omega
    rw [hi, hj, hk] at hl hg
    rw [q4 i' x hx, q4 j' x hx, q4 k' x hx] at hl
    rw [q5 i' x hx, q5 j' x hx, q5 k' x hx] at hg
    have hp : q1 i' = q1 j' ∧ q1 j' = q1 k' := by
      refine q21 (q10 i') (q10 j') (q10 k') hx hl.1 hl.2
        (by omega) (by omega) (by omega) (q16 i') (q16 j') (q16 k') (by omega) ?_
      have := q17 i'; have := q17 j'; have := q17 k'; omega
    have hg' : gg i' + gg k' = 2 * gg j' := by rw [hp.1, hp.2] at hg; omega
    by_cases h0 : i' + j' + k' = 0
    · omega
    · obtain ⟨h1, h2⟩ := ih (i' + j' + k') (by omega) i' j' k' rfl (by omega) hg' hp
      omega

theorem main : type_of% @Green15.green_15_ap4 := by
  refine ⟨136, ff, q12, fun t hts ⟨a, d, hcard, hteq⟩ => ?_⟩
  have g (n : ℕ) (hn : n < 4) : ∃ i : ℕ, ((i : ℤ), ff i) = a + n • d :=
    hts (hteq ▸ ⟨n, by exact_mod_cast hn, rfl⟩)
  obtain ⟨i0, h0⟩ := g 0 (by decide); obtain ⟨i1, h1⟩ := g 1 (by decide); obtain ⟨i2, h2⟩ := g 2 (by decide)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, nsmul_eq_mul] at h0 h1 h2
  have h1' : i0 + i2 = 2 * i1 := by simp at h0 h1 h2; omega
  have h2' : ff i0 + ff i2 = 2 * ff i1 := by simp at h0 h1 h2; omega
  have hl : q1 i0 = q1 i1 ∧ q1 i1 = q1 i2 := by
    have := q9 _ (q10 i0); have := q9 _ (q10 i1); have := q9 _ (q10 i2)
    unfold ff at h2'; exact q22 _ (q10 i0) _ (q10 i1) _ (q10 i2) (by omega)
  have hg : gg i0 + gg i2 = 2 * gg i1 := by
    unfold ff at h2'; rw [hl.1, hl.2] at h2'; omega
  obtain ⟨hi01, _⟩ := q23 (i0 + i1 + i2) i0 i1 i2 rfl h1' hg hl
  have hd : d = 0 := Prod.ext (by simp at h0 h1 h2 ⊢; omega) (by subst hi01; simp at h0 h1 ⊢; omega)
  have hle : ENat.card t ≤ 1 :=
    (Set.encard_le_encard (show t ⊆ {a} by rw [hteq]; rintro _ ⟨_, _, rfl⟩; simp [hd])).trans_eq (Set.encard_singleton a)
  rw [hcard] at hle; norm_num at hle

end Green15Solution

theorem OMA.solution : type_of% @Green15.green_15_ap4 := Green15Solution.main
