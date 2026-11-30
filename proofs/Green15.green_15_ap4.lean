import FormalConjectures.GreensOpenProblems.«15»

/-!
Green's Open Problem #15 (4-term progressions): a 136-Lipschitz function `ff : ℕ → ℤ`
from a 6-letter 4-uniform substitution whose graph contains no 3-term AP via base-4 descent.
-/

section
open scoped NNReal

private def hh (a x : ℕ) : ℕ := ([[0,2,0,1],[0,4,0,1],[0,2,5,1],[5,4,0,3],[5,2,5,3],[5,4,5,3]].getD a []).getD x 0
private def bb (a x : ℕ) : ℤ := ([[0,-3,-4,-7],[0,-3,-1,-4],[0,-3,-4,-1],[0,3,5,2],[0,3,2,5],[0,3,5,8]].getD a []).getD x 0
private def ww (a : ℕ) : ℤ := [0,1,2,4,5,6].getD a 0
private def qq (a : ℕ) : ℤ := [0,1,3,4,9,10].getD a 0

private def letter (n : ℕ) : ℕ := if n = 0 then 5 else hh (letter (n / 4)) (n % 4)
termination_by n

private def gg (n : ℕ) : ℤ := if n = 0 then 0 else 3 * gg (n / 4) + bb (letter (n / 4)) (n % 4)
termination_by n

private lemma letter_four (m j : ℕ) (hj : j < 4) : letter (4 * m + j) = hh (letter m) j := by
  by_cases h : 4 * m + j = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
    rw [letter]; simp [hh]
  · rw [letter, if_neg h, show (4 * m + j) / 4 = m by omega, show (4 * m + j) % 4 = j by omega]

private lemma gg_four (m j : ℕ) (hj : j < 4) : gg (4 * m + j) = 3 * gg m + bb (letter m) j := by
  by_cases h : 4 * m + j = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
    rw [gg, letter]; simp [bb]
  · rw [gg, if_neg h, show (4 * m + j) / 4 = m by omega, show (4 * m + j) % 4 = j by omega]

private lemma letter_lt (n : ℕ) : letter n < 6 := by
  have hh_lt : ∀ a < 6, ∀ x < 4, hh a x < 6 := by decide
  induction n using Nat.strong_induction_on with | _ n ih =>
    obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 4 ∧ n = 4 * m + j := ⟨n / 4, n % 4, by omega, by omega⟩
    rw [letter_four m j hj]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [show letter 0 = 5 by rw [letter]; rfl]; exact hh_lt 5 (by decide) j hj
    · exact hh_lt _ (ih m (by omega)) j hj

private def ff (n : ℕ) : ℤ := 21 * (gg n + 3 * n) + qq (letter n) - 10
private def ok4 (a x : ℕ) : Bool := match a with | 0 | 5 => x == 0 || x == 2 | 2 | 4 => x == 1 | _ => x == 3
private def g3 (x : ℕ) : ℤ := if x < 2 then 0 else 2

private lemma same_mod4_all :
    (List.range 6).all (fun a => (List.range 4).all fun x => (List.range 4).all fun y => (List.range 4).all fun z =>
      !(ok4 a x && ok4 a y && ok4 a z && decide ((x + z) % 4 = 2 * y % 4) && decide ((g3 x + g3 z) % 3 = 2 * g3 y % 3)) ||
      (x == y && y == z)) = true := by decide +kernel

private lemma same_parent_all :
    (List.range 6).all (fun a => (List.range 6).all fun b => (List.range 6).all fun c => (List.range 4).all fun x =>
      !(hh a x == hh b x && hh b x == hh c x) ||
      (List.range 4).all fun u => (List.range 4).all fun v => (List.range 4).all fun w =>
        !(ok4 a u && ok4 b v && ok4 c w && decide ((u + w) % 4 = 2 * v % 4) &&
          decide (((g3 u - 2 * g3 v + g3 w) * 3 + (bb a x - 2 * bb b x + bb c x)) % 9 = 0)) ||
        (a == b && b == c)) = true := by decide +kernel

theorem OMA.solution : type_of% @Green15.green_15_ap4 := by
  have qwr : ∀ a < 6, 0 ≤ qq a ∧ qq a ≤ 10 ∧ 0 ≤ ww a ∧ ww a ≤ 6 := by decide
  have gg_succ (n : ℕ) : gg (n + 1) - gg n = ww (letter n) - 3 := by
    have bstep : ∀ a < 6, ∀ x < 3, bb a (x + 1) - bb a x = ww (hh a x) - 3 := by decide
    have blast : ∀ a < 6, bb a 3 = 3 * ww a - 9 - ww (hh a 3) + 3 ∧ bb a 0 = 0 := by decide
    induction n using Nat.strong_induction_on with | _ n ih =>
      obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 4 ∧ n = 4 * m + j := ⟨n / 4, n % 4, by omega, by omega⟩
      have hl := letter_lt m
      rcases (show j < 3 ∨ j = 3 by omega) with h3 | rfl
      · rw [show 4 * m + j + 1 = 4 * m + (j + 1) by omega, gg_four m (j + 1) (by omega),
          gg_four m j hj, letter_four m j hj]; linarith [bstep (letter m) hl j h3]
      · rw [show 4 * m + 3 + 1 = 4 * (m + 1) + 0 by omega, gg_four (m + 1) 0 (by decide),
          gg_four m 3 (by decide), letter_four m 3 (by decide)]
        have hm : gg (m + 1) - gg m = ww (letter m) - 3 := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · have h1 := gg_four 0 1 (by decide)
            rw [show gg 0 = 0 by rw [gg]; rfl, show letter 0 = 5 by rw [letter]; rfl] at h1 ⊢
            simp [bb, ww] at h1 ⊢; linarith
          · exact ih m (by omega)
        have := (blast (letter m) hl).1; have := (blast (letter (m + 1)) (letter_lt _)).2; linarith
  have hlip : LipschitzWith 136 ff := by
    have hstep (m d : ℕ) : |ff (m + d) - ff m| ≤ 136 * d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hs : |ff (m + d + 1) - ff (m + d)| ≤ 136 := by
          have := gg_succ (m + d); have := qwr _ (letter_lt (m + d + 1)); have := qwr _ (letter_lt (m + d))
          unfold ff; rw [abs_le]; push_cast; constructor <;> linarith
        rw [show m + (d + 1) = m + d + 1 by omega]; push_cast
        exact (by ring_nf : |ff (m + d + 1) - ff m| = |(ff (m + d + 1) - ff (m + d)) + (ff (m + d) - ff m)|).trans_le
          ((abs_add_le _ _).trans (by linarith))
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [Int.dist_eq, Nat.dist_eq, abs_sub_comm (ff x : ℝ), abs_sub_comm (x : ℝ)]
    have h1 : (|ff (x + d) - ff x| : ℝ) ≤ (136 * (d : ℤ) : ℤ) := by exact_mod_cast hstep x d
    have h2 : |((x + d : ℕ) : ℝ) - (x : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa [h2] using h1
  refine ⟨136, ff, hlip, fun t hts ⟨a, d, hcard, hteq⟩ => ?_⟩
  have g (n : ℕ) (hn : n < 4) : ∃ i : ℕ, ((i : ℤ), ff i) = a + n • d := hts (hteq ▸ ⟨n, by exact_mod_cast hn, rfl⟩)
  obtain ⟨i0, h0⟩ := g 0 (by decide); obtain ⟨i1, h1⟩ := g 1 (by decide); obtain ⟨i2, h2⟩ := g 2 (by decide)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, nsmul_eq_mul] at h0 h1 h2
  have h1' : i0 + i2 = 2 * i1 := by simp at h0 h1 h2; omega
  have h2' : ff i0 + ff i2 = 2 * ff i1 := by simp at h0 h1 h2; omega
  have hl : letter i0 = letter i1 ∧ letter i1 = letter i2 := by
    have := qwr _ (letter_lt i0); have := qwr _ (letter_lt i1); have := qwr _ (letter_lt i2)
    unfold ff at h2'
    exact (by decide : ∀ a < 6, ∀ b < 6, ∀ c < 6, qq a - 2 * qq b + qq c = 0 → a = b ∧ b = c)
      _ (letter_lt i0) _ (letter_lt i1) _ (letter_lt i2) (by omega)
  have hg : gg i0 + gg i2 = 2 * gg i1 := by unfold ff at h2'; rw [hl.1, hl.2] at h2'; omega
  have ok4_mem (n : ℕ) : ok4 (letter n) (n % 4) = true := by
    have h := letter_four (n / 4) (n % 4) (by omega); rw [show 4 * (n / 4) + n % 4 = n by omega] at h
    rw [h]; exact (by decide : ∀ a < 6, ∀ x < 4, ok4 (hh a x) x = true) _ (letter_lt _) _ (by omega)
  have gg_mod3 (n : ℕ) : gg n % 3 = g3 (n % 4) := by
    have h := gg_four (n / 4) (n % 4) (by omega); rw [show 4 * (n / 4) + n % 4 = n by omega] at h
    rw [h, Int.mul_add_emod_self_left]; exact (by decide : ∀ a < 6, ∀ x < 4, bb a x % 3 = g3 x) _ (letter_lt _) _ (by omega)
  have hdesc : ∀ s i j k, i + j + k = s → i + k = 2 * j → gg i + gg k = 2 * gg j →
      (letter i = letter j ∧ letter j = letter k) → i = j ∧ j = k := fun s => by
    induction s using Nat.strong_induction_on with | _ s ih =>
      intro i j k hs hij hgg hll
      have hxyz : i % 4 = j % 4 ∧ j % 4 = k % 4 := by
        have h := List.all_eq_true.1 same_mod4_all (letter i) (List.mem_range.2 (letter_lt i))
        simp only [List.all_eq_true, List.mem_range] at h
        have h := h (i % 4) (by omega) (j % 4) (by omega) (k % 4) (by omega)
        have hi := gg_mod3 i; have hj := gg_mod3 j; have hk := gg_mod3 k
        have h4 : (i % 4 + k % 4) % 4 = 2 * (j % 4) % 4 := by omega
        have h5 : (g3 (i % 4) + g3 (k % 4)) % 3 = 2 * g3 (j % 4) % 3 := by omega
        simp [ok4_mem i, hll.1 ▸ ok4_mem j, hll.1.trans hll.2 ▸ ok4_mem k, h4, h5] at h; exact h
      set x := i % 4; set i' := i / 4; set j' := j / 4; set k' := k / 4
      have hx : x < 4 := by omega
      have hi : i = 4 * i' + x := by omega
      have hj : j = 4 * j' + x := by omega
      have hk : k = 4 * k' + x := by omega
      rw [hi, hj, hk] at hll hgg
      rw [letter_four i' x hx, letter_four j' x hx, letter_four k' x hx] at hll
      rw [gg_four i' x hx, gg_four j' x hx, gg_four k' x hx] at hgg
      have hp : letter i' = letter j' ∧ letter j' = letter k' := by
        have h := List.all_eq_true.1 same_parent_all (letter i') (List.mem_range.2 (letter_lt i'))
        simp only [List.all_eq_true, List.mem_range] at h
        have h := h (letter j') (letter_lt j') (letter k') (letter_lt k') x hx
        simp only [hll.1, hll.2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          List.all_eq_true, List.mem_range] at h
        have h := h (i' % 4) (by omega) (j' % 4) (by omega) (k' % 4) (by omega)
        have := gg_mod3 i'; have := gg_mod3 j'; have := gg_mod3 k'
        have h6 : (i' % 4 + k' % 4) % 4 = 2 * (j' % 4) % 4 := by omega
        have h7 : ((g3 (i' % 4) - 2 * g3 (j' % 4) + g3 (k' % 4)) * 3 + (bb (letter i') x - 2 * bb (letter j') x + bb (letter k') x)) % 9 = 0 := by omega
        simp [ok4_mem i', ok4_mem j', ok4_mem k', h6, h7] at h; exact h
      have hg' : gg i' + gg k' = 2 * gg j' := by rw [hp.1, hp.2] at hgg; omega
      by_cases h0 : i' + j' + k' = 0
      · omega
      · obtain ⟨ha, hb⟩ := ih (i' + j' + k') (by omega) i' j' k' rfl (by omega) hg' hp; omega
  obtain ⟨hi01, _⟩ := hdesc (i0 + i1 + i2) i0 i1 i2 rfl h1' hg hl
  have hd : d = 0 := Prod.ext (by simp at h0 h1 h2 ⊢; omega) (by subst hi01; simp at h0 h1 ⊢; omega)
  have hle : ENat.card t ≤ 1 :=
    (Set.encard_le_encard (show t ⊆ {a} by rw [hteq]; rintro _ ⟨_, _, rfl⟩; simp [hd])).trans_eq (Set.encard_singleton a)
  rw [hcard] at hle; norm_num at hle

end
