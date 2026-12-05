import OMAStatements.S_arxiv_1909_04281

open OMA.S_arxiv_1909_04281

private theorem q1 {k R : ℕ} (r : Fin k → ℕ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (l : List (Fin k)) :
    l.length ≤ value r l ∧ value r l ≤ R * l.length := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    have ha := h a
    change l.length + 1 ≤ r a + value r l ∧ r a + value r l ≤ R * (l.length + 1)
    rw [Nat.mul_succ]
    omega

private theorem q2 {k : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (pos : ∀ i, 0 < r i) (i : Fin k)
    (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ)) (l : List (Fin k)) :
    weightedLength w l ≤ (w i / (r i : ℚ)) * (value r l : ℚ) := by
  induction l with
  | nil => simp [weightedLength, value]
  | cons a l ih =>
    have ha : w a ≤ (w i / (r i : ℚ)) * (r a : ℚ) :=
      (div_le_iff₀ (by exact_mod_cast pos a)).mp (best a)
    change w a + weightedLength w l ≤ (w i / (r i : ℚ)) * (↑(r a + value r l) : ℚ)
    rw [Nat.cast_add, mul_add]
    exact add_le_add ha ih

private theorem q3 {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : R ^ 2 < n) (i : Fin k)
    (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ))
    (l : List (Fin k)) (hl : value r l = n) :
    ∃ p : List (Fin k), value r p = n - r i ∧ weightedLength w l ≤ weightedLength w p + w i := by
  have z29 : r i ≤ l.length := by
    by_contra! hsmall
    have z25 := (q1 r h l).2
    have z30 := Nat.mul_le_mul_left R (show l.length ≤ R from (Nat.le_of_lt hsmall).trans (h i).2)
    rw [hl] at z25
    rw [pow_two] at hn
    omega
  let z2 (t : Fin (r i + 1)) : Fin (r i) :=
    ⟨value r (l.take t.val) % r i, Nat.mod_lt _ (h i).1⟩
  have z12 : ¬ Function.Injective z2 := by
    intro hi
    have hh := Fintype.card_le_of_injective z2 hi
    simp at hh
  have z8 : ∃ a b : Fin (r i + 1), a ≠ b ∧ z2 a = z2 b := by
    by_contra hh
    apply z12
    intro a b he
    by_contra hne
    exact hh ⟨a, b, hne, he⟩
  have z13 : ∃ a b : Fin (r i + 1), a < b ∧ z2 a = z2 b := by
    obtain ⟨a, b, hab, he⟩ := z8
    rcases lt_or_gt_of_ne hab with hh | hh
    · exact ⟨a, b, hh, he⟩
    · exact ⟨b, a, hh, he.symm⟩
  obtain ⟨a, b, hab, he⟩ := z13
  let z0 := l.take a.val
  let z1 := (l.take b.val).drop a.val
  let z3 := l.drop b.val
  have z19 : a.val < b.val := hab
  have z23 : b.val ≤ l.length := by have := b.isLt; omega
  have split : z0 ++ z1 = l.take b.val := by
    simpa [z0, z1, List.take_take, min_eq_left z19.le] using
      List.take_append_drop a.val (l.take b.val)
  have z10 : z0 ++ z1 ++ z3 = l := by
    rw [split]
    exact List.take_append_drop _ _
  have hm : value r (l.take b.val) ≡ value r z0 [MOD r i] :=
    congrArg Fin.val he.symm
  rw [← split] at hm
  change value r (z0 ++ z1) ≡ value r z0 [MOD r i] at hm
  have hs : value r (z0 ++ z1) = value r z0 + value r z1 := by simp [value]
  rw [hs, ← add_zero (value r z0)] at hm
  have z20 : r i ∣ value r z1 := by
    have z21 := (Nat.ModEq.refl (value r z0)).add_left_cancel hm
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using z21)
  obtain ⟨q, hq⟩ := z20
  have z17 : 0 < z1.length := by
    simp only [z1, List.length_drop, List.length_take, min_eq_left z23]
    omega
  have z27 : 0 < q := by
    have z15 := (q1 r h z1).1
    by_contra! hzero
    have : q = 0 := by omega
    rw [hq, this, Nat.mul_zero] at z15
    exact z17.not_ge z15
  let p := z0 ++ List.replicate (q - 1) i ++ z3
  have z26 : value r l = value r z0 + q * r i + value r z3 := by
    calc
      _ = value r (z0 ++ z1 ++ z3) := congrArg (value r) z10.symm
      _ = _ := by
        simp only [value, List.map_append, List.sum_append]
        change value r z0 + value r z1 + value r z3 = _
        rw [hq, Nat.mul_comm (r i) q]
        rfl
  have z9 : q - 1 + 1 = q := by omega
  have z22 : value r p = value r z0 + (q - 1) * r i + value r z3 := by
    simp [p, value, add_assoc]
  have z28 : (q - 1) * r i + r i = q * r i := by
    calc
      _ = (q - 1 + 1) * r i := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [z9]
  have z6 : weightedLength w l =
      weightedLength w z0 + weightedLength w z1 + weightedLength w z3 := by
    rw [← z10]
    simp [weightedLength, add_assoc]
  have z5 : weightedLength w p =
      weightedLength w z0 + ((q - 1 : ℕ) : ℚ) * w i + weightedLength w z3 := by
    simp [p, weightedLength, nsmul_eq_mul, add_assoc]
  have z18 : weightedLength w z1 ≤ (q : ℚ) * w i := by
    have hh := q2 r w (fun j => (h j).1) i best z1
    rw [hq, Nat.cast_mul] at hh
    have hr : (r i : ℚ) ≠ 0 := by exact_mod_cast (h i).1.ne'
    have z24 : (w i / (r i : ℚ)) * ((r i : ℚ) * q) = q * w i := by field_simp
    simpa [z24] using hh
  have z16 : ((q - 1 : ℕ) : ℚ) + 1 = q := by exact_mod_cast z9
  have z11 : ((q - 1 : ℕ) : ℚ) * w i + w i = (q : ℚ) * w i := by
    calc
      _ = (((q - 1 : ℕ) : ℚ) + 1) * w i := by ring
      _ = _ := by rw [z16]
  exact ⟨p, by omega, by rw [z6, z5]; linarith only [z18, z11]⟩

private theorem q4 {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : (weights r w n).Nonempty) :
    ∃ a, IsGreatest (weights r w n) a := by
  classical
  let z7 := (Finset.range (n + 1)).biUnion (fun j =>
    (Finset.univ : Finset (Fin j → Fin k)).image List.ofFn)
  let z14 := z7.filter (fun l => value r l = n)
  have z4 (l : List (Fin k)) : l ∈ z14 ↔ value r l = n := by
    constructor
    · exact fun hl => (Finset.mem_filter.mp hl).2
    · intro hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨l.length, ?_, ?_⟩, hl⟩
      · have z31 := (q1 r h l).1
        rw [Finset.mem_range]
        omega
      · exact Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get _⟩
  obtain ⟨a, l, hl, _⟩ := hn
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image z14 (weightedLength w) ⟨l, (z4 l).mpr hl⟩
  refine ⟨weightedLength w p, ⟨p, (z4 p).mp hp, rfl⟩, ?_⟩
  rintro z ⟨q, hq, rfl⟩
  exact hmax q ((z4 q).mpr hq)

private theorem q5 {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : R ^ 2 < n) (mem : (weights r w n).Nonempty)
    (i : Fin k) (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ)) :
    ∃ M, IsGreatest (weights r w (n - r i)) M ∧ IsGreatest (weights r w n) (M + w i) := by
  obtain ⟨_, l, hl, _⟩ := mem
  obtain ⟨p, hp, _⟩ := q3 r w h hn i best l hl
  obtain ⟨M, hM⟩ := q4 r w h ⟨weightedLength w p, p, hp, rfl⟩
  have hi : r i ≤ n := by
    have hR : R ≤ R ^ 2 := by cases R <;> nlinarith
    exact (h i).2.trans (hR.trans hn.le)
  obtain ⟨q, hq, hqw⟩ := hM.1
  refine ⟨M, hM, ⟨i :: q, ?_, ?_⟩, ?_⟩
  · change r i + value r q = n
    omega
  · change w i + weightedLength w q = M + w i
    rw [hqw, add_comm]
  · rintro z ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := q3 r w h hn i best s hs
    exact hst.trans (add_le_add (hM.2 ⟨t, ht, rfl⟩) le_rfl)

private theorem q6 {k : ℕ} (w : Fin k → ℚ) (l : List (Fin k)) :
    weightedLength (fun j => -w j) l = -weightedLength w l := by
  induction l with
  | nil => simp [weightedLength]
  | cons a l ih =>
    change -w a + weightedLength (fun j => -w j) l = -(w a + weightedLength w l)
    rw [ih, neg_add]

private theorem q7 {k n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    {m : ℚ} (hm : IsGreatest (weights r (fun j => -w j) n) m) :
    IsLeast (weights r w n) (-m) := by
  obtain ⟨l, hl, hwl⟩ := hm.1
  rw [q6] at hwl
  refine ⟨⟨l, hl, by linarith⟩, ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hz := hm.2 (show -weightedLength w p ∈ weights r (fun j => -w j) n from
    ⟨p, hp, q6 w p⟩)
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_04281.main := by
  intro k R n r w h hn mem
  refine ⟨fun i z0 => q5 r w h hn mem i z0, ?_⟩
  intro i z0
  let z1 (j : Fin k) := -w j
  obtain ⟨_, p, hp, _⟩ := mem
  obtain ⟨M, hM, hMn⟩ := q5 r z1 h hn
    ⟨weightedLength z1 p, p, hp, rfl⟩ i (fun j => by
      change -w j / (r j : ℚ) ≤ -w i / (r i : ℚ)
      simpa only [neg_div] using neg_le_neg (z0 j))
  refine ⟨-M, q7 r w hM, ?_⟩
  have hh := q7 r w hMn
  change IsLeast (weights r w n) (-(M + -w i)) at hh
  convert hh using 1 <;> ring
