import OMAStatements.S_mo_125849

namespace OMA.P_mo_125849

open OMA.S_mo_125849

/-! ## 1. Constructive Rational Arithmetic & Finite Sum / Product Toolbox -/

private theorem rat_le_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := rat_le_add_le ha hb
  rw [Rat.zero_add] at h
  exact h

private theorem rat_ne_zero_of_pos {a : Rat} (ha : 0 < a) : a ≠ 0 := by
  intro h; subst h; exact (Rat.not_lt.mpr (Rat.le_refl)) ha

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [← Rat.not_le] at h1 ⊢
  intro hca
  exact h1 (Rat.le_trans h2 hca)

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  rw [Rat.sub_eq_add_neg, ← Rat.add_neg_cancel b]
  exact Rat.add_le_add_right.mpr h

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

private theorem rat_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  rw [← Rat.not_le] at h ⊢
  intro hle
  apply h
  have h1 := Rat.add_le_add_right (c := b).mpr hle
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hna : 0 ≤ -a := by
      have h1 := rat_sub_nonneg h
      rw [Rat.sub_eq_add_neg, Rat.zero_add] at h1
      exact h1
    have hmul : (-a) * (-a) = a * a := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hmul]
    exact Rat.mul_nonneg hna hna

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  by_cases hb0 : b = 0
  · subst hb0; rw [Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
  · have hbp : 0 < b := by
      rw [← Rat.not_le]
      intro hle
      exact hb0 (Rat.le_antisymm hle hb)
    exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hbp))

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  have hci : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel c hne, Rat.mul_one] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hci)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

private theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := rat_ne_zero_of_pos hc
  have hci : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel c hne, Rat.mul_one] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hci)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at h1
    exact h1

private theorem rat_mul_le_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem rat_two_pos : (0 : Rat) < 2 := by
  have h : (0 : Rat) < ((2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  exact h

private theorem rat_half_pos : (0 : Rat) < (1 / 2 : Rat) :=
  rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1)) rat_two_pos

private theorem rat_half_nonneg : (0 : Rat) ≤ (1 / 2 : Rat) :=
  Rat.le_of_lt rat_half_pos

private theorem rat_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b (c + d), ← Rat.add_assoc b c d, Rat.add_comm b c,
      Rat.add_assoc c b d, ← Rat.add_assoc a c (b + d)]

private theorem rat_mul4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b (c * d), ← Rat.mul_assoc b c d, Rat.mul_comm b c,
      Rat.mul_assoc c b d, ← Rat.mul_assoc a c (b * d)]

private theorem rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_sq_sub_expand (a b : Rat) : (a - b) * (a - b) = a * a - 2 * b * a + b * b := by
  have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.mul_comm a b,
      ← h11, Rat.add_mul, Rat.one_mul, Rat.add_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.add_comm (-(b * a)) (b * b),
      rat_add4 (a * a) (-(b * a)) (b * b) (-(b * a)),
      Rat.add_assoc (a * a) (b * b), Rat.add_comm (b * b), ← Rat.add_assoc (a * a)]

private theorem rat_sq_sub_minus_sum_sq (u v : Rat) :
    (u - v) * (u - v) - (u * u + v * v) = -(2 * (u * v)) := by
  have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.mul_comm v u, ← h11, Rat.add_mul, Rat.one_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_add,
      Rat.add_comm (-(u * v)) (v * v), rat_add4 (u * u) (-(u * v)) (v * v) (-(u * v)),
      Rat.add_comm (u * u + v * v), Rat.add_assoc,
      rat_add4 (u * u) (v * v) (-(u * u)) (-(v * v)),
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]

private theorem rat_half_add_half : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 := by
  rw [Rat.div_def, Rat.one_mul]
  have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
  have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos rat_two_pos
  have h1 : (2⁻¹ : Rat) + 2⁻¹ = 2 * 2⁻¹ := by
    rw [← h11, Rat.add_mul, Rat.one_mul]
  rw [h1, Rat.mul_inv_cancel 2 h2ne]

private theorem rat_two_mul_half : (2 : Rat) * (1 / 2 : Rat) = 1 := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.mul_inv_cancel 2 (rat_ne_zero_of_pos rat_two_pos)

/-! ### Finite Sum Lemmas -/

private theorem finSumRat_congr {N : Nat} {f g : Fin N → Rat} (h : ∀ i, f i = g i) :
    finSumRat N f = finSumRat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [finSumRat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSumRat_zero (N : Nat) : finSumRat N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [finSumRat, ih, Rat.add_zero]

private theorem finSumRat_add {N : Nat} (f g : Fin N → Rat) :
    finSumRat N (fun i => f i + g i) = finSumRat N f + finSumRat N g := by
  induction N with
  | zero => simp only [finSumRat, Rat.add_zero]
  | succ n ih =>
    simp only [finSumRat, ih]
    exact rat_add4 _ _ _ _

private theorem finSumRat_neg {N : Nat} (f : Fin N → Rat) :
    finSumRat N (fun i => -f i) = -finSumRat N f := by
  induction N with
  | zero => simp only [finSumRat, Rat.neg_zero]
  | succ n ih =>
    simp only [finSumRat, ih]
    rw [Rat.neg_add]

private theorem finSumRat_sub {N : Nat} (f g : Fin N → Rat) :
    finSumRat N (fun i => f i - g i) = finSumRat N f - finSumRat N g := by
  have h1 : finSumRat N (fun i => f i - g i) = finSumRat N (fun i => f i + -g i) :=
    finSumRat_congr (fun i => Rat.sub_eq_add_neg _ _)
  rw [h1, finSumRat_add, finSumRat_neg, ← Rat.sub_eq_add_neg]

private theorem finSumRat_mul_left {N : Nat} (c : Rat) (f : Fin N → Rat) :
    finSumRat N (fun i => c * f i) = c * finSumRat N f := by
  induction N with
  | zero => simp only [finSumRat, Rat.mul_zero]
  | succ n ih => simp only [finSumRat, ih, Rat.mul_add]

private theorem finSumRat_mul_right {N : Nat} (f : Fin N → Rat) (c : Rat) :
    finSumRat N (fun i => f i * c) = finSumRat N f * c := by
  induction N with
  | zero => simp only [finSumRat, Rat.zero_mul]
  | succ n ih => simp only [finSumRat, ih, Rat.add_mul]

private theorem finSumRat_le {N : Nat} {f g : Fin N → Rat} (h : ∀ i, f i ≤ g i) :
    finSumRat N f ≤ finSumRat N g := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [finSumRat]
    exact rat_le_add_le (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

private theorem finSumRat_nonneg {N : Nat} {f : Fin N → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumRat N f := by
  rw [← finSumRat_zero N]
  exact finSumRat_le h

private theorem finSumRat_swap {M N : Nat} (f : Fin M → Fin N → Rat) :
    finSumRat M (fun i => finSumRat N (fun j => f i j)) =
      finSumRat N (fun j => finSumRat M (fun i => f i j)) := by
  induction M with
  | zero => simp only [finSumRat, finSumRat_zero]
  | succ m ih =>
    simp only [finSumRat]
    rw [ih, ← finSumRat_add]

private theorem finSumRat_single_le {N : Nat} {f : Fin N → Rat}
    (hnn : ∀ i, 0 ≤ f i) (i₀ : Fin N) : f i₀ ≤ finSumRat N f := by
  induction N with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSumRat]
    by_cases hlast : i₀.val = n
    · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [heq]
      have h0 : 0 ≤ finSumRat n (fun i => f i.castSucc) := finSumRat_nonneg (fun i => hnn i.castSucc)
      have h1 := Rat.add_le_add_right (c := f ⟨n, Nat.lt_succ_self n⟩).mpr h0
      rw [Rat.zero_add] at h1
      exact h1
    · have hlt : i₀.val < n := by have := i₀.isLt; omega
      have hrec := ih (fun i => hnn i.castSucc) ⟨i₀.val, hlt⟩
      have heq : (⟨i₀.val, hlt⟩ : Fin n).castSucc = i₀ := Fin.ext rfl
      rw [heq] at hrec
      have h1 := rat_le_add_le hrec (hnn ⟨n, Nat.lt_succ_self n⟩)
      rw [Rat.add_zero] at h1
      exact h1

private theorem finSumRat_ite_eq {N : Nat} (i₀ : Fin N) (v : Rat) :
    finSumRat N (fun i => if i = i₀ then v else 0) = v := by
  induction N with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSumRat]
    by_cases hlast : i₀.val = n
    · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst heq
      have hz : finSumRat n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        trans (finSumRat n (fun _ => 0))
        · apply finSumRat_congr
          intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc] at hv
            have := i.isLt; omega
          rw [if_neg hne]
        · exact finSumRat_zero n
      rw [hz, if_pos rfl, Rat.zero_add]
    · have hlt : i₀.val < n := by have := i₀.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i₀ := fun h =>
        hlast (congrArg Fin.val h).symm
      rw [if_neg hne_last, Rat.add_zero]
      have hcong : finSumRat n (fun i : Fin n => if i.castSucc = i₀ then v else 0) =
          finSumRat n (fun i : Fin n => if i = ⟨i₀.val, hlt⟩ then v else 0) := by
        apply finSumRat_congr
        intro i
        by_cases h : i = ⟨i₀.val, hlt⟩
        · have h' : i.castSucc = i₀ := Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
          rw [if_pos h, if_pos h']
        · have h' : i.castSucc ≠ i₀ := fun heq => h (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val heq))
          rw [if_neg h, if_neg h']
      rw [hcong, ih ⟨i₀.val, hlt⟩]

private theorem finSumRat_const (N : Nat) (c : Rat) :
    finSumRat N (fun _ => c) = (N : Rat) * c := by
  induction N with
  | zero => change (0 : Rat) = (0 : Rat) * c; rw [Rat.zero_mul]
  | succ n ih =>
    simp only [finSumRat, ih]
    have hsucc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := Rat.natCast_add n 1
    rw [hsucc, Rat.add_mul, Rat.one_mul]

private theorem finSumRat_split_bool {N : Nat} (S : Fin N → Bool) (f : Fin N → Rat) :
    finSumRat N (fun x => if S x then f x else 0) +
      finSumRat N (fun x => if !S x then f x else 0) = finSumRat N f := by
  rw [← finSumRat_add]
  apply finSumRat_congr
  intro x
  cases S x with
  | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Rat.add_zero]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Rat.zero_add]

private theorem setMeasure_nonneg {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) :
    0 ≤ setMeasure C S :=
  finSumRat_nonneg (fun x => by cases S x <;> [exact Rat.le_refl; exact C.pi_nonneg x])

private theorem ergodicFlow_nonneg {N : Nat} (C : ReversibleChain N) (x y : Fin N) :
    0 ≤ ergodicFlow C x y :=
  Rat.mul_nonneg (C.pi_nonneg x) (C.K_nonneg x y)

private theorem cutFlow_nonneg {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) :
    0 ≤ cutFlow C S :=
  finSumRat_nonneg (fun x => by
    cases S x with
    | false => exact Rat.le_refl
    | true =>
      exact finSumRat_nonneg (fun y => by
        cases S y with
        | true => exact Rat.le_refl
        | false => exact ergodicFlow_nonneg C x y))

private theorem setMeasure_compl {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) :
    setMeasure C (fun x => !S x) = 1 - setMeasure C S := by
  have h := finSumRat_split_bool S C.pi
  rw [C.pi_sum] at h
  have h1 : setMeasure C S + setMeasure C (fun x => !S x) = 1 := h
  rw [← h1, Rat.sub_eq_add_neg, Rat.add_comm (setMeasure C S), Rat.add_assoc,
      Rat.add_neg_cancel, Rat.add_zero]

private theorem ergodicFlow_row_sum {N : Nat} (C : ReversibleChain N) (x : Fin N) :
    finSumRat N (fun y => ergodicFlow C x y) = C.pi x := by
  unfold ergodicFlow
  rw [finSumRat_mul_left, C.K_row_sum, Rat.mul_one]

private theorem ergodicFlow_col_sum {N : Nat} (C : ReversibleChain N) (y : Fin N) :
    finSumRat N (fun x => ergodicFlow C x y) = C.pi y := by
  have h : finSumRat N (fun x => ergodicFlow C x y) =
      finSumRat N (fun x => ergodicFlow C y x) :=
    finSumRat_congr (fun x => C.reversible x y)
  rw [h, ergodicFlow_row_sum]

/-! ## 2. Part 1: Jerrum–Sinclair Canonical-Paths Cheeger Lower Bound -/

private theorem path_crosses_cut {N : Nat} {C : ReversibleChain N} {S : Fin N → Bool}
    {x y : Fin N} {p : List (Fin N)}
    (hp : IsChainPath C x y p) (hx : S x = true) (hy : S y = false) :
    ∃ u v : Fin N, S u = true ∧ S v = false ∧ 0 < ergodicFlow C u v ∧ edgeInPath u v p = true := by
  induction p generalizing x with
  | nil => exact False.elim hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hp
      rw [hx] at hy; exact Bool.noConfusion hy
    | cons b rest' =>
      obtain ⟨rfl, hpos, hrest⟩ := hp
      cases hb : S b with
      | false =>
        refine ⟨a, b, hx, hb, hpos, ?_⟩
        simp only [edgeInPath, decide_true, Bool.and_self, Bool.true_or]
      | true =>
        obtain ⟨u, v, hu, hv, hflow, hin⟩ := ih hrest hb
        refine ⟨u, v, hu, hv, hflow, ?_⟩
        simp only [edgeInPath, hin, Bool.or_true]

private theorem edgeInPath_implies_pos_flow {N : Nat} {C : ReversibleChain N}
    {x y u v : Fin N} {p : List (Fin N)}
    (hp : IsChainPath C x y p) (hin : edgeInPath u v p = true) :
    0 < ergodicFlow C u v := by
  induction p generalizing x with
  | nil => exact False.elim hp
  | cons a rest ih =>
    cases rest with
    | nil => simp only [edgeInPath] at hin; exact Bool.noConfusion hin
    | cons b rest' =>
      obtain ⟨rfl, hpos, hrest⟩ := hp
      simp only [edgeInPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
      cases hin with
      | inl heq =>
        obtain ⟨rfl, rfl⟩ := heq
        exact hpos
      | inr htail => exact ih hrest htail

private theorem part1_canonical_paths {N : Nat} (C : ReversibleChain N)
    (paths : Fin N → Fin N → List (Fin N)) (rho : Rat)
    (hcong : HasCongestionBound C paths rho)
    (S : Fin N → Bool) (hpos : 0 < setMeasure C S) (hle : setMeasure C S ≤ 1 / 2) :
    (1 : Rat) / (2 * rho) ≤ cheegerRatio C S := by
  obtain ⟨hrho_pos, hpaths, hbound⟩ := hcong
  -- Step 1: For every `x ∈ S, y ∉ S`, `pi x * pi y ≤ ∑_{u ∈ S, v ∉ S, (u,v) ∈ paths x y} pi x * pi y`
  have hpair : ∀ x y : Fin N, S x = true → S y = false →
      C.pi x * C.pi y ≤
        finSumRat N (fun u => if S u then
          finSumRat N (fun v => if !S v then
            if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
          else 0) else 0) := by
    intro x y hx hy
    obtain ⟨u₀, v₀, hu₀, hv₀, _, hin⟩ := path_crosses_cut (hpaths x y) hx hy
    have hnn_inner : ∀ u : Fin N, 0 ≤ (if S u then
        finSumRat N (fun v => if !S v then
          if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
        else 0) else 0) := by
      intro u
      cases S u with
      | false => exact Rat.le_refl
      | true =>
        apply finSumRat_nonneg
        intro v
        cases S v with
        | true => exact Rat.le_refl
        | false =>
          cases edgeInPath u v (paths x y) with
          | false => exact Rat.le_refl
          | true => exact Rat.mul_nonneg (C.pi_nonneg x) (C.pi_nonneg y)
    have hstep1 := finSumRat_single_le hnn_inner u₀
    simp only [hu₀, ↓reduceIte] at hstep1
    have hnn_v : ∀ v : Fin N, 0 ≤ (if !S v then
        if edgeInPath u₀ v (paths x y) then C.pi x * C.pi y else 0
      else 0) := by
      intro v
      cases S v with
      | true => exact Rat.le_refl
      | false =>
        cases edgeInPath u₀ v (paths x y) with
        | false => exact Rat.le_refl
        | true => exact Rat.mul_nonneg (C.pi_nonneg x) (C.pi_nonneg y)
    have hstep2 := finSumRat_single_le hnn_v v₀
    simp only [hv₀, Bool.not_false, hin, ↓reduceIte] at hstep2
    exact Rat.le_trans hstep2 hstep1
  -- Step 2: Sum over `x ∈ S, y ∉ S`
  have hsum_lhs : setMeasure C S * (1 - setMeasure C S) =
      finSumRat N (fun x => if S x then
        finSumRat N (fun y => if !S y then C.pi x * C.pi y else 0) else 0) := by
    rw [← setMeasure_compl]
    unfold setMeasure
    rw [← finSumRat_mul_right]
    apply finSumRat_congr
    intro x
    cases S x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
    | true =>
      simp only [↓reduceIte, ← finSumRat_mul_left]
      apply finSumRat_congr
      intro y
      by_cases hy : (!S y) = true
      · rw [if_pos hy, if_pos hy]
      · rw [if_neg hy, if_neg hy, Rat.mul_zero]
  have hsum_le : setMeasure C S * (1 - setMeasure C S) ≤
      finSumRat N (fun x => finSumRat N (fun y =>
        finSumRat N (fun u => if S u then
          finSumRat N (fun v => if !S v then
            if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
          else 0) else 0))) := by
    rw [hsum_lhs]
    apply finSumRat_le
    intro x
    cases hx : S x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply finSumRat_nonneg; intro y
      apply finSumRat_nonneg; intro u
      cases S u with
      | false => exact Rat.le_refl
      | true =>
        apply finSumRat_nonneg; intro v
        cases S v with
        | true => exact Rat.le_refl
        | false =>
          cases edgeInPath u v (paths x y) with
          | false => exact Rat.le_refl
          | true => exact Rat.mul_nonneg (C.pi_nonneg x) (C.pi_nonneg y)
    | true =>
      simp only [↓reduceIte]
      apply finSumRat_le
      intro y
      cases hy : S y with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply finSumRat_nonneg; intro u
        cases S u with
        | false => exact Rat.le_refl
        | true =>
          apply finSumRat_nonneg; intro v
          cases S v with
          | true => exact Rat.le_refl
          | false =>
            cases edgeInPath u v (paths x y) with
            | false => exact Rat.le_refl
            | true => exact Rat.mul_nonneg (C.pi_nonneg x) (C.pi_nonneg y)
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hpair x y hx hy
  -- Step 3: Swap sums `(x, y)` and `(u, v)`
  have hswap : finSumRat N (fun x => finSumRat N (fun y =>
        finSumRat N (fun u => if S u then
          finSumRat N (fun v => if !S v then
            if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
          else 0) else 0))) =
      finSumRat N (fun u => if S u then
        finSumRat N (fun v => if !S v then edgeLoad C paths u v else 0) else 0) := by
    -- Pull `u` out past `y`, then past `x`
    have h1 : finSumRat N (fun x => finSumRat N (fun y =>
          finSumRat N (fun u => if S u then
            finSumRat N (fun v => if !S v then
              if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
            else 0) else 0))) =
        finSumRat N (fun u => finSumRat N (fun x => finSumRat N (fun y =>
          if S u then
            finSumRat N (fun v => if !S v then
              if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
            else 0) else 0))) := by
      have hinner : ∀ x, finSumRat N (fun y => finSumRat N (fun u =>
            if S u then finSumRat N (fun v => if !S v then
              if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0 else 0) else 0)) =
          finSumRat N (fun u => finSumRat N (fun y =>
            if S u then finSumRat N (fun v => if !S v then
              if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0 else 0) else 0)) :=
        fun x => finSumRat_swap _
      rw [finSumRat_congr hinner, finSumRat_swap]
    rw [h1]
    apply finSumRat_congr
    intro u
    cases hu : S u with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, finSumRat_zero]
    | true =>
      simp only [↓reduceIte]
      have hinner2 : ∀ x, finSumRat N (fun y => finSumRat N (fun v =>
            if !S v then if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0 else 0)) =
          finSumRat N (fun v => finSumRat N (fun y =>
            if !S v then if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0 else 0)) :=
        fun x => finSumRat_swap _
      rw [finSumRat_congr hinner2, finSumRat_swap]
      apply finSumRat_congr
      intro v
      cases hv : S v with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, finSumRat_zero]
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rfl
  rw [hswap] at hsum_le
  -- Step 4: Bound `edgeLoad C paths u v ≤ rho * ergodicFlow C u v` for ALL `u, v`
  have hbound_all : ∀ u v : Fin N, edgeLoad C paths u v ≤ rho * ergodicFlow C u v := by
    intro u v
    by_cases hfl : 0 < ergodicFlow C u v
    · exact hbound u v hfl
    · have hzero : edgeLoad C paths u v = 0 := by
        unfold edgeLoad
        trans (finSumRat N (fun _ => 0))
        · apply finSumRat_congr; intro x
          trans (finSumRat N (fun _ => 0))
          · apply finSumRat_congr; intro y
            cases hin : edgeInPath u v (paths x y) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]
            | true =>
              exact False.elim (hfl (edgeInPath_implies_pos_flow (hpaths x y) hin))
          · exact finSumRat_zero N
        · exact finSumRat_zero N
      rw [hzero]
      exact Rat.mul_nonneg (Rat.le_of_lt hrho_pos) (ergodicFlow_nonneg C u v)
  have hcut_le : finSumRat N (fun u => if S u then
        finSumRat N (fun v => if !S v then edgeLoad C paths u v else 0) else 0) ≤
      rho * cutFlow C S := by
    unfold cutFlow
    rw [← finSumRat_mul_left]
    apply finSumRat_le; intro u
    cases S u with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl
    | true =>
      simp only [↓reduceIte, ← finSumRat_mul_left]
      apply finSumRat_le; intro v
      cases S v with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl
      | false => simp only [Bool.not_false, ↓reduceIte]; exact hbound_all u v
  have hmain : setMeasure C S * (1 - setMeasure C S) ≤ rho * cutFlow C S :=
    Rat.le_trans hsum_le hcut_le
  -- Step 5: `1 - setMeasure C S ≥ 1 / 2`, so `setMeasure C S ≤ 2 * rho * cutFlow C S`
  have hcompl_ge : (1 / 2 : Rat) ≤ 1 - setMeasure C S := by
    have h1 := rat_sub_nonneg hle
    have h2 : (1 / 2 : Rat) + (1 / 2 - setMeasure C S) = 1 - setMeasure C S := by
      rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, rat_half_add_half, ← Rat.sub_eq_add_neg]
    rw [← h2]
    have h3 := Rat.add_le_add_left (c := (1 / 2 : Rat)).mpr h1
    rw [Rat.add_zero] at h3
    exact h3
  have hhalf_le : setMeasure C S * (1 / 2 : Rat) ≤ rho * cutFlow C S :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcompl_ge (Rat.le_of_lt hpos)) hmain
  -- Multiply by `2`: `setMeasure C S ≤ (2 * rho) * cutFlow C S`
  have h2_le : setMeasure C S ≤ (2 * rho) * cutFlow C S := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hhalf_le (Rat.le_of_lt rat_two_pos)
    have hlhs : (2 : Rat) * (setMeasure C S * (1 / 2 : Rat)) = setMeasure C S := by
      rw [Rat.mul_comm (setMeasure C S), ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul]
    rw [hlhs, ← Rat.mul_assoc] at h1
    exact h1
  -- Divide by `(2 * rho) * setMeasure C S > 0`
  have h2rho_pos : 0 < 2 * rho := Rat.mul_pos rat_two_pos hrho_pos
  unfold cheegerRatio
  rw [rat_le_div_iff hpos]
  have hgoal : (1 : Rat) / (2 * rho) * setMeasure C S ≤ cutFlow C S := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_comm]
    rw [← Rat.div_def, rat_div_le_iff h2rho_pos, Rat.mul_comm (cutFlow C S)]
    exact h2_le
  exact hgoal

/-! ## 3. Part 2: Exact Two-Sided Discrete Cheeger Inequality -/

private theorem part2_upper {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool)
    (hpos : 0 < setMeasure C S) (hle : setMeasure C S ≤ 1 / 2) :
    let indS : Fin N → Rat := fun x => if S x then 1 else 0
    0 < variance C indS ∧
    dirichletForm C indS ≤ 2 * cheegerRatio C S * variance C indS := by
  intro indS
  have hmean : mean C indS = setMeasure C S := by
    unfold mean setMeasure indS
    apply finSumRat_congr
    intro x
    cases S x with
    | true => simp only [↓reduceIte, Rat.mul_one]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
  have hvar : variance C indS = setMeasure C S * (1 - setMeasure C S) := by
    unfold variance
    rw [hmean]
    let a := setMeasure C S
    have hsplit := finSumRat_split_bool S (fun x => C.pi x * (indS x - a) * (indS x - a))
    rw [← hsplit]
    have h1 : finSumRat N (fun x => if S x then C.pi x * (indS x - a) * (indS x - a) else 0) =
        a * (1 - a) * (1 - a) := by
      have hc : finSumRat N (fun x => if S x then C.pi x * (indS x - a) * (indS x - a) else 0) =
          finSumRat N (fun x => (if S x then C.pi x else 0) * ((1 - a) * (1 - a))) := by
        apply finSumRat_congr; intro x
        cases hx : S x with
        | true => simp only [indS, hx, ↓reduceIte, Rat.mul_assoc]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
      rw [hc, finSumRat_mul_right, ← Rat.mul_assoc]; rfl
    have h2 : finSumRat N (fun x => if !S x then C.pi x * (indS x - a) * (indS x - a) else 0) =
        (1 - a) * a * a := by
      have hc : finSumRat N (fun x => if !S x then C.pi x * (indS x - a) * (indS x - a) else 0) =
          finSumRat N (fun x => (if !S x then C.pi x else 0) * (a * a)) := by
        apply finSumRat_congr; intro x
        cases hx : S x with
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
        | false =>
          simp only [indS, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have h0 : (0 : Rat) - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
          rw [h0, Rat.mul_assoc (C.pi x), rat_neg_mul_neg]
      rw [hc, finSumRat_mul_right]
      have hsc : finSumRat N (fun x => if !S x then C.pi x else 0) = 1 - a := setMeasure_compl C S
      rw [hsc, ← Rat.mul_assoc]
    rw [h1, h2]
    have hcomb : a * (1 - a) * (1 - a) + (1 - a) * a * a = a * (1 - a) * ((1 - a) + a) := by
      rw [Rat.mul_comm (1 - a) a, Rat.mul_add]
    have h1a : (1 - a) + a = 1 := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [hcomb, h1a, Rat.mul_one]
  have hdir : dirichletForm C indS = cutFlow C S := by
    unfold dirichletForm
    -- Split outer sum by `S x`, inner sum by `S y`
    have hsum : finSumRat N (fun x => finSumRat N (fun y =>
          ergodicFlow C x y * (indS x - indS y) * (indS x - indS y))) =
        cutFlow C S + cutFlow C S := by
      rw [← finSumRat_split_bool S]
      have hfirst : finSumRat N (fun x => if S x then
            finSumRat N (fun y => ergodicFlow C x y * (indS x - indS y) * (indS x - indS y)) else 0) =
          cutFlow C S := by
        unfold cutFlow
        apply finSumRat_congr; intro x
        cases hx : S x with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          apply finSumRat_congr; intro y
          cases hy : S y with
          | true =>
            simp only [indS, hx, hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h11 : (1 : Rat) - 1 = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
            rw [h11, Rat.mul_zero]
          | false =>
            simp only [indS, hx, hy, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            have h10 : (1 : Rat) - 0 = 1 := by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
            rw [h10, Rat.mul_one, Rat.mul_one]
      have hsecond : finSumRat N (fun x => if !S x then
            finSumRat N (fun y => ergodicFlow C x y * (indS x - indS y) * (indS x - indS y)) else 0) =
          cutFlow C S := by
        have hstep : finSumRat N (fun x => if !S x then
              finSumRat N (fun y => ergodicFlow C x y * (indS x - indS y) * (indS x - indS y)) else 0) =
            finSumRat N (fun x => finSumRat N (fun y =>
              if !S x then if S y then ergodicFlow C y x else 0 else 0)) := by
          apply finSumRat_congr; intro x
          cases hx : S x with
          | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, finSumRat_zero]
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            apply finSumRat_congr; intro y
            cases hy : S y with
            | false =>
              simp only [indS, hx, hy, Bool.false_eq_true, ↓reduceIte]
              have h00 : (0 : Rat) - 0 = 0 := by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
              rw [h00, Rat.mul_zero]
            | true =>
              simp only [indS, hx, hy, Bool.false_eq_true, ↓reduceIte]
              have h01 : (0 : Rat) - 1 = -1 := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
              rw [h01, Rat.mul_assoc (ergodicFlow C x y), rat_neg_mul_neg, Rat.mul_one, Rat.mul_one]
              exact C.reversible x y
        rw [hstep, finSumRat_swap]
        unfold cutFlow
        apply finSumRat_congr; intro y
        cases hy : S y with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          trans (finSumRat N (fun _ => 0))
          · apply finSumRat_congr; intro x
            by_cases hx : (!S x) = true
            · rw [if_pos hx]
            · rw [if_neg hx]
          · exact finSumRat_zero N
        | true =>
          simp only [↓reduceIte]
      rw [hfirst, hsecond]
    rw [hsum, Rat.mul_add, ← Rat.add_mul, rat_half_add_half, Rat.one_mul]
  have hcompl_ge : (1 / 2 : Rat) ≤ 1 - setMeasure C S := by
    have h1 := rat_sub_nonneg hle
    have h2 : (1 / 2 : Rat) + (1 / 2 - setMeasure C S) = 1 - setMeasure C S := by
      rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, rat_half_add_half, ← Rat.sub_eq_add_neg]
    rw [← h2]
    have h3 := Rat.add_le_add_left (c := (1 / 2 : Rat)).mpr h1
    rw [Rat.add_zero] at h3
    exact h3
  have hcompl_pos : 0 < 1 - setMeasure C S := rat_lt_of_lt_of_le rat_half_pos hcompl_ge
  refine ⟨?_, ?_⟩
  · rw [hvar]; exact Rat.mul_pos hpos hcompl_pos
  · rw [hdir, hvar]
    unfold cheegerRatio
    have hphi_nn : 0 ≤ cutFlow C S / setMeasure C S :=
      rat_div_nonneg (cutFlow_nonneg C S) (Rat.le_of_lt hpos)
    have hmul_eq : cutFlow C S = (cutFlow C S / setMeasure C S) * setMeasure C S :=
      (rat_div_mul_cancel (rat_ne_zero_of_pos hpos)).symm
    have h2c : (1 : Rat) ≤ 2 * (1 - setMeasure C S) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hcompl_ge (Rat.le_of_lt rat_two_pos)
      rw [rat_two_mul_half] at h1
      exact h1
    have hprod_nn : 0 ≤ (cutFlow C S / setMeasure C S) * setMeasure C S :=
      Rat.mul_nonneg hphi_nn (Rat.le_of_lt hpos)
    have hstep := Rat.mul_le_mul_of_nonneg_left h2c hprod_nn
    rw [Rat.mul_one] at hstep
    have hrearr : (cutFlow C S / setMeasure C S) * setMeasure C S * (2 * (1 - setMeasure C S)) =
        2 * (cutFlow C S / setMeasure C S) * (setMeasure C S * (1 - setMeasure C S)) := by
      rw [rat_mul4 (cutFlow C S / setMeasure C S) (setMeasure C S) 2 (1 - setMeasure C S),
          Rat.mul_comm (cutFlow C S / setMeasure C S) 2]
    calc cutFlow C S
        = (cutFlow C S / setMeasure C S) * setMeasure C S := hmul_eq
      _ ≤ (cutFlow C S / setMeasure C S) * setMeasure C S * (2 * (1 - setMeasure C S)) := hstep
      _ = 2 * (cutFlow C S / setMeasure C S) * (setMeasure C S * (1 - setMeasure C S)) := hrearr

/-! ### Part 2(b): Lawler–Sokal / Sinclair–Jerrum Cheeger Lower Bound (Pure Rational) -/

/-- Weighted Cauchy–Schwarz over `Fin N × Fin N`:
$(\sum w a b)^2 \le (\sum w a^2)(\sum w b^2)$ for $w \ge 0$. -/
private theorem cauchy_schwarz_fin2 {N : Nat} (w a b : Fin N → Fin N → Rat)
    (hw : ∀ x y, 0 ≤ w x y) :
    let sab := finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * b x y))
    let saa := finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y))
    let sbb := finSumRat N (fun x => finSumRat N (fun y => w x y * b x y * b x y))
    sab * sab ≤ saa * sbb := by
  intro sab saa sbb
  -- `0 ≤ ∑_{x,y} ∑_{x',y'} w(x,y) w(x',y') (a(x,y) b(x',y') - a(x',y') b(x,y))^2 = 2 (saa * sbb - sab * sab)`
  let term : Fin N → Fin N → Fin N → Fin N → Rat := fun x y x' y' =>
    w x y * w x' y' * (a x y * b x' y' - a x' y' * b x y) * (a x y * b x' y' - a x' y' * b x y)
  have hnn : 0 ≤ finSumRat N (fun x => finSumRat N (fun y =>
      finSumRat N (fun x' => finSumRat N (fun y' => term x y x' y')))) := by
    apply finSumRat_nonneg; intro x
    apply finSumRat_nonneg; intro y
    apply finSumRat_nonneg; intro x'
    apply finSumRat_nonneg; intro y'
    dsimp only [term]
    rw [Rat.mul_assoc (w x y * w x' y')]
    exact Rat.mul_nonneg (Rat.mul_nonneg (hw x y) (hw x' y')) (rat_sq_nonneg _)
  have hexpand : ∀ x y x' y', term x y x' y' =
      (w x y * a x y * a x y) * (w x' y' * b x' y' * b x' y') +
      (w x y * b x y * b x y) * (w x' y' * a x' y' * a x' y') -
      2 * ((w x y * a x y * b x y) * (w x' y' * a x' y' * b x' y')) := by
    intro x y x' y'
    dsimp only [term]
    have hsq : ∀ u v : Rat, (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
      intro u v
      have h2 : (2 : Rat) * (u * v) = u * v + u * v := by
        have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
        rw [← h11, Rat.add_mul, Rat.one_mul]
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.mul_comm v u, h2]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.add_comm (-(u * v)) (v * v)]
      exact rat_add4 (u * u) (-(u * v)) (v * v) (-(u * v))
    rw [Rat.mul_assoc (w x y * w x' y'), hsq, rat_mul_sub, Rat.mul_add]
    have h1 : w x y * w x' y' * (a x y * b x' y' * (a x y * b x' y')) =
        w x y * a x y * a x y * (w x' y' * b x' y' * b x' y') := by
      rw [rat_mul4 (a x y) (b x' y') (a x y) (b x' y'), rat_mul4,
          ← Rat.mul_assoc (w x y), ← Rat.mul_assoc (w x' y')]
    have h2 : w x y * w x' y' * (a x' y' * b x y * (a x' y' * b x y)) =
        w x y * b x y * b x y * (w x' y' * a x' y' * a x' y') := by
      rw [Rat.mul_comm (a x' y') (b x y), rat_mul4 (b x y) (a x' y') (b x y) (a x' y'), rat_mul4,
          ← Rat.mul_assoc (w x y), ← Rat.mul_assoc (w x' y')]
    have h3 : w x y * w x' y' * (2 * (a x y * b x' y' * (a x' y' * b x y))) =
        2 * (w x y * a x y * b x y * (w x' y' * a x' y' * b x' y')) := by
      rw [Rat.mul_comm (a x' y') (b x y), rat_mul4 (a x y) (b x' y') (b x y) (a x' y'),
          Rat.mul_comm (b x' y') (a x' y'),
          ← Rat.mul_assoc (w x y * w x' y') 2, Rat.mul_comm (w x y * w x' y') 2, Rat.mul_assoc 2]
      congr 1
      rw [rat_mul4, ← Rat.mul_assoc (w x y), ← Rat.mul_assoc (w x' y')]
    rw [h1, h2, h3]
  have hsum_eq : finSumRat N (fun x => finSumRat N (fun y =>
      finSumRat N (fun x' => finSumRat N (fun y' => term x y x' y')))) =
      2 * (saa * sbb - sab * sab) := by
    have hfactor : ∀ (p q : Fin N → Fin N → Rat),
        finSumRat N (fun x => finSumRat N (fun y =>
          finSumRat N (fun x' => finSumRat N (fun y' => p x y * q x' y')))) =
        finSumRat N (fun x => finSumRat N (fun y => p x y)) *
        finSumRat N (fun x' => finSumRat N (fun y' => q x' y')) := by
      intro p q
      have h1 : ∀ x y, finSumRat N (fun x' => finSumRat N (fun y' => p x y * q x' y')) =
          p x y * finSumRat N (fun x' => finSumRat N (fun y' => q x' y')) := by
        intro x y
        rw [← finSumRat_mul_left]
        apply finSumRat_congr; intro x'
        rw [← finSumRat_mul_left]
      have h2 : ∀ x, finSumRat N (fun y => finSumRat N (fun x' => finSumRat N (fun y' => p x y * q x' y'))) =
          finSumRat N (fun y => p x y) * finSumRat N (fun x' => finSumRat N (fun y' => q x' y')) := by
        intro x
        rw [finSumRat_congr (h1 x), finSumRat_mul_right]
      rw [finSumRat_congr h2, finSumRat_mul_right]
    have hrewrite : finSumRat N (fun x => finSumRat N (fun y =>
        finSumRat N (fun x' => finSumRat N (fun y' => term x y x' y')))) =
        finSumRat N (fun x => finSumRat N (fun y =>
          finSumRat N (fun x' => finSumRat N (fun y' =>
            (w x y * a x y * a x y) * (w x' y' * b x' y' * b x' y'))))) +
        finSumRat N (fun x => finSumRat N (fun y =>
          finSumRat N (fun x' => finSumRat N (fun y' =>
            (w x y * b x y * b x y) * (w x' y' * a x' y' * a x' y'))))) -
        2 * finSumRat N (fun x => finSumRat N (fun y =>
          finSumRat N (fun x' => finSumRat N (fun y' =>
            (w x y * a x y * b x y) * (w x' y' * a x' y' * b x' y'))))) := by
      simp only [← finSumRat_mul_left, ← finSumRat_sub, ← finSumRat_add]
      apply finSumRat_congr; intro x
      apply finSumRat_congr; intro y
      apply finSumRat_congr; intro x'
      apply finSumRat_congr; intro y'
      exact hexpand x y x' y'
    rw [hrewrite, hfactor, hfactor, hfactor]
    change saa * sbb + sbb * saa - 2 * (sab * sab) = 2 * (saa * sbb - sab * sab)
    rw [Rat.mul_comm sbb saa]
    have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
    have h2ab : saa * sbb + saa * sbb = 2 * (saa * sbb) := by
      rw [← h11, Rat.add_mul, Rat.one_mul]
    rw [h2ab, rat_mul_sub]
  rw [hsum_eq] at hnn
  have hsub_nn : 0 ≤ saa * sbb - sab * sab := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hnn rat_half_nonneg
    rw [Rat.mul_zero, ← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) 2, rat_two_mul_half, Rat.one_mul] at h1
    exact h1
  exact rat_le_of_sub_nonneg hsub_nn

/-- Insert a rational into a strictly increasing deduplicated list. -/
private def insertUniqueRat (v : Rat) : List Rat → List Rat
  | [] => [v]
  | x :: xs =>
    if v < x then v :: x :: xs
    else if v = x then x :: xs
    else x :: insertUniqueRat v xs

private theorem mem_insertUniqueRat (v y : Rat) (xs : List Rat) :
    y ∈ insertUniqueRat v xs ↔ y = v ∨ y ∈ xs := by
  induction xs with
  | nil => simp only [insertUniqueRat, List.mem_singleton, List.not_mem_nil, or_false]
  | cons x xs ih =>
    simp only [insertUniqueRat]
    by_cases hlt : v < x
    · rw [if_pos hlt]; simp only [List.mem_cons]
    · rw [if_neg hlt]
      by_cases heq : v = x
      · subst heq; rw [if_pos rfl]
        simp only [List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
      · rw [if_neg heq]; simp only [List.mem_cons, ih]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2))),
               fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))⟩

private def IsStrictlySorted : List Rat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsStrictlySorted (b :: rest)

private theorem insertUniqueRat_sorted (v : Rat) (xs : List Rat) (hs : IsStrictlySorted xs) :
    IsStrictlySorted (insertUniqueRat v xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [insertUniqueRat]
    by_cases hlt : v < x
    · rw [if_pos hlt]; exact ⟨hlt, hs⟩
    · rw [if_neg hlt]
      by_cases heq : v = x
      · rw [if_pos heq]; exact hs
      · rw [if_neg heq]
        have hxlt : x < v := by
          have hle : x ≤ v := Rat.not_lt.mp hlt
          rw [← Rat.not_le]; intro hvx; exact heq (Rat.le_antisymm hvx hle)
        cases xs with
        | nil => exact ⟨hxlt, trivial⟩
        | cons y ys =>
          have ih' := ih hs.2
          simp only [insertUniqueRat] at ih' ⊢
          by_cases hvy : v < y
          · rw [if_pos hvy] at ih' ⊢
            exact ⟨hxlt, ih'⟩
          · rw [if_neg hvy] at ih' ⊢
            by_cases hve : v = y
            · rw [if_pos hve] at ih' ⊢; exact ⟨hs.1, ih'⟩
            · rw [if_neg hve] at ih' ⊢; exact ⟨hs.1, ih'⟩

/-- Collect all strictly sorted unique values of `f : Fin N → Rat`. -/
private def sortedValues : (N : Nat) → (Fin N → Rat) → List Rat
  | 0, _ => []
  | n + 1, f => insertUniqueRat (f ⟨n, Nat.lt_succ_self n⟩) (sortedValues n (fun i => f i.castSucc))

private theorem mem_sortedValues {N : Nat} (f : Fin N → Rat) (y : Rat) :
    y ∈ sortedValues N f ↔ ∃ i : Fin N, f i = y := by
  induction N with
  | zero =>
    simp only [sortedValues, List.not_mem_nil, false_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [sortedValues, mem_insertUniqueRat, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
      · exact ⟨i.castSucc, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases h : i.val = n
      · left; exact congrArg f (Fin.ext h)
      · right; exact ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩

private theorem sortedValues_sorted {N : Nat} (f : Fin N → Rat) :
    IsStrictlySorted (sortedValues N f) := by
  induction N with
  | zero => trivial
  | succ n ih => exact insertUniqueRat_sorted _ _ (ih _)

/-- Layer-cake telescoping sum over a strictly increasing list of thresholds `vs` starting from `prev`. -/
private def layerSum (prev : Rat) (vs : List Rat) (g : Rat → Rat) : Rat :=
  match vs with
  | [] => 0
  | v :: rest => (v * v - prev * prev) * g v + layerSum v rest g

private theorem layerSum_add (prev : Rat) (vs : List Rat) (g₁ g₂ : Rat → Rat) :
    layerSum prev vs (fun t => g₁ t + g₂ t) = layerSum prev vs g₁ + layerSum prev vs g₂ := by
  induction vs generalizing prev with
  | nil => simp only [layerSum, Rat.add_zero]
  | cons v rest ih =>
    simp only [layerSum, ih, Rat.mul_add]
    rw [Rat.add_assoc, ← Rat.add_assoc ((v * v - prev * prev) * g₂ v),
        Rat.add_comm ((v * v - prev * prev) * g₂ v) (layerSum v rest g₁),
        Rat.add_assoc (layerSum v rest g₁), ← Rat.add_assoc]

private theorem layerSum_mul_left (prev : Rat) (vs : List Rat) (c : Rat) (g : Rat → Rat) :
    layerSum prev vs (fun t => c * g t) = c * layerSum prev vs g := by
  induction vs generalizing prev with
  | nil => simp only [layerSum, Rat.mul_zero]
  | cons v rest ih =>
    simp only [layerSum, ih, Rat.mul_add]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (v * v - prev * prev) c, Rat.mul_assoc]

private theorem layerSum_finSum {N : Nat} (prev : Rat) (vs : List Rat) (g : Rat → Fin N → Rat) :
    layerSum prev vs (fun t => finSumRat N (g t)) =
      finSumRat N (fun i => layerSum prev vs (fun t => g t i)) := by
  induction N with
  | zero =>
    simp only [finSumRat]
    induction vs generalizing prev with
    | nil => rfl
    | cons v rest ih => simp only [layerSum, Rat.mul_zero, Rat.zero_add, ih]
  | succ n ih =>
    simp only [finSumRat, layerSum_add, ih]

private theorem layerSum_le (prev : Rat) (vs : List Rat) (hprev : 0 ≤ prev)
    (hs : IsStrictlySorted (prev :: vs)) {g₁ g₂ : Rat → Rat}
    (hle : ∀ v ∈ vs, g₁ v ≤ g₂ v) :
    layerSum prev vs g₁ ≤ layerSum prev vs g₂ := by
  induction vs generalizing prev with
  | nil => exact Rat.le_refl
  | cons v rest ih =>
    simp only [layerSum]
    have hlt : prev < v := hs.1
    have hv_nn : 0 ≤ v := Rat.le_trans hprev (Rat.le_of_lt hlt)
    have hdiff_nn : 0 ≤ v * v - prev * prev := by
      apply rat_sub_nonneg
      exact rat_mul_le_mul_of_nonneg hprev hprev (Rat.le_of_lt hlt) (Rat.le_of_lt hlt)
    exact rat_le_add_le
      (Rat.mul_le_mul_of_nonneg_left (hle v List.mem_cons_self) hdiff_nn)
      (ih v hv_nn hs.2 (fun u hu => hle u (List.mem_cons_of_mem v hu)))

private theorem layerSum_indicator_sq (prev : Rat) (vs : List Rat)
    (hs : IsStrictlySorted (prev :: vs)) (a : Rat)
    (ha : a = prev ∨ a ∈ vs) :
    layerSum prev vs (fun t => if t ≤ a then 1 else 0) = a * a - prev * prev := by
  induction vs generalizing prev with
  | nil =>
    cases ha with
    | inl h => subst h; simp only [layerSum, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    | inr h => exact nomatch h
  | cons v rest ih =>
    simp only [layerSum]
    have hlt : prev < v := hs.1
    cases ha with
    | inl h =>
      rw [h]
      have hnot : ¬ (v ≤ prev) := Rat.not_le.mpr hlt
      rw [if_neg hnot, Rat.mul_zero, Rat.zero_add]
      -- All elements in `rest` are `> v > prev`
      have hall : ∀ u ∈ rest, ¬ (u ≤ prev) := by
        have hgt : ∀ (w : Rat) (l : List Rat), IsStrictlySorted (w :: l) → ∀ u ∈ l, w < u := by
          intro w l
          induction l generalizing w with
          | nil => intro _ _ hu; exact nomatch hu
          | cons z zs ihz =>
            intro hsz u hu
            cases hu with
            | head => exact hsz.1
            | tail _ huz => exact rat_lt_of_lt_of_le hsz.1 (Rat.le_of_lt (ihz z hsz.2 u huz))
        intro u hu
        exact Rat.not_le.mpr (rat_lt_of_lt_of_le hlt (Rat.le_of_lt (hgt v rest hs.2 u hu)))
      have hzero : ∀ (w : Rat) (l : List Rat), (∀ u ∈ l, ¬ (u ≤ prev)) →
          layerSum w l (fun t => if t ≤ prev then 1 else 0) = 0 := by
        intro w l
        induction l generalizing w with
        | nil => intro _; rfl
        | cons z zs ihz =>
          intro hno
          simp only [layerSum, if_neg (hno z List.mem_cons_self), Rat.mul_zero, Rat.zero_add]
          exact ihz z (fun u hu => hno u (List.mem_cons_of_mem z hu))
      rw [hzero v rest hall, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    | inr hmem =>
      have hvle : v ≤ a := by
        cases hmem with
        | head => exact Rat.le_refl
        | tail _ hrest =>
          have hgt : ∀ (w : Rat) (l : List Rat), IsStrictlySorted (w :: l) → ∀ u ∈ l, w < u := by
            intro w l
            induction l generalizing w with
            | nil => intro _ _ hu; exact nomatch hu
            | cons z zs ihz =>
              intro hsz u hu
              cases hu with
              | head => exact hsz.1
              | tail _ huz => exact rat_lt_of_lt_of_le hsz.1 (Rat.le_of_lt (ihz z hsz.2 u huz))
          exact Rat.le_of_lt (hgt v rest hs.2 a hrest)
      rw [if_pos hvle, Rat.mul_one]
      have ha' : a = v ∨ a ∈ rest := by
        cases hmem with
        | head => exact Or.inl rfl
        | tail _ hrest => exact Or.inr hrest
      rw [ih v hs.2 ha']
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_comm (v * v), Rat.add_assoc, ← Rat.add_assoc (v * v),
          Rat.add_comm (v * v) (a * a), Rat.add_assoc (a * a),
          Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm]

private theorem layerSum_indicator_diff_sq (prev : Rat) (vs : List Rat)
    (hs : IsStrictlySorted (prev :: vs)) (a b : Rat)
    (ha : a = prev ∨ a ∈ vs) (hb : b = prev ∨ b ∈ vs) (hba : b < a) :
    layerSum prev vs (fun t => if t ≤ a ∧ !(decide (t ≤ b)) then 1 else 0) = a * a - b * b := by
  have hpt : ∀ t : Rat, (if t ≤ a ∧ (!decide (t ≤ b)) = true then (1 : Rat) else 0) +
      (if t ≤ b then 1 else 0) = (if t ≤ a then 1 else 0) := by
    intro t
    by_cases htb : t ≤ b
    · have hta : t ≤ a := Rat.le_trans htb (Rat.le_of_lt hba)
      have hn : ¬ (t ≤ a ∧ (!decide (t ≤ b)) = true) := by
        intro hc; rw [decide_eq_true_eq.mpr htb] at hc; exact Bool.noConfusion hc.2
      rw [if_neg hn, if_pos htb, if_pos hta, Rat.zero_add]
    · by_cases hta : t ≤ a
      · have hy : t ≤ a ∧ (!decide (t ≤ b)) = true := ⟨hta, by rw [decide_eq_false htb]; rfl⟩
        rw [if_pos hy, if_neg htb, if_pos hta, Rat.add_zero]
      · have hn : ¬ (t ≤ a ∧ (!decide (t ≤ b)) = true) := fun hc => hta hc.1
        rw [if_neg hn, if_neg htb, if_neg hta, Rat.add_zero]
  have hsum : layerSum prev vs (fun t => if t ≤ a ∧ (!decide (t ≤ b)) = true then 1 else 0) +
      layerSum prev vs (fun t => if t ≤ b then 1 else 0) =
      layerSum prev vs (fun t => if t ≤ a then 1 else 0) := by
    rw [← layerSum_add]
    have hcongr : ∀ (w : Rat) (l : List Rat) (g₁ g₂ : Rat → Rat), (∀ t, g₁ t = g₂ t) →
        layerSum w l g₁ = layerSum w l g₂ := by
      intro w l g₁ g₂ heq
      induction l generalizing w with
      | nil => rfl
      | cons z zs ih => simp only [layerSum, heq z, ih z]
    exact hcongr prev vs _ _ hpt
  rw [layerSum_indicator_sq prev vs hs b hb, layerSum_indicator_sq prev vs hs a ha] at hsum
  have h1 : layerSum prev vs (fun t => if t ≤ a ∧ (!decide (t ≤ b)) = true then 1 else 0) =
      (a * a - prev * prev) - (b * b - prev * prev) := by
    have hsub := congrArg (fun z => z - (b * b - prev * prev)) hsum
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact hsub
  rw [h1]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg, rat_add4 (a * a) (-(prev * prev)) (-(b * b)) (prev * prev),
      Rat.neg_add_cancel, Rat.add_zero]

/-- Non-negative Cheeger lower bound: if `h ≥ 0` and `π({h > 0}) ≤ 1/2`, then
`(Phi^2 / 2) * ∑ π h^2 ≤ dirichletForm C h`. -/
private theorem cheeger_lower_nonneg {N : Nat} (C : ReversibleChain N) (Phi : Rat) (hPhi : 0 ≤ Phi)
    (hcheeger : ∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
      Phi ≤ cheegerRatio C S)
    (h : Fin N → Rat) (hnn : ∀ x, 0 ≤ h x)
    (hsupp : setMeasure C (fun x => decide (0 < h x)) ≤ 1 / 2) :
    (Phi * Phi / 2) * finSumRat N (fun x => C.pi x * h x * h x) ≤ dirichletForm C h := by
  let posVals : List Rat := (sortedValues N h).filter (fun v => decide (0 < v))
  have hpos_sorted : IsStrictlySorted (0 :: posVals) := by
    have hfil_sorted : ∀ (l : List Rat), IsStrictlySorted l →
        IsStrictlySorted (l.filter (fun v => decide (0 < v))) := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons x xs ih =>
        intro hs
        simp only [List.filter_cons]
        cases hx : decide (0 < x) with
        | false =>
          cases xs with
          | nil => trivial
          | cons _ _ => exact ih hs.2
        | true =>
          have ih' : IsStrictlySorted (xs.filter (fun v => decide (0 < v))) := by
            cases xs with
            | nil => trivial
            | cons _ _ => exact ih hs.2
          cases hfl : xs.filter (fun v => decide (0 < v)) with
          | nil => trivial
          | cons y ys =>
            rw [hfl] at ih'
            have hy_mem : y ∈ xs := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).1
            have hlt : x < y := by
              have hgt : ∀ (w : Rat) (l' : List Rat), IsStrictlySorted (w :: l') → ∀ u ∈ l', w < u := by
                intro w l'
                induction l' generalizing w with
                | nil => intro _ _ hu; exact nomatch hu
                | cons z zs ihz =>
                  intro hsz u hu
                  cases hu with
                  | head => exact hsz.1
                  | tail _ huz => exact rat_lt_of_lt_of_le hsz.1 (Rat.le_of_lt (ihz z hsz.2 u huz))
              exact hgt x xs hs y hy_mem
            exact ⟨hlt, ih'⟩
    have hs := hfil_sorted (sortedValues N h) (sortedValues_sorted h)
    have hs' : IsStrictlySorted posVals := hs
    cases hpv : posVals with
    | nil => trivial
    | cons v vs =>
      have hv_mem : v ∈ posVals := by rw [hpv]; exact List.mem_cons_self
      have hv_pos : 0 < v := decide_eq_true_eq.mp (List.mem_filter.mp hv_mem).2
      rw [hpv] at hs'
      exact ⟨hv_pos, hs'⟩
  have hmem_posVals : ∀ x : Fin N, h x = 0 ∨ h x ∈ posVals := by
    intro x
    by_cases h0 : h x = 0
    · exact Or.inl h0
    · right
      rw [List.mem_filter]
      refine ⟨(mem_sortedValues h (h x)).mpr ⟨x, rfl⟩, decide_eq_true_eq.mpr ?_⟩
      rw [← Rat.not_le]; intro hle
      exact h0 (Rat.le_antisymm hle (hnn x))
  -- Superlevel cut bound for every `v ∈ posVals`
  have hlevel_bound : ∀ v ∈ posVals,
      Phi * setMeasure C (fun x => decide (v ≤ h x)) ≤
        cutFlow C (fun x => decide (v ≤ h x)) := by
    intro v hv
    have hv_pos : 0 < v := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
    let Sv : Fin N → Bool := fun x => decide (v ≤ h x)
    have hSv_le : setMeasure C Sv ≤ 1 / 2 := by
      apply Rat.le_trans _ hsupp
      unfold setMeasure
      apply finSumRat_le; intro x
      by_cases hvx : v ≤ h x
      · have h0x : 0 < h x := rat_lt_of_lt_of_le hv_pos hvx
        simp only [Sv, decide_eq_true_eq.mpr hvx, decide_eq_true_eq.mpr h0x, ↓reduceIte]
        exact Rat.le_refl
      · simp only [Sv, decide_eq_false hvx, Bool.false_eq_true, ↓reduceIte]
        by_cases h0x : 0 < h x
        · simp only [decide_eq_true_eq.mpr h0x, ↓reduceIte]; exact C.pi_nonneg x
        · simp only [decide_eq_false h0x, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    by_cases hpos_m : 0 < setMeasure C Sv
    · have hch := hcheeger Sv hpos_m hSv_le
      unfold cheegerRatio at hch
      exact (rat_le_div_iff hpos_m).mp hch
    · have hzero : setMeasure C Sv = 0 :=
        Rat.le_antisymm (Rat.not_lt.mp hpos_m) (setMeasure_nonneg C Sv)
      rw [hzero, Rat.mul_zero]
      exact cutFlow_nonneg C Sv
  -- Coarea identities via `layerSum 0 posVals`
  let L2 : Rat := finSumRat N (fun x => C.pi x * h x * h x)
  have hL2_eq : L2 = layerSum 0 posVals (fun t => setMeasure C (fun x => decide (t ≤ h x))) := by
    unfold L2 setMeasure
    rw [layerSum_finSum]
    apply finSumRat_congr; intro x
    have h1 : layerSum 0 posVals (fun t => if decide (t ≤ h x) = true then C.pi x else 0) =
        C.pi x * layerSum 0 posVals (fun t => if t ≤ h x then 1 else 0) := by
      rw [← layerSum_mul_left]
      have hcongr : ∀ (w : Rat) (l : List Rat) (g₁ g₂ : Rat → Rat), (∀ t, g₁ t = g₂ t) →
          layerSum w l g₁ = layerSum w l g₂ := by
        intro w l g₁ g₂ heq
        induction l generalizing w with
        | nil => rfl
        | cons z zs ih => simp only [layerSum, heq z, ih z]
      apply hcongr; intro t
      by_cases ht : t ≤ h x
      · simp only [decide_eq_true_eq.mpr ht, if_pos ht, ↓reduceIte, Rat.mul_one]
      · simp only [decide_eq_false ht, if_neg ht, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
    rw [h1, layerSum_indicator_sq 0 posVals hpos_sorted (h x) (hmem_posVals x),
        Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.mul_assoc]
  let coarea : Rat := finSumRat N (fun x => finSumRat N (fun y =>
    if h y < h x then ergodicFlow C x y * (h x - h y) * (h x + h y) else 0))
  have hcoarea_eq : coarea = layerSum 0 posVals (fun t => cutFlow C (fun x => decide (t ≤ h x))) := by
    unfold coarea cutFlow
    rw [layerSum_finSum]
    apply finSumRat_congr; intro x
    have hinner : layerSum 0 posVals (fun t =>
          if decide (t ≤ h x) = true then
            finSumRat N (fun y => if (!decide (t ≤ h y)) = true then ergodicFlow C x y else 0)
          else 0) =
        finSumRat N (fun y => layerSum 0 posVals (fun t =>
          if t ≤ h x ∧ (!decide (t ≤ h y)) = true then ergodicFlow C x y else 0)) := by
      rw [← layerSum_finSum]
      have hcongr : ∀ (w : Rat) (l : List Rat) (g₁ g₂ : Rat → Rat), (∀ t, g₁ t = g₂ t) →
          layerSum w l g₁ = layerSum w l g₂ := by
        intro w l g₁ g₂ heq
        induction l generalizing w with
        | nil => rfl
        | cons z zs ih => simp only [layerSum, heq z, ih z]
      apply hcongr; intro t
      by_cases htx : t ≤ h x
      · rw [if_pos (decide_eq_true_eq.mpr htx)]
        apply finSumRat_congr; intro y
        by_cases hty : (!decide (t ≤ h y)) = true
        · have hpair : t ≤ h x ∧ (!decide (t ≤ h y)) = true := ⟨htx, hty⟩
          rw [if_pos hty, if_pos hpair]
        · have hnpair : ¬ (t ≤ h x ∧ (!decide (t ≤ h y)) = true) := fun hc => hty hc.2
          rw [if_neg hty, if_neg hnpair]
      · rw [if_neg (by rw [decide_eq_false htx]; exact Bool.false_ne_true)]
        symm
        trans (finSumRat N (fun _ => 0))
        · apply finSumRat_congr; intro y
          have hnpair : ¬ (t ≤ h x ∧ (!decide (t ≤ h y)) = true) := fun hc => htx hc.1
          rw [if_neg hnpair]
        · exact finSumRat_zero N
    rw [hinner]
    apply finSumRat_congr; intro y
    have h2 : layerSum 0 posVals (fun t => if t ≤ h x ∧ !(decide (t ≤ h y)) then ergodicFlow C x y else 0) =
        ergodicFlow C x y * layerSum 0 posVals (fun t => if t ≤ h x ∧ !(decide (t ≤ h y)) then 1 else 0) := by
      rw [← layerSum_mul_left]
      have hcongr : ∀ (w : Rat) (l : List Rat) (g₁ g₂ : Rat → Rat), (∀ t, g₁ t = g₂ t) →
          layerSum w l g₁ = layerSum w l g₂ := by
        intro w l g₁ g₂ heq
        induction l generalizing w with
        | nil => rfl
        | cons z zs ih => simp only [layerSum, heq z, ih z]
      apply hcongr; intro t
      by_cases hc : t ≤ h x ∧ (!decide (t ≤ h y)) = true
      · rw [if_pos hc, if_pos hc, Rat.mul_one]
      · rw [if_neg hc, if_neg hc, Rat.mul_zero]
    rw [h2]
    by_cases hyx : h y < h x
    · rw [if_pos hyx, layerSum_indicator_diff_sq 0 posVals hpos_sorted (h x) (h y)
            (hmem_posVals x) (hmem_posVals y) hyx]
      have hdiff : (h x - h y) * (h x + h y) = h x * h x - h y * h y := by
        rw [rat_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm (h y) (h x),
            Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc (h x * h y),
            Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
      rw [Rat.mul_assoc, hdiff]
    · rw [if_neg hyx]
      have hle_xy : h x ≤ h y := Rat.not_lt.mp hyx
      have hzero : ∀ (w : Rat) (l : List Rat),
          layerSum w l (fun t => if t ≤ h x ∧ !(decide (t ≤ h y)) then 1 else 0) = 0 := by
        intro w l
        induction l generalizing w with
        | nil => rfl
        | cons z zs ih =>
          have hno : ¬ (z ≤ h x ∧ (!decide (z ≤ h y)) = true) := by
            rintro ⟨h1, h2⟩
            have hzy : z ≤ h y := Rat.le_trans h1 hle_xy
            rw [decide_eq_true_eq.mpr hzy] at h2
            exact Bool.noConfusion h2
          simp only [layerSum, if_neg hno, Rat.mul_zero, Rat.zero_add, ih z]
      rw [hzero, Rat.mul_zero]
  have hcoarea_ge : Phi * L2 ≤ coarea := by
    rw [hL2_eq, hcoarea_eq, ← layerSum_mul_left]
    exact layerSum_le 0 posVals Rat.le_refl hpos_sorted hlevel_bound
  -- Cauchy–Schwarz on `coarea`:
  let w : Fin N → Fin N → Rat := fun x y => if h y < h x then ergodicFlow C x y else 0
  let a : Fin N → Fin N → Rat := fun x y => h x - h y
  let b : Fin N → Fin N → Rat := fun x y => h x + h y
  have hw_nn : ∀ x y, 0 ≤ w x y := by
    intro x y; dsimp only [w]
    by_cases hlt : h y < h x
    · rw [if_pos hlt]; exact ergodicFlow_nonneg C x y
    · rw [if_neg hlt]; exact Rat.le_refl
  have hcs := cauchy_schwarz_fin2 w a b hw_nn
  have hsab_eq : finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * b x y)) = coarea := by
    apply finSumRat_congr; intro x
    apply finSumRat_congr; intro y
    dsimp only [w, a, b]
    by_cases hlt : h y < h x
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt, Rat.zero_mul, Rat.zero_mul]
  have hsaa_eq : finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) = dirichletForm C h := by
    -- By reversibility, `∑_{h y < h x} Q(x,y) (h x - h y)^2 = (1/2) ∑_{x,y} Q(x,y) (h x - h y)^2`
    have hsym : finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) +
        finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) =
        finSumRat N (fun x => finSumRat N (fun y => ergodicFlow C x y * (h x - h y) * (h x - h y))) := by
      have hflip : finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) =
          finSumRat N (fun x => finSumRat N (fun y => if h x < h y then ergodicFlow C x y * (h x - h y) * (h x - h y) else 0)) := by
        rw [finSumRat_swap]
        apply finSumRat_congr; intro x
        apply finSumRat_congr; intro y
        dsimp only [w, a]
        by_cases hlt : h x < h y
        · rw [if_pos hlt, if_pos hlt, Rat.mul_assoc, Rat.mul_assoc]
          have hsq : (h y - h x) * (h y - h x) = (h x - h y) * (h x - h y) := by
            have hneg : h y - h x = -(h x - h y) := by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
            rw [hneg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
          have hrev : ergodicFlow C y x = ergodicFlow C x y := C.reversible y x
          rw [hsq, hrev]
        · rw [if_neg hlt, if_neg hlt, Rat.zero_mul, Rat.zero_mul]
      have hrewrite_sum : finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) +
          finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) =
          finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) +
          finSumRat N (fun x => finSumRat N (fun y => if h x < h y then ergodicFlow C x y * (h x - h y) * (h x - h y) else 0)) :=
        congrArg (fun z => finSumRat N (fun x => finSumRat N (fun y => w x y * a x y * a x y)) + z) hflip
      rw [hrewrite_sum]
      rw [← finSumRat_add]
      apply finSumRat_congr; intro x
      rw [← finSumRat_add]
      apply finSumRat_congr; intro y
      dsimp only [w, a]
      by_cases h1 : h y < h x
      · have h2 : ¬ (h x < h y) := Rat.not_lt.mpr (Rat.le_of_lt h1)
        rw [if_pos h1, if_neg h2, Rat.add_zero]
      · by_cases h2 : h x < h y
        · rw [if_neg h1, if_pos h2, Rat.zero_mul, Rat.zero_mul, Rat.zero_add]
        · have heq : h x = h y := Rat.le_antisymm (Rat.not_lt.mp h1) (Rat.not_lt.mp h2)
          rw [if_neg h1, if_neg h2, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, heq]
          have h0 : h y - h y = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
          rw [h0, Rat.mul_zero]
    unfold dirichletForm
    rw [← hsym, Rat.mul_add, ← Rat.add_mul, rat_half_add_half, Rat.one_mul]
  have hsbb_le : finSumRat N (fun x => finSumRat N (fun y => w x y * b x y * b x y)) ≤ 2 * L2 := by
    have hpt : ∀ x y, w x y * b x y * b x y ≤
        if h y < h x then 2 * (ergodicFlow C x y * (h x * h x + h y * h y)) else 0 := by
      intro x y
      dsimp only [w, b]
      by_cases hlt : h y < h x
      · rw [if_pos hlt, if_pos hlt]
        have hsq : (h x + h y) * (h x + h y) ≤ 2 * (h x * h x + h y * h y) := by
          apply rat_le_of_sub_nonneg
          have heq : 2 * (h x * h x + h y * h y) - (h x + h y) * (h x + h y) =
              (h x - h y) * (h x - h y) := by
            have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
            have hsum_sq : (h x + h y) * (h x + h y) + (h x - h y) * (h x - h y) =
                2 * (h x * h x + h y * h y) := by
              rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub,
                  Rat.mul_comm (h y) (h x), ← h11, Rat.add_mul, Rat.one_mul]
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
              rw [rat_add4 (h x * h x + h x * h y) (h x * h y + h y * h y)
                           (h x * h x + -(h x * h y)) (-(h x * h y) + h y * h y)]
              have hc1 : (h x * h x + h x * h y) + (h x * h x + -(h x * h y)) = h x * h x + h x * h x := by
                rw [rat_add4, Rat.add_neg_cancel, Rat.add_zero]
              have hc2 : (h x * h y + h y * h y) + (-(h x * h y) + h y * h y) = h y * h y + h y * h y := by
                rw [rat_add4, Rat.add_neg_cancel, Rat.zero_add]
              rw [hc1, hc2, rat_add4]
            rw [← hsum_sq, Rat.sub_eq_add_neg, Rat.add_comm ((h x + h y) * (h x + h y)),
                Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
          rw [heq]; exact rat_sq_nonneg _
        rw [Rat.mul_assoc (ergodicFlow C x y), ← Rat.mul_assoc 2, Rat.mul_comm 2 (ergodicFlow C x y),
            Rat.mul_assoc (ergodicFlow C x y)]
        exact Rat.mul_le_mul_of_nonneg_left hsq (ergodicFlow_nonneg C x y)
      · rw [if_neg hlt, if_neg hlt, Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl
    have hsum1 : finSumRat N (fun x => finSumRat N (fun y => w x y * b x y * b x y)) ≤
        finSumRat N (fun x => finSumRat N (fun y =>
          if h y < h x then 2 * (ergodicFlow C x y * (h x * h x + h y * h y)) else 0)) :=
      finSumRat_le (fun x => finSumRat_le (fun y => hpt x y))
    have hsum2 : finSumRat N (fun x => finSumRat N (fun y =>
          if h y < h x then 2 * (ergodicFlow C x y * (h x * h x + h y * h y)) else 0)) ≤
        finSumRat N (fun x => finSumRat N (fun y =>
          ergodicFlow C x y * (h x * h x + h y * h y))) := by
      -- By reversibility, `∑_{h y < h x} 2 * f(x, y) = ∑_{h y < h x} f(x, y) + ∑_{h x < h y} f(x, y) ≤ ∑_{x, y} f(x, y)`
      let F : Fin N → Fin N → Rat := fun x y => ergodicFlow C x y * (h x * h x + h y * h y)
      have hF_nn : ∀ x y, 0 ≤ F x y := fun x y =>
        Rat.mul_nonneg (ergodicFlow_nonneg C x y) (rat_add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _))
      have hF_sym : ∀ x y, F x y = F y x := fun x y => by
        dsimp only [F]
        have hrev : ergodicFlow C x y = ergodicFlow C y x := C.reversible x y
        rw [hrev, Rat.add_comm (h x * h x)]
      have hdouble : finSumRat N (fun x => finSumRat N (fun y => if h y < h x then 2 * F x y else 0)) =
          finSumRat N (fun x => finSumRat N (fun y => if h y < h x then F x y else 0)) +
          finSumRat N (fun x => finSumRat N (fun y => if h x < h y then F x y else 0)) := by
        have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
        have h2F : finSumRat N (fun x => finSumRat N (fun y => if h y < h x then 2 * F x y else 0)) =
            finSumRat N (fun x => finSumRat N (fun y => if h y < h x then F x y else 0)) +
            finSumRat N (fun x => finSumRat N (fun y => if h y < h x then F x y else 0)) := by
          rw [← finSumRat_add]; apply finSumRat_congr; intro x
          rw [← finSumRat_add]; apply finSumRat_congr; intro y
          by_cases hlt : h y < h x
          · rw [if_pos hlt, if_pos hlt, ← h11, Rat.add_mul, Rat.one_mul]
          · rw [if_neg hlt, if_neg hlt, Rat.add_zero]
        rw [h2F]
        congr 1
        rw [finSumRat_swap]
        apply finSumRat_congr; intro x
        apply finSumRat_congr; intro y
        by_cases hlt : h x < h y
        · rw [if_pos hlt, if_pos hlt, hF_sym y x]
        · rw [if_neg hlt, if_neg hlt]
      rw [hdouble, ← finSumRat_add]
      apply finSumRat_le; intro x
      rw [← finSumRat_add]
      apply finSumRat_le; intro y
      by_cases h1 : h y < h x
      · have h2 : ¬ (h x < h y) := Rat.not_lt.mpr (Rat.le_of_lt h1)
        rw [if_pos h1, if_neg h2, Rat.add_zero]; exact Rat.le_refl
      · by_cases h2 : h x < h y
        · rw [if_neg h1, if_pos h2, Rat.zero_add]; exact Rat.le_refl
        · rw [if_neg h1, if_neg h2, Rat.add_zero]; exact hF_nn x y
    have hsum3 : finSumRat N (fun x => finSumRat N (fun y =>
          ergodicFlow C x y * (h x * h x + h y * h y))) = 2 * L2 := by
      have hsplit : finSumRat N (fun x => finSumRat N (fun y =>
            ergodicFlow C x y * (h x * h x + h y * h y))) =
          finSumRat N (fun x => finSumRat N (fun y => ergodicFlow C x y * (h x * h x))) +
          finSumRat N (fun x => finSumRat N (fun y => ergodicFlow C x y * (h y * h y))) := by
        rw [← finSumRat_add]; apply finSumRat_congr; intro x
        rw [← finSumRat_add]; apply finSumRat_congr; intro y
        exact Rat.mul_add _ _ _
      rw [hsplit]
      have hA : finSumRat N (fun x => finSumRat N (fun y => ergodicFlow C x y * (h x * h x))) = L2 := by
        unfold L2; apply finSumRat_congr; intro x
        rw [finSumRat_mul_right, ergodicFlow_row_sum, Rat.mul_assoc]
      have hB : finSumRat N (fun x => finSumRat N (fun y => ergodicFlow C x y * (h y * h y))) = L2 := by
        rw [finSumRat_swap]
        unfold L2; apply finSumRat_congr; intro y
        rw [finSumRat_mul_right, ergodicFlow_col_sum, Rat.mul_assoc]
      rw [hA, hB]
      have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
      rw [← h11, Rat.add_mul, Rat.one_mul]
    exact Rat.le_trans hsum1 (Rat.le_trans hsum2 (by rw [hsum3]; exact Rat.le_refl))
  -- Combine `Phi * L2 ≤ coarea`, `coarea^2 ≤ dirichletForm C h * (2 * L2)`
  have hL2_nn : 0 ≤ L2 := finSumRat_nonneg (fun x => by
    rw [Rat.mul_assoc]; exact Rat.mul_nonneg (C.pi_nonneg x) (rat_sq_nonneg _))
  by_cases hL2_pos : 0 < L2
  · rw [hsab_eq, hsaa_eq] at hcs
    have hdir_nn : 0 ≤ dirichletForm C h := by
      unfold dirichletForm
      apply Rat.mul_nonneg rat_half_nonneg
      apply finSumRat_nonneg; intro x
      apply finSumRat_nonneg; intro y
      rw [Rat.mul_assoc]
      exact Rat.mul_nonneg (ergodicFlow_nonneg C x y) (rat_sq_nonneg _)
    have hsq1 : (Phi * L2) * (Phi * L2) ≤ coarea * coarea :=
      rat_mul_le_mul_of_nonneg (Rat.mul_nonneg hPhi hL2_nn) (Rat.mul_nonneg hPhi hL2_nn) hcoarea_ge hcoarea_ge
    have hsq2 : coarea * coarea ≤ dirichletForm C h * (2 * L2) :=
      Rat.le_trans hcs (Rat.mul_le_mul_of_nonneg_left hsbb_le hdir_nn)
    have hsq : (Phi * Phi * L2) * L2 ≤ (2 * dirichletForm C h) * L2 := by
      have hl : (Phi * L2) * (Phi * L2) = (Phi * Phi * L2) * L2 := by
        rw [Rat.mul_assoc Phi L2, ← Rat.mul_assoc L2 Phi, Rat.mul_comm L2 Phi,
            Rat.mul_assoc Phi L2, ← Rat.mul_assoc Phi Phi, ← Rat.mul_assoc (Phi * Phi)]
      have hr : dirichletForm C h * (2 * L2) = (2 * dirichletForm C h) * L2 := by
        rw [← Rat.mul_assoc, Rat.mul_comm (dirichletForm C h) 2]
      rw [← hl, ← hr]
      exact Rat.le_trans hsq1 hsq2
    -- Cancel `L2 > 0`
    have hcancel : Phi * Phi * L2 ≤ 2 * dirichletForm C h := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt (Rat.inv_pos.mpr hL2_pos))
      have hne := rat_ne_zero_of_pos hL2_pos
      rw [Rat.mul_assoc (Phi * Phi * L2), Rat.mul_inv_cancel L2 hne, Rat.mul_one,
          Rat.mul_assoc (2 * dirichletForm C h), Rat.mul_inv_cancel L2 hne, Rat.mul_one] at h1
      exact h1
    -- Divide by 2
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (2⁻¹ : Rat) L2, ← Rat.mul_assoc, ← Rat.div_def]
    rw [rat_div_le_iff rat_two_pos, Rat.mul_comm (dirichletForm C h) 2]
    exact hcancel
  · have hL2_zero : finSumRat N (fun x => C.pi x * h x * h x) = 0 :=
      Rat.le_antisymm (Rat.not_lt.mp hL2_pos) hL2_nn
    rw [hL2_zero, Rat.mul_zero]
    unfold dirichletForm
    apply Rat.mul_nonneg rat_half_nonneg
    apply finSumRat_nonneg; intro x
    apply finSumRat_nonneg; intro y
    rw [Rat.mul_assoc]
    exact Rat.mul_nonneg (ergodicFlow_nonneg C x y) (rat_sq_nonneg _)

/-- Find a median `m` of `g : Fin N → Rat` such that `π({g > m}) ≤ 1/2` and `π({g < m}) ≤ 1/2`. -/
private theorem exists_median {N : Nat} (C : ReversibleChain N) (g : Fin N → Rat) :
    ∃ m : Rat,
      setMeasure C (fun x => decide (m < g x)) ≤ 1 / 2 ∧
      setMeasure C (fun x => decide (g x < m)) ≤ 1 / 2 := by
  let vs := sortedValues N g
  have hvs_ne : vs ≠ [] := by
    intro hemp
    have hN0 : N = 0 := by
      cases N with
      | zero => rfl
      | succ n =>
        have hm : g ⟨0, Nat.zero_lt_succ n⟩ ∈ vs :=
          (mem_sortedValues g (g ⟨0, Nat.zero_lt_succ n⟩)).mpr ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
        rw [hemp] at hm; exact nomatch hm
    subst hN0
    have hpi := C.pi_sum
    simp only [finSumRat] at hpi
    exact (rat_ne_zero_of_pos (Rat.natCast_pos.mpr (by omega : 0 < 1))) hpi.symm
  have hmain : ∀ (l : List Rat), IsStrictlySorted l →
      (match l with
       | [] => False
       | v :: _ => setMeasure C (fun x => decide (g x < v)) ≤ 1 / 2) →
      (∀ x : Fin N, ∃ v ∈ l, g x ≤ v) →
      (∀ v w, v ∈ l → w ∈ l → v < w →
        (∀ u ∈ l, ¬ (v < u ∧ u < w)) →
        ∀ x : Fin N, g x < w → g x ≤ v) →
      ∃ m : Rat,
        (1 / 2 : Rat) ≤ setMeasure C (fun x => decide (g x ≤ m)) ∧
        setMeasure C (fun x => decide (g x < m)) ≤ 1 / 2 := by
    intro l
    induction l with
    | nil => intro _ h; exact False.elim h
    | cons v rest ih =>
      intro hs hfirst hcov hadj
      by_cases hv : (1 / 2 : Rat) ≤ setMeasure C (fun x => decide (g x ≤ v))
      · exact ⟨v, hv, hfirst⟩
      · cases rest with
        | nil =>
          exfalso
          have hall : setMeasure C (fun x => decide (g x ≤ v)) = 1 := by
            rw [← C.pi_sum]
            unfold setMeasure
            apply finSumRat_congr; intro x
            obtain ⟨u, hu, hgu⟩ := hcov x
            rw [List.mem_singleton] at hu; subst hu
            simp only [decide_eq_true_eq.mpr hgu, ↓reduceIte]
          rw [hall] at hv
          have hhalf1 : (1 / 2 : Rat) ≤ 1 := by
            have h := rat_le_add_le (Rat.le_refl (a := (1 / 2 : Rat))) rat_half_nonneg
            rw [Rat.add_zero, rat_half_add_half] at h
            exact h
          exact hv hhalf1
        | cons w rest' =>
          have hvw : v < w := hs.1
          have hno_between : ∀ u ∈ v :: w :: rest', ¬ (v < u ∧ u < w) := by
            intro u hu ⟨hvu, huw⟩
            cases hu with
            | head => exact (Rat.not_lt.mpr Rat.le_refl) hvu
            | tail _ hu2 =>
              cases hu2 with
              | head => exact (Rat.not_lt.mpr Rat.le_refl) huw
              | tail _ hu3 =>
                have hgt : ∀ (z : Rat) (l' : List Rat), IsStrictlySorted (z :: l') → ∀ t ∈ l', z < t := by
                  intro z l'
                  induction l' generalizing z with
                  | nil => intro _ _ ht; exact nomatch ht
                  | cons p ps ihp =>
                    intro hsp t ht
                    cases ht with
                    | head => exact hsp.1
                    | tail _ htp => exact rat_lt_of_lt_of_le hsp.1 (Rat.le_of_lt (ihp p hsp.2 t htp))
                have hwu := hgt w rest' hs.2 u hu3
                exact (Rat.not_lt.mpr (Rat.le_of_lt huw)) hwu
          have hw_lt : setMeasure C (fun x => decide (g x < w)) ≤ 1 / 2 := by
            have hle_vw : setMeasure C (fun x => decide (g x < w)) ≤
                setMeasure C (fun x => decide (g x ≤ v)) := by
              unfold setMeasure
              apply finSumRat_le; intro x
              by_cases hxw : g x < w
              · have hxv : g x ≤ v := hadj v w List.mem_cons_self (List.mem_cons_of_mem v List.mem_cons_self) hvw hno_between x hxw
                simp only [decide_eq_true_eq.mpr hxw, decide_eq_true_eq.mpr hxv, ↓reduceIte]
                exact Rat.le_refl
              · simp only [decide_eq_false hxw, Bool.false_eq_true, ↓reduceIte]
                by_cases hxv : g x ≤ v
                · rw [if_pos (decide_eq_true_eq.mpr hxv)]; exact C.pi_nonneg x
                · rw [if_neg (by rw [decide_eq_false hxv]; exact Bool.false_ne_true)]; exact Rat.le_refl
            exact Rat.le_trans hle_vw (Rat.le_of_lt (Rat.not_le.mp hv))
          apply ih hs.2 hw_lt
          · intro x
            obtain ⟨u, hu, hgu⟩ := hcov x
            cases hu with
            | head => exact ⟨w, List.mem_cons_self, Rat.le_trans hgu (Rat.le_of_lt hvw)⟩
            | tail _ hu' => exact ⟨u, hu', hgu⟩
          · intro a b ha hb hab hnob x hxb
            apply hadj a b (List.mem_cons_of_mem v ha) (List.mem_cons_of_mem v hb) hab _ x hxb
            intro u hu ⟨hau, hub⟩
            cases hu with
            | head =>
              -- `v = u`, impossible since `a ∈ w :: rest'` so `v < w ≤ a < u = v`
              have hva : v < a := by
                cases ha with
                | head => exact hvw
                | tail _ ha' =>
                  have hgt : ∀ (z : Rat) (l' : List Rat), IsStrictlySorted (z :: l') → ∀ t ∈ l', z < t := by
                    intro z l'
                    induction l' generalizing z with
                    | nil => intro _ _ ht; exact nomatch ht
                    | cons p ps ihp =>
                      intro hsp t ht
                      cases ht with
                      | head => exact hsp.1
                      | tail _ htp => exact rat_lt_of_lt_of_le hsp.1 (Rat.le_of_lt (ihp p hsp.2 t htp))
                  exact rat_lt_of_lt_of_le hvw (Rat.le_of_lt (hgt w rest' hs.2 a ha'))
              exact (Rat.not_lt.mpr (Rat.le_of_lt hva)) hau
            | tail _ hu' => exact hnob u hu' ⟨hau, hub⟩
  have hfirst_aux : ∀ l : List Rat, vs = l → match l with
      | [] => False
      | v :: _ => setMeasure C (fun x => decide (g x < v)) ≤ 1 / 2 := by
    intro l hvs
    cases l with
    | nil => exact hvs_ne hvs
    | cons v rest =>
      have hzero : setMeasure C (fun x => decide (g x < v)) = 0 := by
        unfold setMeasure
        trans (finSumRat N (fun _ => 0))
        · apply finSumRat_congr; intro x
          have hmem : g x ∈ v :: rest := hvs ▸ (mem_sortedValues g (g x)).mpr ⟨x, rfl⟩
          have hge : v ≤ g x := by
            cases hmem with
            | head => exact Rat.le_refl
            | tail _ hrest =>
              have hgt : ∀ (z : Rat) (l' : List Rat), IsStrictlySorted (z :: l') → ∀ t ∈ l', z < t := by
                intro z l'
                induction l' generalizing z with
                | nil => intro _ _ ht; exact nomatch ht
                | cons p ps ihp =>
                  intro hsp t ht
                  cases ht with
                  | head => exact hsp.1
                  | tail _ htp => exact rat_lt_of_lt_of_le hsp.1 (Rat.le_of_lt (ihp p hsp.2 t htp))
              have hs : IsStrictlySorted vs := sortedValues_sorted g
              rw [hvs] at hs
              exact Rat.le_of_lt (hgt v rest hs (g x) hrest)
          simp only [decide_eq_false (Rat.not_lt.mpr hge), Bool.false_eq_true, ↓reduceIte]
        · exact finSumRat_zero N
      dsimp only; rw [hzero]; exact rat_half_nonneg
  have hcov_vs : ∀ x : Fin N, ∃ v ∈ vs, g x ≤ v := fun x =>
    ⟨g x, (mem_sortedValues g (g x)).mpr ⟨x, rfl⟩, Rat.le_refl⟩
  have hadj_vs : ∀ v w, v ∈ vs → w ∈ vs → v < w →
      (∀ u ∈ vs, ¬ (v < u ∧ u < w)) → ∀ x : Fin N, g x < w → g x ≤ v := by
    intro v w _ _ _ hnob x hxw
    by_cases hle : g x ≤ v
    · exact hle
    · exfalso
      exact hnob (g x) ((mem_sortedValues g (g x)).mpr ⟨x, rfl⟩) ⟨Rat.not_le.mp hle, hxw⟩
  obtain ⟨m, hge, hlt⟩ := hmain vs (sortedValues_sorted g) (hfirst_aux vs rfl) hcov_vs hadj_vs
  refine ⟨m, ?_, hlt⟩
  -- `setMeasure (m < g x) = 1 - setMeasure (g x ≤ m) ≤ 1 / 2`
  have hcompl : setMeasure C (fun x => decide (m < g x)) = 1 - setMeasure C (fun x => decide (g x ≤ m)) := by
    have heq : (fun x => decide (m < g x)) = (fun x => !decide (g x ≤ m)) := by
      funext x
      by_cases h : g x ≤ m
      · simp only [decide_eq_true_eq.mpr h, Bool.not_true, decide_eq_false (Rat.not_lt.mpr h)]
      · simp only [decide_eq_false h, Bool.not_false, decide_eq_true_eq.mpr (Rat.not_le.mp h)]
    rw [heq, setMeasure_compl]
  rw [hcompl]
  have h1 := rat_sub_nonneg hge
  have h2 : (1 / 2 : Rat) - (1 - setMeasure C (fun x => decide (g x ≤ m))) =
      setMeasure C (fun x => decide (g x ≤ m)) - 1 / 2 := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    have h12 : (1 / 2 : Rat) + -1 = -(1 / 2 : Rat) := by
      have hneg1 : (-1 : Rat) = -(1 / 2 : Rat) + -(1 / 2 : Rat) := by
        rw [← Rat.neg_add, rat_half_add_half]
      rw [hneg1, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [← Rat.add_assoc, h12, Rat.add_comm]
  exact rat_le_of_sub_nonneg (by rw [h2]; exact h1)

private theorem part2_lower {N : Nat} (C : ReversibleChain N) (Phi : Rat) (hPhi : 0 ≤ Phi)
    (hcheeger : ∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
      Phi ≤ cheegerRatio C S)
    (f : Fin N → Rat) :
    (Phi * Phi / 2) * variance C f ≤ dirichletForm C f := by
  let mu := mean C f
  let g : Fin N → Rat := fun x => f x - mu
  have hg_mean : mean C g = 0 := by
    unfold mean
    have h1 : finSumRat N (fun x => C.pi x * (f x - mu)) =
        finSumRat N (fun x => C.pi x * f x) - finSumRat N (fun x => C.pi x * mu) := by
      rw [← finSumRat_sub]
      apply finSumRat_congr; intro x; exact rat_mul_sub _ _ _
    rw [h1, finSumRat_mul_right, C.pi_sum, Rat.one_mul]
    exact Rat.sub_eq_add_neg mu mu ▸ Rat.add_neg_cancel mu
  obtain ⟨m, hm_gt, hm_lt⟩ := exists_median C g
  let hp : Fin N → Rat := fun x => if m < g x then g x - m else 0
  let hm : Fin N → Rat := fun x => if g x < m then m - g x else 0
  have hp_nn : ∀ x, 0 ≤ hp x := fun x => by
    dsimp only [hp]
    by_cases h : m < g x
    · rw [if_pos h]; exact rat_sub_nonneg (Rat.le_of_lt h)
    · rw [if_neg h]; exact Rat.le_refl
  have hm_nn : ∀ x, 0 ≤ hm x := fun x => by
    dsimp only [hm]
    by_cases h : g x < m
    · rw [if_pos h]; exact rat_sub_nonneg (Rat.le_of_lt h)
    · rw [if_neg h]; exact Rat.le_refl
  have hp_supp : setMeasure C (fun x => decide (0 < hp x)) ≤ 1 / 2 := by
    have heq : (fun x => decide (0 < hp x)) = (fun x => decide (m < g x)) := by
      funext x; dsimp only [hp]
      by_cases h : m < g x
      · have hpos : 0 < (if m < g x then g x - m else 0) := by rw [if_pos h]; exact rat_sub_pos h
        rw [decide_eq_true_eq.mpr h, decide_eq_true_eq.mpr hpos]
      · have hn : ¬ (0 < (if m < g x then g x - m else 0)) := by rw [if_neg h]; exact Rat.not_lt.mpr Rat.le_refl
        rw [decide_eq_false h, decide_eq_false hn]
    rw [heq]; exact hm_gt
  have hm_supp : setMeasure C (fun x => decide (0 < hm x)) ≤ 1 / 2 := by
    have heq : (fun x => decide (0 < hm x)) = (fun x => decide (g x < m)) := by
      funext x; dsimp only [hm]
      by_cases h : g x < m
      · have hpos : 0 < (if g x < m then m - g x else 0) := by rw [if_pos h]; exact rat_sub_pos h
        rw [decide_eq_true_eq.mpr h, decide_eq_true_eq.mpr hpos]
      · have hn : ¬ (0 < (if g x < m then m - g x else 0)) := by rw [if_neg h]; exact Rat.not_lt.mpr Rat.le_refl
        rw [decide_eq_false h, decide_eq_false hn]
    rw [heq]; exact hm_lt
  have hbp := cheeger_lower_nonneg C Phi hPhi hcheeger hp hp_nn hp_supp
  have hbm := cheeger_lower_nonneg C Phi hPhi hcheeger hm hm_nn hm_supp
  -- Variance bound: `variance C f ≤ ∑ π hp^2 + ∑ π hm^2`
  have hvar_le : variance C f ≤
      finSumRat N (fun x => C.pi x * hp x * hp x) +
      finSumRat N (fun x => C.pi x * hm x * hm x) := by
    have hsplit_sq : finSumRat N (fun x => C.pi x * hp x * hp x) +
        finSumRat N (fun x => C.pi x * hm x * hm x) =
        finSumRat N (fun x => C.pi x * (g x - m) * (g x - m)) := by
      rw [← finSumRat_add]; apply finSumRat_congr; intro x
      dsimp only [hp, hm]
      by_cases h1 : m < g x
      · have h2 : ¬ (g x < m) := Rat.not_lt.mpr (Rat.le_of_lt h1)
        rw [if_pos h1, if_neg h2, Rat.mul_zero, Rat.add_zero]
      · by_cases h2 : g x < m
        · rw [if_neg h1, if_pos h2, Rat.mul_zero, Rat.zero_add]
          have hneg : m - g x = -(g x - m) := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
          rw [Rat.mul_assoc (C.pi x), Rat.mul_assoc (C.pi x), hneg, rat_neg_mul_neg]
        · have heq : g x = m := Rat.le_antisymm (Rat.not_lt.mp h1) (Rat.not_lt.mp h2)
          have h0 : g x - m = 0 := by rw [heq, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
          rw [if_neg h1, if_neg h2, h0, Rat.mul_zero, Rat.add_zero]
    rw [hsplit_sq]
    have hexpand : finSumRat N (fun x => C.pi x * (g x - m) * (g x - m)) =
        variance C f + m * m := by
      have hterm : ∀ x, C.pi x * (g x - m) * (g x - m) =
          C.pi x * g x * g x - 2 * m * (C.pi x * g x) + C.pi x * (m * m) := by
        intro x
        have hsq : (g x - m) * (g x - m) = g x * g x - 2 * m * g x + m * m :=
          rat_sq_sub_expand (g x) m
        rw [Rat.mul_assoc, hsq, Rat.mul_add, rat_mul_sub, ← Rat.mul_assoc (C.pi x) (g x)]
        congr 1; congr 1
        rw [← Rat.mul_assoc, Rat.mul_comm (C.pi x) (2 * m), Rat.mul_assoc (2 * m)]
      rw [finSumRat_congr hterm, finSumRat_add, finSumRat_sub, finSumRat_mul_left,
          finSumRat_mul_right, C.pi_sum, Rat.one_mul]
      have hgm : finSumRat N (fun x => C.pi x * g x) = 0 := hg_mean
      rw [hgm, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      rfl
    rw [hexpand]
    have h1 := Rat.add_le_add_left (c := variance C f).mpr (rat_sq_nonneg m)
    rw [Rat.add_zero] at h1
    exact h1
  -- Dirichlet bound: `dirichletForm C hp + dirichletForm C hm ≤ dirichletForm C f`
  have hdir_le : dirichletForm C hp + dirichletForm C hm ≤ dirichletForm C f := by
    unfold dirichletForm
    rw [← Rat.mul_add]
    apply Rat.mul_le_mul_of_nonneg_left _ rat_half_nonneg
    rw [← finSumRat_add]
    apply finSumRat_le; intro x
    rw [← finSumRat_add]
    apply finSumRat_le; intro y
    have hdiff_fg : f x - f y = g x - g y := by
      dsimp only [g]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_neg, rat_add4 (f x) (-mu) (-f y) mu,
          Rat.neg_add_cancel, Rat.add_zero]
    rw [hdiff_fg, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_add]
    apply Rat.mul_le_mul_of_nonneg_left _ (ergodicFlow_nonneg C x y)
    -- Pointwise: `(hp x - hp y)^2 + (hm x - hm y)^2 ≤ (g x - g y)^2`
    -- Since `g x - m = hp x - hm x`, we have `g x - g y = (hp x - hp y) - (hm x - hm y)`,
    -- so `(g x - g y)^2 - ((hp x - hp y)^2 + (hm x - hm y)^2) = 2 * (hp x * hm y + hp y * hm x) ≥ 0`!
    have hdecomp : ∀ z, g z - m = hp z - hm z := by
      intro z; dsimp only [hp, hm]
      by_cases h1 : m < g z
      · have h2 : ¬ (g z < m) := Rat.not_lt.mpr (Rat.le_of_lt h1)
        rw [if_pos h1, if_neg h2]
        rw [Rat.sub_eq_add_neg (g z - m) 0, Rat.neg_zero, Rat.add_zero]
      · by_cases h2 : g z < m
        · rw [if_neg h1, if_pos h2]
          rw [Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg m, Rat.neg_add, Rat.neg_neg,
              Rat.add_comm, ← Rat.sub_eq_add_neg]
        · have heq : g z = m := Rat.le_antisymm (Rat.not_lt.mp h1) (Rat.not_lt.mp h2)
          rw [if_neg h1, if_neg h2, heq, Rat.sub_eq_add_neg, Rat.add_neg_cancel, Rat.sub_eq_add_neg,
              Rat.neg_zero, Rat.add_zero]
    have hprod_zero : ∀ z, hp z * hm z = 0 := by
      intro z; dsimp only [hp, hm]
      by_cases h1 : m < g z
      · have h2 : ¬ (g z < m) := Rat.not_lt.mpr (Rat.le_of_lt h1)
        rw [if_pos h1, if_neg h2, Rat.mul_zero]
      · rw [if_neg h1, Rat.zero_mul]
    have hgxy : g x - g y = (hp x - hp y) - (hm x - hm y) := by
      have h1 : g x - g y = (g x - m) - (g y - m) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.neg_add, Rat.neg_neg, rat_add4 (g x) (-m) (-g y) m,
            Rat.neg_add_cancel, Rat.add_zero]
      rw [h1, hdecomp x, hdecomp y]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_neg]
      exact rat_add4 (hp x) (-hm x) (-hp y) (hm y)
    have hcross : (hp x - hp y) * (hm x - hm y) = -(hp x * hm y + hp y * hm x) := by
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, hprod_zero x, hprod_zero y]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.zero_add,
          Rat.neg_zero, Rat.add_zero, Rat.neg_add, Rat.add_comm]
    rw [hgxy]
    apply rat_le_of_sub_nonneg
    have hdiff_id : ((hp x - hp y) - (hm x - hm y)) * ((hp x - hp y) - (hm x - hm y)) -
        ((hp x - hp y) * (hp x - hp y) + (hm x - hm y) * (hm x - hm y)) =
        2 * (hp x * hm y + hp y * hm x) := by
      rw [rat_sq_sub_minus_sum_sq (hp x - hp y) (hm x - hm y), hcross, Rat.mul_neg, Rat.neg_neg]
    rw [hdiff_id]
    exact Rat.mul_nonneg (Rat.le_of_lt rat_two_pos)
      (rat_add_nonneg (Rat.mul_nonneg (hp_nn x) (hm_nn y)) (Rat.mul_nonneg (hp_nn y) (hm_nn x)))
  -- Final assembly
  have hcoef_nn : 0 ≤ Phi * Phi / 2 := rat_div_nonneg (Rat.mul_nonneg hPhi hPhi) (Rat.le_of_lt rat_two_pos)
  calc (Phi * Phi / 2) * variance C f
      ≤ (Phi * Phi / 2) * (finSumRat N (fun x => C.pi x * hp x * hp x) +
          finSumRat N (fun x => C.pi x * hm x * hm x)) :=
        Rat.mul_le_mul_of_nonneg_left hvar_le hcoef_nn
    _ = (Phi * Phi / 2) * finSumRat N (fun x => C.pi x * hp x * hp x) +
          (Phi * Phi / 2) * finSumRat N (fun x => C.pi x * hm x * hm x) := Rat.mul_add _ _ _
    _ ≤ dirichletForm C hp + dirichletForm C hm := rat_le_add_le hbp hbm
    _ ≤ dirichletForm C f := hdir_le


/-! ## 4. Part 3: General $n$-Fold Coordinate-Update Product Chain & Congestion Tensorization -/

private theorem finSumRat_add_split (A B : Nat) (f : Fin (A + B) → Rat) :
    finSumRat (A + B) f =
      finSumRat A (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩) +
      finSumRat B (fun j => f ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩) := by
  induction B with
  | zero =>
    simp only [Nat.add_zero, finSumRat, Rat.add_zero]
    apply finSumRat_congr; intro i; rfl
  | succ b ih =>
    change finSumRat ((A + b) + 1) f = _
    simp only [finSumRat]
    rw [ih (fun i => f i.castSucc), Rat.add_assoc]
    rfl

private theorem finSumRat_mul_split (A B : Nat) (f : Fin (A * B) → Rat) :
    finSumRat (A * B) f =
      finSumRat B (fun q => finSumRat A (fun r =>
        f ⟨r.val + q.val * A, by
          have hr := r.isLt
          have hq := q.isLt
          calc r.val + q.val * A < A + q.val * A := Nat.add_lt_add_right hr _
            _ = (q.val + 1) * A := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            _ ≤ B * A := Nat.mul_le_mul_right A hq
            _ = A * B := Nat.mul_comm B A⟩)) := by
  induction B with
  | zero =>
    simp only [Nat.mul_zero, finSumRat]
  | succ b ih =>
    have hmul : A * (b + 1) = A * b + A := Nat.mul_succ A b
    have h1 : finSumRat (A * (b + 1)) f =
        finSumRat (A * b + A) (fun i => f ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hmul.symm⟩) := by
      cases hmul
      rfl
    rw [h1, finSumRat_add_split (A * b) A]
    simp only [finSumRat]
    rw [ih]
    congr 1
    apply finSumRat_congr; intro r
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm b A, Nat.add_comm]

private theorem finProdRat_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finProdRat n f = finProdRat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finProdRat]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finProdRat_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finProdRat n f := by
  induction n with
  | zero => exact Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))
  | succ k ih =>
    simp only [finProdRat]
    exact Rat.mul_nonneg (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

private theorem finProdRat_pos {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 < f i) :
    0 < finProdRat n f := by
  induction n with
  | zero => exact Rat.natCast_pos.mpr (by omega : 0 < 1)
  | succ k ih =>
    simp only [finProdRat]
    exact Rat.mul_pos (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

private theorem finProdRat_split_at {n : Nat} (i₀ : Fin n) (f : Fin n → Rat) :
    finProdRat n f = f i₀ * finProdRat n (fun j => if j = i₀ then 1 else f j) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    simp only [finProdRat]
    by_cases hlast : i₀.val = k
    · have heq : i₀ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst heq
      rw [if_pos rfl, Rat.mul_one, Rat.mul_comm]
      congr 1
      apply finProdRat_congr; intro j
      have hne : j.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; have := j.isLt; omega
      rw [if_neg hne]
    · have hlt : i₀.val < k := by have := i₀.isLt; omega
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i₀ := fun h =>
        hlast (congrArg Fin.val h).symm
      rw [if_neg hne_last]
      have hih := ih ⟨i₀.val, hlt⟩ (fun j => f j.castSucc)
      have hcast : (⟨i₀.val, hlt⟩ : Fin k).castSucc = i₀ := Fin.ext rfl
      rw [hcast] at hih
      rw [hih, Rat.mul_assoc]
      congr 1; congr 1
      apply finProdRat_congr; intro j
      by_cases hj : j = ⟨i₀.val, hlt⟩
      · have hj' : j.castSucc = i₀ := Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hj)
        rw [if_pos hj, if_pos hj']
      · have hj' : j.castSucc ≠ i₀ := fun h => hj (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
        rw [if_neg hj, if_neg hj']

private theorem finProdRat_mul {n : Nat} (f g : Fin n → Rat) :
    finProdRat n (fun i => f i * g i) = finProdRat n f * finProdRat n g := by
  induction n with
  | zero => simp only [finProdRat, Rat.mul_one]
  | succ k ih =>
    simp only [finProdRat, ih]
    exact rat_mul4 _ _ _ _

/-- Construct a `Fin (M ^ n)` from its base-`M` digits `d : Fin n → Fin M`. -/
private def fromDigits (M : Nat) (hM : 0 < M) : (n : Nat) → (Fin n → Fin M) → Fin (M ^ n)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, d =>
    let lo := fromDigits M hM k (fun i => d i.castSucc)
    let hi := d ⟨k, Nat.lt_succ_self k⟩
    ⟨lo.val + hi.val * M ^ k, by
      have hlo := lo.isLt
      have hhi := hi.isLt
      calc lo.val + hi.val * M ^ k < M ^ k + hi.val * M ^ k := Nat.add_lt_add_right hlo _
        _ = (hi.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hhi
        _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem baseDigit_fromDigits (M : Nat) (hM : 0 < M) (n : Nat) (d : Fin n → Fin M) (j : Fin n) :
    baseDigit M n hM (fromDigits M hM n d) j = d j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    apply Fin.ext
    unfold baseDigit fromDigits
    dsimp only
    let lo := fromDigits M hM k (fun i => d i.castSucc)
    let hi := d ⟨k, Nat.lt_succ_self k⟩
    have hpow_pos : 0 < M ^ k := Nat.pow_pos hM
    by_cases hlast : j.val = k
    · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hjeq]
      dsimp only
      rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt lo.isLt, Nat.zero_add,
          Nat.mod_eq_of_lt hi.isLt]
    · have hlt : j.val < k := by have := j.isLt; omega
      have hpow_j_pos : 0 < M ^ j.val := Nat.pow_pos hM
      have hsplit : k = j.val + (k - j.val) := (Nat.add_sub_cancel' (Nat.le_of_lt hlt)).symm
      have hpow_eq : M ^ k = M ^ (k - j.val) * M ^ j.val := by
        rw [Nat.mul_comm, ← Nat.pow_add, ← hsplit]
      have hdiv : (lo.val + hi.val * M ^ k) / M ^ j.val =
          lo.val / M ^ j.val + hi.val * M ^ (k - j.val) := by
        have hstep : hi.val * M ^ k = (hi.val * M ^ (k - j.val)) * M ^ j.val := by
          rw [hpow_eq, Nat.mul_assoc]
        rw [hstep, Nat.add_mul_div_right _ _ hpow_j_pos]
      have hksub : 1 ≤ k - j.val := by omega
      have hmulM : M ∣ M ^ (k - j.val) := by
        have h1 : k - j.val = (k - j.val - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        exact Nat.dvd_mul_left M _
      obtain ⟨q, hq⟩ := hmulM
      rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_comm (hi.val) M, Nat.mul_assoc M,
          Nat.add_mul_mod_self_left]
      have hih := congrArg Fin.val (ih (fun i => d i.castSucc) ⟨j.val, hlt⟩)
      unfold baseDigit at hih
      dsimp only at hih
      have hcast : (⟨j.val, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
      rw [hcast] at hih
      exact hih

private theorem baseDigit_ext (M n : Nat) (hM : 0 < M) {x y : Fin (M ^ n)}
    (h : ∀ j : Fin n, baseDigit M n hM x j = baseDigit M n hM y j) : x = y := by
  have hrec : ∀ (k : Nat) (a b : Fin (M ^ k)),
      (∀ j : Fin k, baseDigit M k hM a j = baseDigit M k hM b j) → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b _
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt; simp at ha hb; omega
    | succ k ih =>
      intro a b hab
      have hpow_pos : 0 < M ^ k := Nat.pow_pos hM
      have ha_div : a.val / M ^ k < M := by
        have ha : a.val < M ^ k * M := Nat.lt_of_lt_of_eq a.isLt (Nat.pow_succ M k)
        exact Nat.div_lt_of_lt_mul ha
      have hb_div : b.val / M ^ k < M := by
        have hb : b.val < M ^ k * M := Nat.lt_of_lt_of_eq b.isLt (Nat.pow_succ M k)
        exact Nat.div_lt_of_lt_mul hb
      have htop : a.val / M ^ k = b.val / M ^ k := by
        have hlast := congrArg Fin.val (hab ⟨k, Nat.lt_succ_self k⟩)
        unfold baseDigit at hlast; dsimp only at hlast
        rw [Nat.mod_eq_of_lt ha_div, Nat.mod_eq_of_lt hb_div] at hlast
        exact hlast
      have hlo : (⟨a.val % M ^ k, Nat.mod_lt _ hpow_pos⟩ : Fin (M ^ k)) =
          ⟨b.val % M ^ k, Nat.mod_lt _ hpow_pos⟩ := by
        apply ih
        intro j
        apply Fin.ext
        unfold baseDigit; dsimp only
        have hlt : j.val < k := j.isLt
        have hpow_j_pos : 0 < M ^ j.val := Nat.pow_pos hM
        have hsplit : k = j.val + (k - j.val) := (Nat.add_sub_cancel' (Nat.le_of_lt hlt)).symm
        have hpow_eq : M ^ k = M ^ (k - j.val) * M ^ j.val := by
          rw [Nat.mul_comm, ← Nat.pow_add, ← hsplit]
        have hmod_div : ∀ z : Nat, (z % M ^ k) / M ^ j.val % M = (z / M ^ j.val) % M := by
          intro z
          have hdecomp : z = z % M ^ k + (z / M ^ k) * M ^ k := by
            have := Nat.div_add_mod z (M ^ k); rw [Nat.mul_comm, Nat.add_comm] at this; exact this.symm
          have hdiv : z / M ^ j.val = (z % M ^ k) / M ^ j.val + (z / M ^ k) * M ^ (k - j.val) := by
            conv_lhs => rw [hdecomp]
            rw [hpow_eq, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpow_j_pos]
          have h1 : k - j.val = (k - j.val - 1) + 1 := by omega
          have hmulM : M ∣ M ^ (k - j.val) := by rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left M _
          obtain ⟨q, hq⟩ := hmulM
          rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_comm (z / M ^ k) M, Nat.mul_assoc M,
              Nat.add_mul_mod_self_left]
        rw [hmod_div a.val, hmod_div b.val]
        have hj := congrArg Fin.val (hab j.castSucc)
        unfold baseDigit at hj; dsimp only [Fin.val_castSucc] at hj
        exact hj
      have hlo_val : a.val % M ^ k = b.val % M ^ k := congrArg Fin.val hlo
      apply Fin.ext
      have ha_eq := Nat.div_add_mod a.val (M ^ k)
      have hb_eq := Nat.div_add_mod b.val (M ^ k)
      rw [← ha_eq, ← hb_eq, htop, hlo_val]
  exact hrec n x y h

/-- Replace coordinate `i` of `x : Fin (M ^ n)` with `d : Fin M`. -/
private def setBaseDigit (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n)) (i : Fin n) (d : Fin M) :
    Fin (M ^ n) :=
  fromDigits M hM n (fun j => if j = i then d else baseDigit M n hM x j)

private theorem baseDigit_setBaseDigit_eq (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n))
    (i : Fin n) (d : Fin M) :
    baseDigit M n hM (setBaseDigit M n hM x i d) i = d := by
  unfold setBaseDigit
  rw [baseDigit_fromDigits, if_pos rfl]

private theorem baseDigit_setBaseDigit_ne (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n))
    (i j : Fin n) (d : Fin M) (hne : j ≠ i) :
    baseDigit M n hM (setBaseDigit M n hM x i d) j = baseDigit M n hM x j := by
  unfold setBaseDigit
  rw [baseDigit_fromDigits, if_neg hne]

private theorem setBaseDigit_self (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n)) (i : Fin n) :
    setBaseDigit M n hM x i (baseDigit M n hM x i) = x := by
  apply baseDigit_ext M n hM
  intro j
  by_cases h : j = i
  · subst h; exact baseDigit_setBaseDigit_eq M n hM x j _
  · exact baseDigit_setBaseDigit_ne M n hM x i j _ h

private theorem setBaseDigit_eq_iff (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n)) (i : Fin n) (d : Fin M) :
    y = setBaseDigit M n hM x i d ↔
      (∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j) ∧
      baseDigit M n hM y i = d := by
  constructor
  · intro h; subst h
    exact ⟨fun j hne => (baseDigit_setBaseDigit_ne M n hM x i j d hne).symm,
           baseDigit_setBaseDigit_eq M n hM x i d⟩
  · rintro ⟨hother, hi⟩
    apply baseDigit_ext M n hM
    intro j
    by_cases hji : j = i
    · subst hji; rw [hi, baseDigit_setBaseDigit_eq]
    · rw [baseDigit_setBaseDigit_ne M n hM x i j d hji, hother j hji]

/-- Sum over all `y : Fin (M ^ n)` agreeing with `x` outside coordinate `i`. -/
private theorem finSumRat_coord_slice (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n)) (i : Fin n)
    (g : Fin M → Rat) :
    finSumRat (M ^ n) (fun y =>
      if ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
      then g (baseDigit M n hM y i) else 0) =
    finSumRat M g := by
  have h1 : finSumRat (M ^ n) (fun y =>
        if ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
        then g (baseDigit M n hM y i) else 0) =
      finSumRat (M ^ n) (fun y => finSumRat M (fun d =>
        if y = setBaseDigit M n hM x i d then g d else 0)) := by
    apply finSumRat_congr; intro y
    by_cases hslice : ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
    · rw [if_pos hslice]
      have hcong : finSumRat M (fun d => if y = setBaseDigit M n hM x i d then g d else 0) =
          finSumRat M (fun d => if d = baseDigit M n hM y i then g (baseDigit M n hM y i) else 0) := by
        apply finSumRat_congr; intro d
        by_cases hd : d = baseDigit M n hM y i
        · have hy : y = setBaseDigit M n hM x i d :=
            (setBaseDigit_eq_iff M n hM x y i d).mpr ⟨hslice, hd.symm⟩
          rw [if_pos hy, if_pos hd, hd]
        · have hy : y ≠ setBaseDigit M n hM x i d := fun heq =>
            hd ((setBaseDigit_eq_iff M n hM x y i d).mp heq).2.symm
          rw [if_neg hy, if_neg hd]
      rw [hcong, finSumRat_ite_eq]
    · rw [if_neg hslice]
      symm
      trans (finSumRat M (fun _ => 0))
      · apply finSumRat_congr; intro d
        have hy : y ≠ setBaseDigit M n hM x i d := fun heq =>
          hslice ((setBaseDigit_eq_iff M n hM x y i d).mp heq).1
        rw [if_neg hy]
      · exact finSumRat_zero M
  rw [h1, finSumRat_swap]
  apply finSumRat_congr; intro d
  exact finSumRat_ite_eq (setBaseDigit M n hM x i d) (g d)

/-- Factorization of a product-form sum over `Fin (M ^ n)`:
`∑_{x : Fin (M ^ n)} ∏_{i : Fin n} f i (x_i) = ∏_{i : Fin n} ∑_{d : Fin M} f i d`. -/
private theorem finSumRat_prod_digits (M : Nat) (hM : 0 < M) :
    ∀ (n : Nat) (f : Fin n → Fin M → Rat),
      finSumRat (M ^ n) (fun x => finProdRat n (fun i => f i (baseDigit M n hM x i))) =
      finProdRat n (fun i => finSumRat M (fun d => f i d)) := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [Nat.pow_zero, finSumRat, finProdRat, Rat.zero_add]
  | succ k ih =>
    intro f
    have hpow : M ^ (k + 1) = M ^ k * M := Nat.pow_succ M k
    have h1 : finSumRat (M ^ (k + 1)) (fun x => finProdRat (k + 1) (fun i => f i (baseDigit M (k + 1) hM x i))) =
        finSumRat (M ^ k * M) (fun x =>
          finProdRat (k + 1) (fun i => f i (baseDigit M (k + 1) hM ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hpow.symm⟩ i))) := by
      cases hpow; rfl
    rw [h1, finSumRat_mul_split (M ^ k) M]
    simp only [finProdRat]
    have hpow_pos : 0 < M ^ k := Nat.pow_pos hM
    have hinner : ∀ (q : Fin M),
        finSumRat (M ^ k) (fun r =>
          finProdRat k (fun i => f i.castSucc (baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ i.castSucc)) *
          f ⟨k, Nat.lt_succ_self k⟩ (baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ ⟨k, Nat.lt_succ_self k⟩)) =
        finProdRat k (fun i => finSumRat M (fun d => f i.castSucc d)) * f ⟨k, Nat.lt_succ_self k⟩ q := by
      intro q
      have hcong : ∀ (r : Fin (M ^ k)),
          finProdRat k (fun i => f i.castSucc (baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ i.castSucc)) *
          f ⟨k, Nat.lt_succ_self k⟩ (baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ ⟨k, Nat.lt_succ_self k⟩) =
          finProdRat k (fun i => f i.castSucc (baseDigit M k hM r i)) * f ⟨k, Nat.lt_succ_self k⟩ q := by
        intro r
        have htop : baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ ⟨k, Nat.lt_succ_self k⟩ = q := by
          apply Fin.ext; unfold baseDigit; dsimp only
          rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt r.isLt, Nat.zero_add,
              Nat.mod_eq_of_lt q.isLt]
        have hlo : ∀ i : Fin k, baseDigit M (k + 1) hM
            ⟨r.val + q.val * M ^ k, by
              have hr := r.isLt; have hq := q.isLt
              calc r.val + q.val * M ^ k < M ^ k + q.val * M ^ k := Nat.add_lt_add_right hr _
                _ = (q.val + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hq
                _ = M ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ i.castSucc =
            baseDigit M k hM r i := by
          intro i; apply Fin.ext; unfold baseDigit; dsimp only [Fin.val_castSucc]
          have hlt : i.val < k := i.isLt
          have hpow_i_pos : 0 < M ^ i.val := Nat.pow_pos hM
          have hsplit : k = i.val + (k - i.val) := (Nat.add_sub_cancel' (Nat.le_of_lt hlt)).symm
          have hpow_eq : M ^ k = M ^ (k - i.val) * M ^ i.val := by
            rw [Nat.mul_comm, ← Nat.pow_add, ← hsplit]
          have hdiv : (r.val + q.val * M ^ k) / M ^ i.val =
              r.val / M ^ i.val + q.val * M ^ (k - i.val) := by
            have hstep : q.val * M ^ k = (q.val * M ^ (k - i.val)) * M ^ i.val := by
              rw [hpow_eq, Nat.mul_assoc]
            rw [hstep, Nat.add_mul_div_right _ _ hpow_i_pos]
          have h1 : k - i.val = (k - i.val - 1) + 1 := by omega
          have hmulM : M ∣ M ^ (k - i.val) := by rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left M _
          obtain ⟨t, ht⟩ := hmulM
          rw [hdiv, ht, ← Nat.mul_assoc, Nat.mul_comm q.val M, Nat.mul_assoc M,
              Nat.add_mul_mod_self_left]
        rw [htop]
        congr 1
        apply finProdRat_congr; intro i; rw [hlo i]
      rw [finSumRat_congr hcong, finSumRat_mul_right, ih (fun i => f i.castSucc)]
    rw [finSumRat_congr hinner, finSumRat_mul_left]

private theorem finProdRat_one (n : Nat) : finProdRat n (fun _ => (1 : Rat)) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finProdRat, ih, Rat.mul_one]

/-- Construct the $n$-fold coordinate-update product chain `Cprod : ReversibleChain (M ^ n)`. -/
private def mkProdChain (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M) :
    ReversibleChain (M ^ n) where
  K := prodKernel M n hM C.K
  pi := prodPi M n hM C.pi
  pi_nonneg := fun x => finProdRat_nonneg (fun i => C.pi_nonneg (baseDigit M n hM x i))
  pi_sum := by
    unfold prodPi
    rw [finSumRat_prod_digits M hM n (fun _ => C.pi)]
    trans (finProdRat n (fun _ => (1 : Rat)))
    · apply finProdRat_congr; intro _; exact C.pi_sum
    · exact finProdRat_one n
  K_nonneg := fun x y => by
    unfold prodKernel
    have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
    apply Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))) (Rat.le_of_lt hn_pos))
    apply finSumRat_nonneg; intro i
    by_cases h : ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
    · rw [if_pos h]; exact C.K_nonneg _ _
    · rw [if_neg h]; exact Rat.le_refl
  K_row_sum := fun x => by
    unfold prodKernel
    rw [finSumRat_mul_left, finSumRat_swap]
    have hinner : ∀ i : Fin n,
        finSumRat (M ^ n) (fun y =>
          if ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
          then C.K (baseDigit M n hM x i) (baseDigit M n hM y i) else 0) = 1 := by
      intro i
      rw [finSumRat_coord_slice M n hM x i (fun d => C.K (baseDigit M n hM x i) d)]
      exact C.K_row_sum (baseDigit M n hM x i)
    rw [finSumRat_congr hinner, finSumRat_const, Rat.mul_one]
    have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
    exact rat_div_mul_cancel (rat_ne_zero_of_pos hn_pos)
  reversible := fun x y => by
    unfold prodKernel prodPi
    have hpull : ∀ (a b c : Rat), a * (b * c) = b * (a * c) := fun a b c => by
      rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
    rw [hpull (finProdRat n (fun i => C.pi (baseDigit M n hM x i))),
        hpull (finProdRat n (fun i => C.pi (baseDigit M n hM y i)))]
    congr 1
    rw [← finSumRat_mul_left, ← finSumRat_mul_left]
    apply finSumRat_congr; intro i
    by_cases h : ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
    · have h' : ∀ j : Fin n, j ≠ i → baseDigit M n hM y j = baseDigit M n hM x j :=
        fun j hj => (h j hj).symm
      rw [if_pos h, if_pos h']
      rw [finProdRat_split_at i (fun j => C.pi (baseDigit M n hM x j)),
          finProdRat_split_at i (fun j => C.pi (baseDigit M n hM y j))]
      have hrest : finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM x j)) =
          finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM y j)) := by
        apply finProdRat_congr; intro j
        by_cases hji : j = i
        · rw [if_pos hji, if_pos hji]
        · rw [if_neg hji, if_neg hji, h j hji]
      rw [hrest, Rat.mul_comm (C.pi (baseDigit M n hM x i)), Rat.mul_assoc,
          Rat.mul_comm (C.pi (baseDigit M n hM y i)), Rat.mul_assoc]
      congr 1
      exact C.reversible (baseDigit M n hM x i) (baseDigit M n hM y i)
    · have h' : ¬ (∀ j : Fin n, j ≠ i → baseDigit M n hM y j = baseDigit M n hM x j) :=
        fun hc => h (fun j hj => (hc j hj).symm)
      rw [if_neg h, if_neg h', Rat.mul_zero, Rat.mul_zero]

/-! ### Path Concatenation & Coordinate-Fixing Product Canonical Paths -/

private def pathConcat {N : Nat} : List (Fin N) → List (Fin N) → List (Fin N)
  | [], q => q
  | [_], q => q
  | a :: b :: rest, q => a :: pathConcat (b :: rest) q

private theorem isChainPath_concat {N : Nat} {C : ReversibleChain N} {a b c : Fin N}
    {p q : List (Fin N)} (hp : IsChainPath C a b p) (hq : IsChainPath C b c q) :
    IsChainPath C a c (pathConcat p q) := by
  induction p generalizing a with
  | nil => exact False.elim hp
  | cons v rest ih =>
    cases rest with
    | nil =>
      rcases hp with ⟨rfl, rfl⟩
      exact hq
    | cons w rest' =>
      rcases hp with ⟨rfl, hfl, htail⟩
      have hrec := ih htail
      -- `pathConcat (v :: w :: rest') q = v :: pathConcat (w :: rest') q`
      -- Need `pathConcat (w :: rest') q` to start with `w`
      have hhead : ∀ (x y : Fin N) (l : List (Fin N)), IsChainPath C x y l →
          ∃ r, l = x :: r := by
        intro x y l hl
        cases l with
        | nil => exact False.elim hl
        | cons u us =>
          cases us with
          | nil => exact ⟨[], by rw [hl.1]⟩
          | cons u2 us2 => exact ⟨u2 :: us2, by rw [hl.1]⟩
      obtain ⟨r, hr⟩ := hhead w c (pathConcat (w :: rest') q) hrec
      simp only [pathConcat]
      rw [hr] at hrec ⊢
      exact ⟨rfl, hfl, hrec⟩

private theorem edgeInPath_concat {N : Nat} {C : ReversibleChain N} {a b c u v : Fin N}
    {p q : List (Fin N)} (hp : IsChainPath C a b p) (hq : IsChainPath C b c q)
    (hin : edgeInPath u v (pathConcat p q) = true) :
    edgeInPath u v p = true ∨ edgeInPath u v q = true := by
  induction p generalizing a with
  | nil => exact False.elim hp
  | cons x rest ih =>
    cases rest with
    | nil => exact Or.inr hin
    | cons y rest' =>
      rcases hp with ⟨rfl, _, htail⟩
      have hhead : ∀ (x0 y0 : Fin N) (l : List (Fin N)), IsChainPath C x0 y0 l →
          ∃ r, l = x0 :: r := by
        intro x0 y0 l hl
        cases l with
        | nil => exact False.elim hl
        | cons z zs =>
          cases zs with
          | nil => exact ⟨[], by rw [hl.1]⟩
          | cons z2 zs2 => exact ⟨z2 :: zs2, by rw [hl.1]⟩
      have hrec_valid := isChainPath_concat htail hq
      obtain ⟨r, hr⟩ := hhead y c (pathConcat (y :: rest') q) hrec_valid
      simp only [pathConcat] at hin
      rw [hr] at hin
      simp only [edgeInPath, Bool.or_eq_true] at hin ⊢
      cases hin with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr htail_in =>
        rw [← hr] at htail_in
        cases ih htail htail_in with
        | inl hp' => exact Or.inl (Or.inr hp')
        | inr hq' => exact Or.inr hq'

/-- Hybrid state agreeing with `y` on coordinates `< k` and with `x` on coordinates `≥ k`. -/
private def hybridState (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n)) (k : Nat) : Fin (M ^ n) :=
  fromDigits M hM n (fun j => if j.val < k then baseDigit M n hM y j else baseDigit M n hM x j)

private theorem baseDigit_hybridState (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n)) (k : Nat) (j : Fin n) :
    baseDigit M n hM (hybridState M n hM x y k) j =
      if j.val < k then baseDigit M n hM y j else baseDigit M n hM x j := by
  unfold hybridState
  exact baseDigit_fromDigits M hM n _ j

private theorem hybridState_zero (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n)) :
    hybridState M n hM x y 0 = x := by
  apply baseDigit_ext M n hM; intro j
  rw [baseDigit_hybridState, if_neg (by omega)]

private theorem hybridState_full (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n)) :
    hybridState M n hM x y n = y := by
  apply baseDigit_ext M n hM; intro j
  rw [baseDigit_hybridState, if_pos j.isLt]

private theorem setBaseDigit_hybridState_eq (M n : Nat) (hM : 0 < M) (x y : Fin (M ^ n))
    (k : Nat) (hk : k < n) :
    setBaseDigit M n hM (hybridState M n hM x y k) ⟨k, hk⟩ (baseDigit M n hM y ⟨k, hk⟩) =
      hybridState M n hM x y (k + 1) := by
  apply baseDigit_ext M n hM; intro j
  by_cases hjk : j = ⟨k, hk⟩
  · subst hjk
    rw [baseDigit_setBaseDigit_eq, baseDigit_hybridState, if_pos (Nat.lt_succ_self k)]
  · rw [baseDigit_setBaseDigit_ne M n hM _ _ _ _ hjk, baseDigit_hybridState, baseDigit_hybridState]
    have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
    by_cases hlt : j.val < k
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]

/-- Build the coordinate-fixing product path from `hybridState x y k` to `y` by fixing coordinates `k, ..., n - 1`. -/
private def buildProdPath (M n : Nat) (hM : 0 < M) (paths : Fin M → Fin M → List (Fin M))
    (x y : Fin (M ^ n)) (k : Nat) : List (Fin (M ^ n)) :=
  if hlt : k < n then
    let i : Fin n := ⟨k, hlt⟩
    let curr := hybridState M n hM x y k
    let seg := (paths (baseDigit M n hM x i) (baseDigit M n hM y i)).map (setBaseDigit M n hM curr i)
    pathConcat seg (buildProdPath M n hM paths x y (k + 1))
  else
    [y]
termination_by n - k
decreasing_by omega

private theorem isChainPath_lift (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (hpi_pos : ∀ z : Fin M, 0 < C.pi z)
    (curr : Fin (M ^ n)) (i : Fin n) {a b : Fin M} {p : List (Fin M)}
    (hp : IsChainPath C a b p) :
    IsChainPath (mkProdChain M n hM hn C)
      (setBaseDigit M n hM curr i a) (setBaseDigit M n hM curr i b)
      (p.map (setBaseDigit M n hM curr i)) := by
  induction p generalizing a with
  | nil => exact False.elim hp
  | cons v rest ih =>
    cases rest with
    | nil =>
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | cons w rest' =>
      rcases hp with ⟨rfl, hfl, htail⟩
      simp only [List.map_cons]
      refine ⟨rfl, ?_, ih htail⟩
      -- Show `0 < ergodicFlow (mkProdChain ...) (setBaseDigit curr i v) (setBaseDigit curr i w)`
      unfold ergodicFlow mkProdChain prodKernel prodPi
      dsimp only
      have hK_pos : 0 < C.K v w := by
        unfold ergodicFlow at hfl
        rw [← Rat.not_le] at hfl ⊢
        intro hle
        have hK0 : C.K v w = 0 := Rat.le_antisymm hle (C.K_nonneg v w)
        rw [hK0, Rat.mul_zero] at hfl
        exact hfl Rat.le_refl
      have hprod_pos : 0 < finProdRat n (fun j => C.pi (baseDigit M n hM (setBaseDigit M n hM curr i v) j)) :=
        finProdRat_pos (fun j => hpi_pos _)
      have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
      have h1n_pos : (0 : Rat) < (1 : Rat) / (n : Rat) :=
        rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1)) hn_pos
      apply Rat.mul_pos hprod_pos
      apply Rat.mul_pos h1n_pos
      have hterm_le : C.K v w ≤ finSumRat n (fun j =>
            if ∀ r : Fin n, r ≠ j →
              baseDigit M n hM (setBaseDigit M n hM curr i v) r =
              baseDigit M n hM (setBaseDigit M n hM curr i w) r
            then C.K (baseDigit M n hM (setBaseDigit M n hM curr i v) j)
                     (baseDigit M n hM (setBaseDigit M n hM curr i w) j)
            else 0) := by
        have hnn : ∀ j : Fin n, 0 ≤
            (if ∀ r : Fin n, r ≠ j →
              baseDigit M n hM (setBaseDigit M n hM curr i v) r =
              baseDigit M n hM (setBaseDigit M n hM curr i w) r
            then C.K (baseDigit M n hM (setBaseDigit M n hM curr i v) j)
                     (baseDigit M n hM (setBaseDigit M n hM curr i w) j)
            else 0) := by
          intro j
          by_cases h : ∀ r : Fin n, r ≠ j →
              baseDigit M n hM (setBaseDigit M n hM curr i v) r =
              baseDigit M n hM (setBaseDigit M n hM curr i w) r
          · rw [if_pos h]; exact C.K_nonneg _ _
          · rw [if_neg h]; exact Rat.le_refl
        have hsingle := finSumRat_single_le hnn i
        have hagree : ∀ r : Fin n, r ≠ i →
            baseDigit M n hM (setBaseDigit M n hM curr i v) r =
            baseDigit M n hM (setBaseDigit M n hM curr i w) r := by
          intro r hne
          rw [baseDigit_setBaseDigit_ne M n hM curr i r v hne,
              baseDigit_setBaseDigit_ne M n hM curr i r w hne]
        rw [if_pos hagree, baseDigit_setBaseDigit_eq, baseDigit_setBaseDigit_eq] at hsingle
        exact hsingle
      exact rat_lt_of_lt_of_le hK_pos hterm_le

private theorem isChainPath_buildProdPath (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (hpi_pos : ∀ z : Fin M, 0 < C.pi z)
    (paths : Fin M → Fin M → List (Fin M)) (hpaths : ∀ a b, IsChainPath C a b (paths a b))
    (x y : Fin (M ^ n)) (k : Nat) (hk : k ≤ n) :
    IsChainPath (mkProdChain M n hM hn C) (hybridState M n hM x y k) y
      (buildProdPath M n hM paths x y k) := by
  unfold buildProdPath
  split
  · rename_i hlt
    let i : Fin n := ⟨k, hlt⟩
    let curr := hybridState M n hM x y k
    have hstart : setBaseDigit M n hM curr i (baseDigit M n hM x i) = curr := by
      have hx : baseDigit M n hM curr i = baseDigit M n hM x i := by
        dsimp only [curr, i]
        rw [baseDigit_hybridState, if_neg (Nat.lt_irrefl k)]
      rw [← hx, setBaseDigit_self]
    have hend : setBaseDigit M n hM curr i (baseDigit M n hM y i) = hybridState M n hM x y (k + 1) :=
      setBaseDigit_hybridState_eq M n hM x y k hlt
    have hseg := isChainPath_lift M n hM hn C hpi_pos curr i (hpaths (baseDigit M n hM x i) (baseDigit M n hM y i))
    rw [hstart, hend] at hseg
    exact isChainPath_concat hseg (isChainPath_buildProdPath M n hM hn C hpi_pos paths hpaths x y (k + 1) hlt)
  · rename_i hge
    have heq : k = n := by omega
    rw [heq]
    exact ⟨(hybridState_full M n hM x y).symm, rfl⟩
termination_by n - k

private theorem edgeInPath_map_setBaseDigit (M n : Nat) (hM : 0 < M) (curr u v : Fin (M ^ n))
    (i : Fin n) (p : List (Fin M))
    (hin : edgeInPath u v (p.map (setBaseDigit M n hM curr i)) = true) :
    (∀ j : Fin n, j ≠ i → baseDigit M n hM curr j = baseDigit M n hM u j) ∧
    (∀ j : Fin n, j ≠ i → baseDigit M n hM curr j = baseDigit M n hM v j) ∧
    edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i) p = true := by
  induction p with
  | nil => simp only [List.map_nil, edgeInPath] at hin; exact Bool.noConfusion hin
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.map_cons, List.map_nil, edgeInPath] at hin; exact Bool.noConfusion hin
    | cons b rest' =>
      simp only [List.map_cons, edgeInPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
      cases hin with
      | inl hab =>
        rcases hab with ⟨hu, hv⟩
        subst hu; subst hv
        refine ⟨fun j hne => (baseDigit_setBaseDigit_ne M n hM curr i j a hne).symm,
                fun j hne => (baseDigit_setBaseDigit_ne M n hM curr i j b hne).symm,
                Or.inl ⟨?_, ?_⟩⟩
        · rw [baseDigit_setBaseDigit_eq]
        · rw [baseDigit_setBaseDigit_eq]
      | inr htail =>
        rcases ih htail with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, Or.inr h3⟩

private theorem edgeInPath_buildProdPath (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (hpi_pos : ∀ z : Fin M, 0 < C.pi z)
    (paths : Fin M → Fin M → List (Fin M)) (hpaths : ∀ a b, IsChainPath C a b (paths a b))
    (x y u v : Fin (M ^ n)) (k : Nat)
    (hin : edgeInPath u v (buildProdPath M n hM paths x y k) = true) :
    ∃ i : Fin n,
      (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
      (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
      (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
      edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
        (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true := by
  unfold buildProdPath at hin
  split at hin
  · rename_i hlt
    let i : Fin n := ⟨k, hlt⟩
    let curr := hybridState M n hM x y k
    have hstart : setBaseDigit M n hM curr i (baseDigit M n hM x i) = curr := by
      have hx : baseDigit M n hM curr i = baseDigit M n hM x i := by
        dsimp only [curr, i]; rw [baseDigit_hybridState, if_neg (Nat.lt_irrefl k)]
      rw [← hx, setBaseDigit_self]
    have hend : setBaseDigit M n hM curr i (baseDigit M n hM y i) = hybridState M n hM x y (k + 1) :=
      setBaseDigit_hybridState_eq M n hM x y k hlt
    have hseg := isChainPath_lift M n hM hn C hpi_pos curr i (hpaths (baseDigit M n hM x i) (baseDigit M n hM y i))
    rw [hstart, hend] at hseg
    have hrest := isChainPath_buildProdPath M n hM hn C hpi_pos paths hpaths x y (k + 1) hlt
    cases edgeInPath_concat hseg hrest hin with
    | inl hseg_in =>
      rcases edgeInPath_map_setBaseDigit M n hM curr u v i _ hseg_in with ⟨hcu, hcv, hed⟩
      refine ⟨i, fun j hne => (hcu j hne).symm.trans (hcv j hne), ?_, ?_, hed⟩
      · intro j hj
        have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hj
        have h1 := hcu j hne
        dsimp only [curr] at h1
        rw [baseDigit_hybridState, if_pos hj] at h1
        exact h1
      · intro j hj
        have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hj
        have h1 := hcu j hne
        dsimp only [curr] at h1
        have hjk : ¬ (j.val < k) := by dsimp only [i] at hj; omega
        rw [baseDigit_hybridState, if_neg hjk] at h1
        exact h1
    | inr hrest_in =>
      exact edgeInPath_buildProdPath M n hM hn C hpi_pos paths hpaths x y u v (k + 1) hrest_in
  · simp only [edgeInPath] at hin
    exact Bool.noConfusion hin
termination_by n - k

/-- Part 3: General $n$-fold coordinate-update product-chain reversibility & congestion tensorization. -/
private theorem part3_product_chain (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M) :
    ∃ Cprod : ReversibleChain (M ^ n),
      Cprod.K = prodKernel M n hM C.K ∧
      Cprod.pi = prodPi M n hM C.pi ∧
      (∀ (paths : Fin M → Fin M → List (Fin M)) (rho : Rat),
        HasCongestionBound C paths rho →
        ∃ prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)),
          HasCongestionBound Cprod prodPaths ((n : Rat) * rho) ∧
          (∀ S : Fin (M ^ n) → Bool, 0 < setMeasure Cprod S → setMeasure Cprod S ≤ 1 / 2 →
            (1 : Rat) / (2 * (n : Rat) * rho) ≤ cheegerRatio Cprod S)) := by
  let Cprod := mkProdChain M n hM hn C
  refine ⟨Cprod, rfl, rfl, ?_⟩
  intro paths rho ⟨hrho_pos, hpaths, hbound⟩
  have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have hnrho_pos : 0 < (n : Rat) * rho := Rat.mul_pos hn_pos hrho_pos
  by_cases hM1 : M = 1
  · -- Degenerate 1-state chain: `M ^ n = 1`, trivial single-vertex paths have 0 edge load
    let prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)) := fun x _ => [x]
    have hcong : HasCongestionBound Cprod prodPaths ((n : Rat) * rho) := by
      refine ⟨hnrho_pos, ?_, ?_⟩
      · intro x y
        have hxy : x = y := by
          apply Fin.ext
          have hpow1 : M ^ n = 1 := by rw [hM1, Nat.one_pow]
          have hx : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt hpow1
          have hy : y.val < 1 := Nat.lt_of_lt_of_eq y.isLt hpow1
          omega
        exact ⟨rfl, hxy⟩
      · intro u v hfl
        have hzero : edgeLoad Cprod prodPaths u v = 0 := by
          unfold edgeLoad prodPaths
          trans (finSumRat (M ^ n) (fun _ => 0))
          · apply finSumRat_congr; intro x
            trans (finSumRat (M ^ n) (fun _ => 0))
            · apply finSumRat_congr; intro y
              simp only [edgeInPath, Bool.false_eq_true, ↓reduceIte]
            · exact finSumRat_zero _
          · exact finSumRat_zero _
        rw [hzero]
        exact Rat.mul_nonneg (Rat.le_of_lt hnrho_pos) (Rat.le_of_lt hfl)
    refine ⟨prodPaths, hcong, fun S hpos hle => ?_⟩
    have h1 := part1_canonical_paths Cprod prodPaths ((n : Rat) * rho) hcong S hpos hle
    rw [← Rat.mul_assoc] at h1
    exact h1
  · -- Non-trivial case `M ≥ 2`: every state `z : Fin M` has `0 < C.pi z`
    have hpi_pos : ∀ z : Fin M, 0 < C.pi z := by
      intro z
      have hM2 : 2 ≤ M := by omega
      let w : Fin M := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, hM⟩
      have hzw : z ≠ w := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [w] at hv
        by_cases hz0 : z.val = 0
        · rw [if_pos hz0] at hv; dsimp only at hv; omega
        · rw [if_neg hz0] at hv; dsimp only at hv; exact hz0 hv
      have hp := hpaths z w
      cases hp_eq : paths z w with
      | nil => rw [hp_eq] at hp; exact False.elim hp
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hp_eq] at hp
          exact False.elim (hzw (hp.1.symm.trans hp.2))
        | cons b rest' =>
          rw [hp_eq] at hp
          have hfl : 0 < ergodicFlow C z b := hp.1 ▸ hp.2.1
          unfold ergodicFlow at hfl
          rw [← Rat.not_le] at hfl ⊢
          intro hle
          have hz0 : C.pi z = 0 := Rat.le_antisymm hle (C.pi_nonneg z)
          rw [hz0, Rat.zero_mul] at hfl
          exact hfl Rat.le_refl
    let prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)) :=
      fun x y => buildProdPath M n hM paths x y 0
    have hvalid : ∀ x y : Fin (M ^ n), IsChainPath Cprod x y (prodPaths x y) := by
      intro x y
      have h := isChainPath_buildProdPath M n hM hn C hpi_pos paths hpaths x y 0 (Nat.zero_le n)
      rw [hybridState_zero] at h
      exact h
    -- Congestion bound for all `(u, v)` with `0 < ergodicFlow Cprod u v`
    have hbound_prod : ∀ u v : Fin (M ^ n), 0 < ergodicFlow Cprod u v →
        edgeLoad Cprod prodPaths u v ≤ ((n : Rat) * rho) * ergodicFlow Cprod u v := by
      intro u v _
      -- Bound `edgeLoad Cprod prodPaths u v` by summing over the active coordinate `i : Fin n`
      have hpt : ∀ x y : Fin (M ^ n),
          (if edgeInPath u v (prodPaths x y) = true then Cprod.pi x * Cprod.pi y else 0) ≤
          finSumRat n (fun i =>
            if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
               (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
               (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
               edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                 (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
            then Cprod.pi x * Cprod.pi y else 0) := by
        intro x y
        have hnn : ∀ i : Fin n, 0 ≤
            (if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                  (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
             then Cprod.pi x * Cprod.pi y else 0) := by
          intro i
          split
          · exact Rat.mul_nonneg (Cprod.pi_nonneg x) (Cprod.pi_nonneg y)
          · exact Rat.le_refl
        cases hin : edgeInPath u v (prodPaths x y) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact finSumRat_nonneg hnn
        | true =>
          simp only [↓reduceIte]
          obtain ⟨i, h1, h2, h3, h4⟩ :=
            edgeInPath_buildProdPath M n hM hn C hpi_pos paths hpaths x y u v 0 hin
          have hsingle := finSumRat_single_le hnn i
          rw [if_pos ⟨h1, h2, h3, h4⟩] at hsingle
          exact hsingle
      have hsum_le : edgeLoad Cprod prodPaths u v ≤
          finSumRat n (fun i =>
            if ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j then
              finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
                if (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                   (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                   edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                     (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
                then Cprod.pi x * Cprod.pi y else 0))
            else 0) := by
        unfold edgeLoad
        have hstep1 : finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
              if edgeInPath u v (prodPaths x y) = true then Cprod.pi x * Cprod.pi y else 0)) ≤
            finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y => finSumRat n (fun i =>
              if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                 (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0))) :=
          finSumRat_le (fun x => finSumRat_le (fun y => hpt x y))
        have hswap1 : ∀ x, finSumRat (M ^ n) (fun y => finSumRat n (fun i =>
              if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                 (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0)) =
            finSumRat n (fun i => finSumRat (M ^ n) (fun y =>
              if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                 (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0)) := fun x => finSumRat_swap _
        have hstep1' : finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
              if edgeInPath u v (prodPaths x y) = true then Cprod.pi x * Cprod.pi y else 0)) ≤
            finSumRat n (fun i => finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
              if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                 (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0))) := by
          calc _ ≤ _ := hstep1
            _ = _ := by rw [finSumRat_congr hswap1, finSumRat_swap]
        apply Rat.le_trans hstep1'
        apply finSumRat_le; intro i
        by_cases huv : ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j
        · rw [if_pos huv]
          apply finSumRat_le; intro x
          apply finSumRat_le; intro y
          by_cases hcond :
              (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
              (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
              edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
          · rw [if_pos ⟨huv, hcond⟩, if_pos hcond]; exact Rat.le_refl
          · rw [if_neg (fun hc => hcond hc.2), if_neg hcond]; exact Rat.le_refl
        · rw [if_neg huv]
          have hz : finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
              if (∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j) ∧
                 (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0)) = 0 := by
            trans (finSumRat (M ^ n) (fun _ => 0))
            · apply finSumRat_congr; intro x
              trans (finSumRat (M ^ n) (fun _ => 0))
              · apply finSumRat_congr; intro y
                rw [if_neg (fun hc => huv hc.1)]
              · exact finSumRat_zero _
            · exact finSumRat_zero _
          rw [hz]; exact Rat.le_refl
      -- Evaluate each coordinate `i`'s double sum by product factorization!
      have hcoord_eval : ∀ i : Fin n,
          finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
            if (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
               (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
               edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                 (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
            then Cprod.pi x * Cprod.pi y else 0)) =
          finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM u j)) *
            edgeLoad C paths (baseDigit M n hM u i) (baseDigit M n hM v i) := by
        intro i
        -- Rewrite the inner sum over `y` as a product over digits of `y` (for fixed `x`),
        -- then rewrite the outer sum over `x` as a product over digits of `x`!
        let fx : Fin (M ^ n) → Fin n → Fin M → Rat := fun x j dy =>
          if j.val < i.val then
            (if dy = baseDigit M n hM u j then C.pi dy else 0)
          else if j = i then
            (if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
              (paths (baseDigit M n hM x i) dy) = true then C.pi dy else 0)
          else C.pi dy
        have hinner_y : ∀ x : Fin (M ^ n),
            finSumRat (M ^ n) (fun y =>
              if (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                 (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                 edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                   (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
              then Cprod.pi x * Cprod.pi y else 0) =
            (if ∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j then
              Cprod.pi x * finProdRat n (fun j => finSumRat M (fun dy => fx x j dy))
            else 0) := by
          intro x
          by_cases hx_hi : ∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j
          · rw [if_pos hx_hi, ← finSumRat_prod_digits M hM n (fx x), ← finSumRat_mul_left]
            apply finSumRat_congr; intro y
            by_cases hy_cond :
                (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                  (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
            · rw [if_pos ⟨hy_cond.1, hx_hi, hy_cond.2⟩]
              congr 1
              apply finProdRat_congr; intro j
              dsimp only [fx]
              by_cases hlt : j.val < i.val
              · rw [if_pos hlt, if_pos (hy_cond.1 j hlt)]
              · rw [if_neg hlt]
                by_cases hji : j = i
                · subst hji; rw [if_pos rfl, if_pos hy_cond.2]
                · rw [if_neg hji]
            · rw [if_neg (fun hc => hy_cond ⟨hc.1, hc.2.2⟩)]
              have hprod0 : finProdRat n (fun j => fx x j (baseDigit M n hM y j)) = 0 := by
                have hex0 : ∃ j₀ : Fin n, fx x j₀ (baseDigit M n hM y j₀) = 0 := by
                  by_cases hlo : ∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j
                  · have hne_ed : ¬ (edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                        (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true) :=
                      fun he => hy_cond ⟨hlo, he⟩
                    refine ⟨i, ?_⟩
                    dsimp only [fx]
                    rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_neg hne_ed]
                  · -- Constructively find the first `j < i` with `baseDigit y j ≠ baseDigit u j`
                    have hfind : ∀ (k : Nat) (hk : k ≤ n),
                        (¬ ∀ j : Fin n, j.val < k → baseDigit M n hM y j = baseDigit M n hM u j) →
                        ∃ j : Fin n, j.val < k ∧ baseDigit M n hM y j ≠ baseDigit M n hM u j := by
                      intro k
                      induction k with
                      | zero => intro _ h; exact False.elim (h (fun j hj => by omega))
                      | succ m ihm =>
                        intro hm hnot
                        by_cases hlast : baseDigit M n hM y ⟨m, by omega⟩ = baseDigit M n hM u ⟨m, by omega⟩
                        · have hprev : ¬ ∀ j : Fin n, j.val < m → baseDigit M n hM y j = baseDigit M n hM u j := by
                            intro hall; apply hnot; intro j hj
                            by_cases hjm : j.val = m
                            · have : j = ⟨m, by omega⟩ := Fin.ext hjm; rw [this]; exact hlast
                            · exact hall j (by omega)
                          obtain ⟨j, hj1, hj2⟩ := ihm (by omega) hprev
                          exact ⟨j, by omega, hj2⟩
                        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, hlast⟩
                    obtain ⟨j₀, hjlt, hjne⟩ := hfind i.val (Nat.le_of_lt i.isLt) hlo
                    refine ⟨j₀, ?_⟩
                    dsimp only [fx]
                    rw [if_pos hjlt, if_neg hjne]
                obtain ⟨j₀, hj₀⟩ := hex0
                rw [finProdRat_split_at j₀, hj₀, Rat.zero_mul]
              rw [hprod0, Rat.mul_zero]
          · rw [if_neg hx_hi]
            trans (finSumRat (M ^ n) (fun _ => 0))
            · apply finSumRat_congr; intro y
              rw [if_neg (fun hc => hx_hi hc.2.1)]
            · exact finSumRat_zero _
        rw [finSumRat_congr hinner_y]
        -- Simplify `finProdRat n (fun j => finSumRat M (fun dy => fx x j dy))`!
        have hy_prod : ∀ x : Fin (M ^ n),
            finProdRat n (fun j => finSumRat M (fun dy => fx x j dy)) =
            finProdRat n (fun j =>
              if j.val < i.val then C.pi (baseDigit M n hM u j)
              else if j = i then finSumRat M (fun dy =>
                if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                  (paths (baseDigit M n hM x i) dy) = true then C.pi dy else 0)
              else 1) := by
          intro x
          apply finProdRat_congr; intro j
          dsimp only [fx]
          by_cases hlt : j.val < i.val
          · have hc : finSumRat M (fun dy => if j.val < i.val then
                if dy = baseDigit M n hM u j then C.pi dy else 0
              else if j = i then if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                (paths (baseDigit M n hM x i) dy) = true then C.pi dy else 0 else C.pi dy) =
              finSumRat M (fun dy => if dy = baseDigit M n hM u j then C.pi (baseDigit M n hM u j) else 0) := by
              apply finSumRat_congr; intro dy
              rw [if_pos hlt]
              by_cases hd : dy = baseDigit M n hM u j
              · rw [if_pos hd, if_pos hd, hd]
              · rw [if_neg hd, if_neg hd]
            rw [hc, finSumRat_ite_eq, if_pos hlt]
          · rw [if_neg hlt]
            by_cases hji : j = i
            · rw [if_pos hji]
              apply finSumRat_congr; intro dy
              rw [if_neg hlt, if_pos hji]
            · rw [if_neg hji]
              have hc : finSumRat M (fun dy => if j.val < i.val then
                  if dy = baseDigit M n hM u j then C.pi dy else 0
                else if j = i then if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                  (paths (baseDigit M n hM x i) dy) = true then C.pi dy else 0 else C.pi dy) =
                finSumRat M C.pi := by
                apply finSumRat_congr; intro dy; rw [if_neg hlt, if_neg hji]
              rw [hc, C.pi_sum]
        -- Now evaluate the outer sum over `x : Fin (M ^ n)` via `finSumRat_prod_digits`!
        let gx : Fin n → Fin M → Rat := fun j dx =>
          if j.val < i.val then C.pi dx * C.pi (baseDigit M n hM u j)
          else if j = i then C.pi dx * finSumRat M (fun dy =>
            if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i) (paths dx dy) = true
            then C.pi dy else 0)
          else (if dx = baseDigit M n hM u j then C.pi dx else 0)
        have houter : finSumRat (M ^ n) (fun x =>
              if ∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j then
                Cprod.pi x * finProdRat n (fun j => finSumRat M (fun dy => fx x j dy))
              else 0) =
            finSumRat (M ^ n) (fun x => finProdRat n (fun j => gx j (baseDigit M n hM x j))) := by
          apply finSumRat_congr; intro x
          rw [hy_prod x]
          by_cases hx_hi : ∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j
          · rw [if_pos hx_hi]
            change finProdRat n (fun j => C.pi (baseDigit M n hM x j)) * _ = _
            rw [← finProdRat_mul]
            apply finProdRat_congr; intro j
            dsimp only [gx]
            by_cases hlt : j.val < i.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hlt]
              by_cases hji : j = i
              · subst hji; rw [if_pos rfl, if_pos rfl]
              · have hgt : i.val < j.val := by
                  have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
                  omega
                rw [if_neg hji, if_neg hji, if_pos (hx_hi j hgt), Rat.mul_one]
          · rw [if_neg hx_hi]
            symm
            have hex0 : ∃ j₀ : Fin n, gx j₀ (baseDigit M n hM x j₀) = 0 := by
              have hfind : ∀ (k : Nat) (hk : k ≤ n),
                  (¬ ∀ j : Fin n, i.val < j.val → j.val < k → baseDigit M n hM x j = baseDigit M n hM u j) →
                  ∃ j : Fin n, i.val < j.val ∧ j.val < k ∧ baseDigit M n hM x j ≠ baseDigit M n hM u j := by
                intro k
                induction k with
                | zero => intro _ h; exact False.elim (h (fun j _ hj => by omega))
                | succ m ihm =>
                  intro hm hnot
                  by_cases hcond : i.val < m ∧ baseDigit M n hM x ⟨m, by omega⟩ ≠ baseDigit M n hM u ⟨m, by omega⟩
                  · exact ⟨⟨m, by omega⟩, hcond.1, Nat.lt_succ_self m, hcond.2⟩
                  · have hprev : ¬ ∀ j : Fin n, i.val < j.val → j.val < m →
                        baseDigit M n hM x j = baseDigit M n hM u j := by
                      intro hall; apply hnot; intro j hij hjm
                      by_cases hjeq : j.val = m
                      · have : j = ⟨m, by omega⟩ := Fin.ext hjeq
                        rw [this]
                        by_cases hok : baseDigit M n hM x ⟨m, by omega⟩ = baseDigit M n hM u ⟨m, by omega⟩
                        · exact hok
                        · exact False.elim (hcond ⟨by omega, hok⟩)
                      · exact hall j hij (by omega)
                    obtain ⟨j, h1, h2, h3⟩ := ihm (by omega) hprev
                    exact ⟨j, h1, by omega, h3⟩
              have hnot' : ¬ ∀ j : Fin n, i.val < j.val → j.val < n →
                  baseDigit M n hM x j = baseDigit M n hM u j :=
                fun hall => hx_hi (fun j hj => hall j hj j.isLt)
              obtain ⟨j₀, hij, _, hjne⟩ := hfind n (Nat.le_refl n) hnot'
              refine ⟨j₀, ?_⟩
              dsimp only [gx]
              have hne : j₀ ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hij
              rw [if_neg (by omega), if_neg hne, if_neg hjne]
            obtain ⟨j₀, hj₀⟩ := hex0
            rw [finProdRat_split_at j₀, hj₀, Rat.zero_mul]
        rw [houter, finSumRat_prod_digits M hM n gx]
        rw [finProdRat_split_at i (fun j => finSumRat M (fun dx => gx j dx))]
        rw [Rat.mul_comm]
        congr 1
        · apply finProdRat_congr; intro j
          by_cases hji : j = i
          · rw [if_pos hji, if_pos hji]
          · rw [if_neg hji, if_neg hji]
            dsimp only [gx]
            by_cases hlt : j.val < i.val
            · have hc : finSumRat M (fun dx => if j.val < i.val then C.pi dx * C.pi (baseDigit M n hM u j)
                  else if j = i then C.pi dx * finSumRat M (fun dy =>
                    if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i) (paths dx dy) = true
                    then C.pi dy else 0)
                  else if dx = baseDigit M n hM u j then C.pi dx else 0) =
                finSumRat M (fun dx => C.pi dx * C.pi (baseDigit M n hM u j)) := by
                apply finSumRat_congr; intro dx; rw [if_pos hlt]
              rw [hc, finSumRat_mul_right, C.pi_sum, Rat.one_mul]
            · have hc : finSumRat M (fun dx => if j.val < i.val then C.pi dx * C.pi (baseDigit M n hM u j)
                  else if j = i then C.pi dx * finSumRat M (fun dy =>
                    if edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i) (paths dx dy) = true
                    then C.pi dy else 0)
                  else if dx = baseDigit M n hM u j then C.pi dx else 0) =
                finSumRat M (fun dx => if dx = baseDigit M n hM u j then C.pi (baseDigit M n hM u j) else 0) := by
                apply finSumRat_congr; intro dx
                rw [if_neg hlt, if_neg hji]
                by_cases hd : dx = baseDigit M n hM u j
                · rw [if_pos hd, if_pos hd, hd]
                · rw [if_neg hd, if_neg hd]
              rw [hc, finSumRat_ite_eq]
        · unfold edgeLoad
          apply finSumRat_congr; intro dx
          dsimp only [gx]
          rw [if_neg (Nat.lt_irrefl _), if_pos rfl, ← finSumRat_mul_left]
          apply finSumRat_congr; intro dy
          by_cases hed : edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i) (paths dx dy) = true
          · rw [if_pos hed, if_pos hed]
          · rw [if_neg hed, if_neg hed, Rat.mul_zero]
      -- Bound `edgeLoad C paths u_i v_i ≤ rho * ergodicFlow C u_i v_i` for ALL `i`
      have hbound_C_all : ∀ a b : Fin M, edgeLoad C paths a b ≤ rho * ergodicFlow C a b := by
        intro a b
        by_cases hfl : 0 < ergodicFlow C a b
        · exact hbound a b hfl
        · have hz : edgeLoad C paths a b = 0 := by
            unfold edgeLoad
            trans (finSumRat M (fun _ => 0))
            · apply finSumRat_congr; intro x
              trans (finSumRat M (fun _ => 0))
              · apply finSumRat_congr; intro y
                cases hin : edgeInPath a b (paths x y) with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]
                | true => exact False.elim (hfl (edgeInPath_implies_pos_flow (hpaths x y) hin))
              · exact finSumRat_zero M
            · exact finSumRat_zero M
          rw [hz]; exact Rat.mul_nonneg (Rat.le_of_lt hrho_pos) (ergodicFlow_nonneg C a b)
      have hfinal_le : finSumRat n (fun i =>
            if ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j then
              finSumRat (M ^ n) (fun x => finSumRat (M ^ n) (fun y =>
                if (∀ j : Fin n, j.val < i.val → baseDigit M n hM y j = baseDigit M n hM u j) ∧
                   (∀ j : Fin n, i.val < j.val → baseDigit M n hM x j = baseDigit M n hM u j) ∧
                   edgeInPath (baseDigit M n hM u i) (baseDigit M n hM v i)
                     (paths (baseDigit M n hM x i) (baseDigit M n hM y i)) = true
                then Cprod.pi x * Cprod.pi y else 0))
            else 0) ≤ ((n : Rat) * rho) * ergodicFlow Cprod u v := by
        have hrhs : ((n : Rat) * rho) * ergodicFlow Cprod u v =
            finSumRat n (fun i =>
              if ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j then
                rho * (Cprod.pi u * C.K (baseDigit M n hM u i) (baseDigit M n hM v i))
              else 0) := by
          unfold ergodicFlow
          change ((n : Rat) * rho) * (prodPi M n hM C.pi u * prodKernel M n hM C.K u v) = _
          unfold prodKernel
          have hn_ne : (n : Rat) ≠ 0 := rat_ne_zero_of_pos hn_pos
          have hcancel : ((n : Rat) * rho) * (prodPi M n hM C.pi u * ((1 : Rat) / (n : Rat) *
              finSumRat n (fun i =>
                if ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j
                then C.K (baseDigit M n hM u i) (baseDigit M n hM v i) else 0))) =
              rho * (prodPi M n hM C.pi u * finSumRat n (fun i =>
                if ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j
                then C.K (baseDigit M n hM u i) (baseDigit M n hM v i) else 0)) := by
            rw [← Rat.mul_assoc (prodPi M n hM C.pi u), Rat.mul_comm (prodPi M n hM C.pi u) ((1 : Rat) / (n : Rat)),
                Rat.mul_assoc ((1 : Rat) / (n : Rat)), ← Rat.mul_assoc ((n : Rat) * rho) ((1 : Rat) / (n : Rat)),
                Rat.mul_comm (n : Rat) rho, Rat.mul_assoc rho (n : Rat),
                Rat.mul_comm (n : Rat) ((1 : Rat) / (n : Rat)), rat_div_mul_cancel hn_ne, Rat.mul_one]
          rw [hcancel, ← finSumRat_mul_left, ← finSumRat_mul_left]
          apply finSumRat_congr; intro i
          by_cases huv : ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j
          · rw [if_pos huv, if_pos huv]; rfl
          · rw [if_neg huv, if_neg huv, Rat.mul_zero, Rat.mul_zero]
        rw [hrhs]
        apply finSumRat_le; intro i
        by_cases huv : ∀ j : Fin n, j ≠ i → baseDigit M n hM u j = baseDigit M n hM v j
        · rw [if_pos huv, if_pos huv, hcoord_eval i]
          have hrest_nn : 0 ≤ finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM u j)) := by
            apply finProdRat_nonneg; intro j
            by_cases hji : j = i
            · rw [if_pos hji]; exact Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))
            · rw [if_neg hji]; exact C.pi_nonneg _
          have hstep := Rat.mul_le_mul_of_nonneg_left
            (hbound_C_all (baseDigit M n hM u i) (baseDigit M n hM v i)) hrest_nn
          have heq_rhs : finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM u j)) *
              (rho * ergodicFlow C (baseDigit M n hM u i) (baseDigit M n hM v i)) =
              rho * (Cprod.pi u * C.K (baseDigit M n hM u i) (baseDigit M n hM v i)) := by
            unfold ergodicFlow
            change finProdRat n (fun j => if j = i then 1 else C.pi (baseDigit M n hM u j)) *
              (rho * (C.pi (baseDigit M n hM u i) * C.K (baseDigit M n hM u i) (baseDigit M n hM v i))) =
              rho * (prodPi M n hM C.pi u * C.K (baseDigit M n hM u i) (baseDigit M n hM v i))
            unfold prodPi
            rw [finProdRat_split_at i (fun j => C.pi (baseDigit M n hM u j))]
            rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc rho,
                ← Rat.mul_assoc (finProdRat n _), Rat.mul_comm (finProdRat n _)]
          rw [← heq_rhs]
          exact hstep
        · rw [if_neg huv, if_neg huv]; exact Rat.le_refl
      exact Rat.le_trans hsum_le hfinal_le
    have hcong : HasCongestionBound Cprod prodPaths ((n : Rat) * rho) :=
      ⟨hnrho_pos, hvalid, hbound_prod⟩
    refine ⟨prodPaths, hcong, fun S hpos hle => ?_⟩
    have h1 := part1_canonical_paths Cprod prodPaths ((n : Rat) * rho) hcong S hpos hle
    rw [← Rat.mul_assoc] at h1
    exact h1


/-! ## 5. Part 4: Concrete Sharp Applications ($Q_n$, $P_m$, $P_m^{\otimes n}$) & Main Assembly -/

private theorem finSumRat_count_lt (m k : Nat) (hk : k ≤ m) :
    finSumRat m (fun x => if x.val < k then (1 : Rat) else 0) = (k : Rat) := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    simp only [finSumRat]
    by_cases hkm : k ≤ m
    · have hnot : ¬ (m < k) := by omega
      rw [if_neg hnot, Rat.add_zero]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hlt : m < m + 1 := Nat.lt_succ_self m
      rw [if_pos hlt]
      have hcong : finSumRat m (fun i : Fin m => if i.castSucc.val < m + 1 then (1 : Rat) else 0) =
          finSumRat m (fun i : Fin m => if i.val < m then (1 : Rat) else 0) := by
        apply finSumRat_congr; intro i
        have hi := i.isLt
        rw [Fin.val_castSucc, if_pos (by omega), if_pos hi]
      rw [hcong, ih m (Nat.le_refl m), Rat.natCast_add]; rfl

private theorem finSumRat_count_le (m k : Nat) (hk : k < m) :
    finSumRat m (fun x => if x.val ≤ k then (1 : Rat) else 0) = ((k + 1 : Nat) : Rat) := by
  have hc : finSumRat m (fun x => if x.val ≤ k then (1 : Rat) else 0) =
      finSumRat m (fun x => if x.val < k + 1 then (1 : Rat) else 0) := by
    apply finSumRat_congr; intro x
    by_cases h : x.val ≤ k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [hc, finSumRat_count_lt m (k + 1) (by omega)]

private theorem finSumRat_count_gt (m k : Nat) (hk : k < m) :
    finSumRat m (fun x => if k < x.val then (1 : Rat) else 0) = ((m - (k + 1) : Nat) : Rat) := by
  have hsum : finSumRat m (fun x => if x.val ≤ k then (1 : Rat) else 0) +
      finSumRat m (fun x => if k < x.val then (1 : Rat) else 0) = (m : Rat) := by
    rw [← finSumRat_add]
    have hc : finSumRat m (fun x => (if x.val ≤ k then (1 : Rat) else 0) +
          (if k < x.val then (1 : Rat) else 0)) = finSumRat m (fun _ => (1 : Rat)) := by
      apply finSumRat_congr; intro x
      by_cases h : x.val ≤ k
      · rw [if_pos h, if_neg (by omega), Rat.add_zero]
      · rw [if_neg h, if_pos (by omega), Rat.zero_add]
    rw [hc, finSumRat_const, Rat.mul_one]
  rw [finSumRat_count_le m k hk] at hsum
  have hm_eq : (m : Rat) = ((k + 1 : Nat) : Rat) + ((m - (k + 1) : Nat) : Rat) := by
    have hnat : m = (k + 1) + (m - (k + 1)) := by omega
    conv_lhs => rw [hnat]
    exact Rat.natCast_add _ _
  rw [hm_eq] at hsum
  have hsub := congrArg (fun z => z - ((k + 1 : Nat) : Rat)) hsum
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm ((k + 1 : Nat) : Rat),
      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      Rat.add_comm ((k + 1 : Nat) : Rat), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
  exact hsub

private theorem rat_four_mul_le_sq_add (a b : Rat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  apply rat_le_of_sub_nonneg
  have hsq : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    have h4 : (4 : Rat) * (a * b) = (a * b + a * b) + (a * b + a * b) := by
      have h22 : (2 : Rat) + 2 = 4 := (Rat.natCast_add 2 2).symm
      have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
      rw [← h22, Rat.add_mul, ← h11, Rat.add_mul, Rat.one_mul]
    have hsum : (a - b) * (a - b) + 4 * (a * b) = (a + b) * (a + b) := by
      rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.add_mul, Rat.mul_add, Rat.mul_add,
          Rat.mul_comm b a, h4]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [rat_add4 (a * a + -(a * b)) (-(a * b) + b * b) (a * b + a * b) (a * b + a * b)]
      have hc1 : (a * a + -(a * b)) + (a * b + a * b) = a * a + a * b := by
        rw [Rat.add_assoc (a * a), ← Rat.add_assoc (-(a * b)), Rat.neg_add_cancel, Rat.zero_add]
      have hc2 : (-(a * b) + b * b) + (a * b + a * b) = a * b + b * b := by
        rw [Rat.add_comm (-(a * b)) (b * b), Rat.add_assoc (b * b), ← Rat.add_assoc (-(a * b)),
            Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm]
      rw [hc1, hc2]
    rw [← hsum, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [hsq]
  exact rat_sq_nonneg _

/-! ### 5.1 Two-Point Chain & Hypercube $Q_n$ -/

private def twoPointChain : ReversibleChain 2 where
  K := twoPointKernel
  pi := uniformPi 2
  pi_nonneg := fun _ => rat_half_nonneg
  pi_sum := by
    unfold uniformPi
    simp only [finSumRat, Rat.zero_add]
    exact rat_half_add_half
  K_nonneg := fun x y => by
    unfold twoPointKernel
    by_cases h : x = y
    · rw [if_pos h]; exact Rat.le_refl
    · rw [if_neg h]; exact Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))
  K_row_sum := fun x => by
    unfold twoPointKernel
    simp only [finSumRat, Rat.zero_add]
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ =>
      have h00 : (⟨0, by omega⟩ : Fin 2) = (⟨0, by omega⟩ : Fin 1).castSucc := Fin.ext rfl
      have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_pos h00, if_neg h01, Rat.zero_add]
    | 1, _ =>
      have h10 : (⟨1, by omega⟩ : Fin 2) ≠ (⟨0, by omega⟩ : Fin 1).castSucc := fun h => by
        have := congrArg Fin.val h; dsimp only [Fin.val_castSucc] at this; omega
      have h11 : (⟨1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := rfl
      rw [if_neg h10, if_pos h11, Rat.add_zero]
  reversible := fun x y => by
    unfold uniformPi twoPointKernel
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := fun heq => h heq.symm
      rw [if_neg h, if_neg h']

private def twoPointPaths (x y : Fin 2) : List (Fin 2) :=
  if x = y then [x] else [x, y]

private theorem twoPoint_congestion : HasCongestionBound twoPointChain twoPointPaths (1 / 2 : Rat) := by
  refine ⟨rat_half_pos, ?_, ?_⟩
  · intro x y
    unfold twoPointPaths
    by_cases h : x = y
    · rw [if_pos h]; exact ⟨rfl, h⟩
    · rw [if_neg h]
      refine ⟨rfl, ?_, rfl, rfl⟩
      unfold ergodicFlow twoPointChain uniformPi twoPointKernel
      dsimp only
      rw [if_neg h, Rat.mul_one]
      exact rat_half_pos
  · intro u v hfl
    have huv : u ≠ v := by
      intro heq; subst heq
      unfold ergodicFlow twoPointChain uniformPi twoPointKernel at hfl
      dsimp only at hfl
      rw [if_pos rfl, Rat.mul_zero] at hfl
      exact (Rat.not_lt.mpr Rat.le_refl) hfl
    have hload : edgeLoad twoPointChain twoPointPaths u v = (1 / 2 : Rat) * (1 / 2 : Rat) := by
      unfold edgeLoad
      have h1 : ∀ x : Fin 2, finSumRat 2 (fun y =>
            if edgeInPath u v (twoPointPaths x y) = true then twoPointChain.pi x * twoPointChain.pi y else 0) =
          if x = u then (1 / 2 : Rat) * (1 / 2 : Rat) else 0 := by
        intro x
        by_cases hxu : x = u
        · subst hxu
          rw [if_pos rfl]
          have h2 : finSumRat 2 (fun y =>
                if edgeInPath x v (twoPointPaths x y) = true then twoPointChain.pi x * twoPointChain.pi y else 0) =
              finSumRat 2 (fun y => if y = v then (1 / 2 : Rat) * (1 / 2 : Rat) else 0) := by
            apply finSumRat_congr; intro y
            unfold twoPointPaths
            by_cases hyv : y = v
            · subst hyv
              rw [if_neg huv, if_pos rfl]
              simp only [edgeInPath, decide_true, Bool.and_self, Bool.true_or, ↓reduceIte]
              rfl
            · rw [if_neg hyv]
              by_cases hxy : x = y
              · rw [if_pos hxy]; simp only [edgeInPath, Bool.false_eq_true, ↓reduceIte]
              · rw [if_neg hxy]
                simp only [edgeInPath, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
                rw [if_neg (fun hc => hyv hc.2)]
          rw [h2, finSumRat_ite_eq]
        · rw [if_neg hxu]
          trans (finSumRat 2 (fun _ => 0))
          · apply finSumRat_congr; intro y
            unfold twoPointPaths
            by_cases hxy : x = y
            · rw [if_pos hxy]; simp only [edgeInPath, Bool.false_eq_true, ↓reduceIte]
            · rw [if_neg hxy]
              simp only [edgeInPath, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
              rw [if_neg (fun hc => hxu hc.1)]
          · exact finSumRat_zero 2
      rw [finSumRat_congr h1, finSumRat_ite_eq]
    rw [hload]
    unfold ergodicFlow twoPointChain uniformPi twoPointKernel
    dsimp only
    rw [if_neg huv, Rat.mul_one]
    exact Rat.le_refl

private theorem part4_hypercube (n : Nat) (hn : 0 < n) :
    ∃ Q : ReversibleChain (2 ^ n),
      Q.K = prodKernel 2 n (by omega) twoPointKernel ∧
      Q.pi = prodPi 2 n (by omega) (uniformPi 2) ∧
      (∀ S : Fin (2 ^ n) → Bool, 0 < setMeasure Q S → setMeasure Q S ≤ 1 / 2 →
        (1 : Rat) / (n : Rat) ≤ cheegerRatio Q S) ∧
      (∃ S₀ : Fin (2 ^ n) → Bool,
        setMeasure Q S₀ = 1 / 2 ∧ cheegerRatio Q S₀ = (1 : Rat) / (n : Rat)) := by
  obtain ⟨Q, hQK, hQpi, hQtens⟩ := part3_product_chain 2 n (by omega) hn twoPointChain
  obtain ⟨_, _, hQcheeger⟩ := hQtens twoPointPaths (1 / 2 : Rat) twoPoint_congestion
  refine ⟨Q, hQK, hQpi, ?_, ?_⟩
  · intro S hpos hle
    have h1 := hQcheeger S hpos hle
    have hsimp : 2 * (n : Rat) * (1 / 2 : Rat) = (n : Rat) := by
      rw [Rat.mul_comm 2 (n : Rat), Rat.mul_assoc (n : Rat) 2, rat_two_mul_half, Rat.mul_one]
    rw [hsimp] at h1
    exact h1
  · let i₀ : Fin n := ⟨0, hn⟩
    let S₀ : Fin (2 ^ n) → Bool := fun x => decide ((baseDigit 2 n (by omega) x i₀).val = 0)
    have hmeas : setMeasure Q S₀ = 1 / 2 := by
      unfold setMeasure
      rw [hQpi]
      unfold prodPi twoPointChain
      dsimp only
      let f : Fin n → Fin 2 → Rat := fun i d =>
        if i = i₀ then (if d.val = 0 then uniformPi 2 d else 0) else uniformPi 2 d
      have hrewrite : finSumRat (2 ^ n) (fun x =>
            if S₀ x = true then finProdRat n (fun i => uniformPi 2 (baseDigit 2 n (by omega) x i)) else 0) =
          finSumRat (2 ^ n) (fun x => finProdRat n (fun i => f i (baseDigit 2 n (by omega) x i))) := by
        apply finSumRat_congr; intro x
        by_cases hx : (baseDigit 2 n (by omega) x i₀).val = 0
        · rw [if_pos (by dsimp only [S₀]; exact decide_eq_true_eq.mpr hx)]
          apply finProdRat_congr; intro i
          dsimp only [f]
          by_cases hi : i = i₀
          · subst hi; rw [if_pos rfl, if_pos hx]
          · rw [if_neg hi]
        · rw [if_neg (by dsimp only [S₀]; rw [decide_eq_false hx]; exact Bool.false_ne_true)]
          symm
          rw [finProdRat_split_at i₀]
          dsimp only [f]
          rw [if_pos rfl, if_neg hx, Rat.zero_mul]
      rw [hrewrite, finSumRat_prod_digits 2 (by omega) n f]
      rw [finProdRat_split_at i₀]
      have hhead : finSumRat 2 (fun d => f i₀ d) = 1 / 2 := by
        dsimp only [f, uniformPi]
        simp only [finSumRat, Rat.zero_add, Fin.val_castSucc, ↓reduceIte]
        rw [if_neg (by omega : ¬ (1 = 0)), Rat.add_zero]; rfl
      have htail : finProdRat n (fun j => if j = i₀ then 1 else finSumRat 2 (fun d => f j d)) = 1 := by
        trans (finProdRat n (fun _ => (1 : Rat)))
        · apply finProdRat_congr; intro j
          by_cases hj : j = i₀
          · rw [if_pos hj]
          · rw [if_neg hj]
            have hc : finSumRat 2 (fun d => f j d) = finSumRat 2 (uniformPi 2) := by
              apply finSumRat_congr; intro d; dsimp only [f]; rw [if_neg hj]
            rw [hc]
            exact twoPointChain.pi_sum
        · exact finProdRat_one n
      rw [hhead, htail, Rat.mul_one]
    have hcut : cutFlow Q S₀ = ((1 : Rat) / (n : Rat)) * setMeasure Q S₀ := by
      unfold cutFlow setMeasure
      rw [← finSumRat_mul_left]
      apply finSumRat_congr; intro x
      by_cases hx : S₀ x = true
      · rw [if_pos hx, if_pos hx]
        have hx0 : (baseDigit 2 n (by omega) x i₀).val = 0 := decide_eq_true_eq.mp hx
        -- Evaluate `finSumRat (2^n) (fun y => if !S₀ y then Q.pi x * Q.K x y else 0)`
        have hinner : finSumRat (2 ^ n) (fun y => if (!S₀ y) = true then ergodicFlow Q x y else 0) =
            ((1 : Rat) / (n : Rat)) * Q.pi x := by
          unfold ergodicFlow
          rw [hQK]
          unfold prodKernel twoPointChain
          dsimp only
          have hpull : finSumRat (2 ^ n) (fun y =>
                if (!S₀ y) = true then Q.pi x * (((1 : Rat) / (n : Rat)) *
                  finSumRat n (fun i =>
                    if ∀ j : Fin n, j ≠ i → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                    then twoPointKernel (baseDigit 2 n (by omega) x i) (baseDigit 2 n (by omega) y i) else 0))
                else 0) =
              (((1 : Rat) / (n : Rat)) * Q.pi x) * finSumRat (2 ^ n) (fun y =>
                if ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                then (if (baseDigit 2 n (by omega) y i₀).val = 1 then (1 : Rat) else 0) else 0) := by
            rw [← finSumRat_mul_left]
            apply finSumRat_congr; intro y
            by_cases hy1 : (baseDigit 2 n (by omega) y i₀).val = 1
            · have hns : (!S₀ y) = true := by
                dsimp only [S₀]
                rw [decide_eq_false (by omega)]; rfl
              rw [if_pos hns, if_pos hy1]
              -- Only `i = i₀` can have `∀ j ≠ i, x_j = y_j`!
              have hsum_i : finSumRat n (fun i =>
                    if ∀ j : Fin n, j ≠ i → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                    then twoPointKernel (baseDigit 2 n (by omega) x i) (baseDigit 2 n (by omega) y i) else 0) =
                  if ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                  then 1 else 0 := by
                have hc : finSumRat n (fun i =>
                      if ∀ j : Fin n, j ≠ i → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                      then twoPointKernel (baseDigit 2 n (by omega) x i) (baseDigit 2 n (by omega) y i) else 0) =
                    finSumRat n (fun i =>
                      if i = i₀ then
                        (if ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                         then 1 else 0)
                      else 0) := by
                  apply finSumRat_congr; intro i
                  by_cases hi : i = i₀
                  · rw [if_pos hi, hi]
                    by_cases hslice : ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
                    · rw [if_pos hslice, if_pos hslice]
                      unfold twoPointKernel
                      have hne : baseDigit 2 n (by omega) x i₀ ≠ baseDigit 2 n (by omega) y i₀ := fun h => by
                        have hv := congrArg Fin.val h; omega
                      rw [if_neg hne]
                    · rw [if_neg hslice, if_neg hslice]
                  · rw [if_neg hi]
                    have hno : ¬ (∀ j : Fin n, j ≠ i → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j) := by
                      intro hall
                      have h0 := congrArg Fin.val (hall i₀ (fun h => hi h.symm))
                      omega
                    rw [if_neg hno]
                rw [hc, finSumRat_ite_eq]
              rw [hsum_i]
              by_cases hslice : ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
              · rw [if_pos hslice, Rat.mul_one, Rat.mul_one, Rat.mul_comm]
              · rw [if_neg hslice, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero]
            · have hy0 : (baseDigit 2 n (by omega) y i₀).val = 0 := by
                have hlt := (baseDigit 2 n (by omega) y i₀).isLt; omega
              have hs : S₀ y = true := decide_eq_true_eq.mpr hy0
              have hns : ¬ ((!S₀ y) = true) := by rw [hs]; decide
              rw [if_neg hns, if_neg hy1]
              by_cases hslice : ∀ j : Fin n, j ≠ i₀ → baseDigit 2 n (by omega) x j = baseDigit 2 n (by omega) y j
              · rw [if_pos hslice, Rat.mul_zero]
              · rw [if_neg hslice, Rat.mul_zero]
          rw [hpull, finSumRat_coord_slice 2 n (by omega) x i₀ (fun d => if d.val = 1 then (1 : Rat) else 0)]
          have hcount : finSumRat 2 (fun d : Fin 2 => if d.val = 1 then (1 : Rat) else 0) = 1 := by
            simp only [finSumRat, Rat.zero_add, Fin.val_castSucc, ↓reduceIte]
            rw [if_neg (by omega : ¬ (0 = 1)), Rat.zero_add]
          rw [hcount, Rat.mul_one]
        exact hinner
      · rw [if_neg hx, if_neg hx, Rat.mul_zero]
    refine ⟨S₀, hmeas, ?_⟩
    unfold cheegerRatio
    rw [hcut, hmeas]
    exact rat_mul_div_cancel (rat_ne_zero_of_pos rat_half_pos)

/-! ### 5.2 Discrete Interval Local Walk $P_m$ and Product $P_m^{\otimes n}$ -/

private def intervalChain (m : Nat) (hm : 2 ≤ m) : ReversibleChain m where
  K := intervalKernel m
  pi := uniformPi m
  pi_nonneg := fun _ =>
    rat_div_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1)))
      (Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < m)))
  pi_sum := by
    unfold uniformPi
    rw [finSumRat_const, Rat.mul_comm]
    exact rat_div_mul_cancel (rat_ne_zero_of_pos (Rat.natCast_pos.mpr (by omega : 0 < m)))
  K_nonneg := fun x y => by
    unfold intervalKernel
    have hnn : ∀ (P : Prop) [Decidable P], (0 : Rat) ≤ if P then (1 / 2 : Rat) else 0 := fun P _ => by
      by_cases h : P
      · rw [if_pos h]; exact rat_half_nonneg
      · rw [if_neg h]; exact Rat.le_refl
    exact rat_add_nonneg (rat_add_nonneg (rat_add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)
  K_row_sum := fun x => by
    unfold intervalKernel
    rw [finSumRat_add, finSumRat_add, finSumRat_add]
    have ht1 : finSumRat m (fun y => if y.val + 1 = x.val then (1 / 2 : Rat) else 0) =
        if x.val = 0 then 0 else (1 / 2 : Rat) := by
      by_cases hx0 : x.val = 0
      · rw [if_pos hx0]
        trans (finSumRat m (fun _ => 0))
        · apply finSumRat_congr; intro y; rw [if_neg (by omega)]
        · exact finSumRat_zero m
      · rw [if_neg hx0]
        have hlt : x.val - 1 < m := by have := x.isLt; omega
        have hc : finSumRat m (fun y => if y.val + 1 = x.val then (1 / 2 : Rat) else 0) =
            finSumRat m (fun y => if y = ⟨x.val - 1, hlt⟩ then (1 / 2 : Rat) else 0) := by
          apply finSumRat_congr; intro y
          by_cases hy : y = ⟨x.val - 1, hlt⟩
          · have hval := congrArg Fin.val hy; dsimp only at hval
            rw [if_pos hy, if_pos (by omega)]
          · have hne : y.val + 1 ≠ x.val := fun h => hy (Fin.ext (by dsimp only; omega))
            rw [if_neg hy, if_neg hne]
        rw [hc, finSumRat_ite_eq]
    have ht2 : finSumRat m (fun y => if x.val + 1 = y.val then (1 / 2 : Rat) else 0) =
        if x.val + 1 = m then 0 else (1 / 2 : Rat) := by
      by_cases hxm : x.val + 1 = m
      · rw [if_pos hxm]
        trans (finSumRat m (fun _ => 0))
        · apply finSumRat_congr; intro y; have := y.isLt; rw [if_neg (by omega)]
        · exact finSumRat_zero m
      · rw [if_neg hxm]
        have hlt : x.val + 1 < m := by have := x.isLt; omega
        have hc : finSumRat m (fun y => if x.val + 1 = y.val then (1 / 2 : Rat) else 0) =
            finSumRat m (fun y => if y = ⟨x.val + 1, hlt⟩ then (1 / 2 : Rat) else 0) := by
          apply finSumRat_congr; intro y
          by_cases hy : y = ⟨x.val + 1, hlt⟩
          · have hval := congrArg Fin.val hy; dsimp only at hval
            rw [if_pos hy, if_pos (by omega)]
          · have hne : x.val + 1 ≠ y.val := fun h => hy (Fin.ext (by dsimp only; omega))
            rw [if_neg hy, if_neg hne]
        rw [hc, finSumRat_ite_eq]
    have ht3 : finSumRat m (fun y => if x.val = 0 ∧ y.val = 0 then (1 / 2 : Rat) else 0) =
        if x.val = 0 then (1 / 2 : Rat) else 0 := by
      by_cases hx0 : x.val = 0
      · rw [if_pos hx0]
        have hc : finSumRat m (fun y => if x.val = 0 ∧ y.val = 0 then (1 / 2 : Rat) else 0) =
            finSumRat m (fun y => if y = ⟨0, by omega⟩ then (1 / 2 : Rat) else 0) := by
          apply finSumRat_congr; intro y
          by_cases hy : y = ⟨0, by omega⟩
          · have hval := congrArg Fin.val hy; dsimp only at hval
            rw [if_pos hy, if_pos ⟨hx0, hval⟩]
          · have hne : ¬ (x.val = 0 ∧ y.val = 0) := fun hc => hy (Fin.ext hc.2)
            rw [if_neg hy, if_neg hne]
        rw [hc, finSumRat_ite_eq]
      · rw [if_neg hx0]
        trans (finSumRat m (fun _ => 0))
        · apply finSumRat_congr; intro y; rw [if_neg (fun hc => hx0 hc.1)]
        · exact finSumRat_zero m
    have ht4 : finSumRat m (fun y => if x.val + 1 = m ∧ y.val + 1 = m then (1 / 2 : Rat) else 0) =
        if x.val + 1 = m then (1 / 2 : Rat) else 0 := by
      by_cases hxm : x.val + 1 = m
      · rw [if_pos hxm]
        have hc : finSumRat m (fun y => if x.val + 1 = m ∧ y.val + 1 = m then (1 / 2 : Rat) else 0) =
            finSumRat m (fun y => if y = ⟨m - 1, by omega⟩ then (1 / 2 : Rat) else 0) := by
          apply finSumRat_congr; intro y
          by_cases hy : y = ⟨m - 1, by omega⟩
          · have hval := congrArg Fin.val hy; dsimp only at hval
            rw [if_pos hy, if_pos ⟨hxm, by omega⟩]
          · have hne : ¬ (x.val + 1 = m ∧ y.val + 1 = m) := fun hc =>
              hy (Fin.ext (by dsimp only; omega))
            rw [if_neg hy, if_neg hne]
        rw [hc, finSumRat_ite_eq]
      · rw [if_neg hxm]
        trans (finSumRat m (fun _ => 0))
        · apply finSumRat_congr; intro y; rw [if_neg (fun hc => hxm hc.1)]
        · exact finSumRat_zero m
    rw [ht1, ht2, ht3, ht4]
    have ha : (if x.val = 0 then (0 : Rat) else 1 / 2) + (if x.val = 0 then (1 / 2 : Rat) else 0) = 1 / 2 := by
      by_cases hx0 : x.val = 0
      · rw [if_pos hx0, if_pos hx0, Rat.zero_add]
      · rw [if_neg hx0, if_neg hx0, Rat.add_zero]
    have hb : (if x.val + 1 = m then (0 : Rat) else 1 / 2) + (if x.val + 1 = m then (1 / 2 : Rat) else 0) = 1 / 2 := by
      by_cases hxm : x.val + 1 = m
      · rw [if_pos hxm, if_pos hxm, Rat.zero_add]
      · rw [if_neg hxm, if_neg hxm, Rat.add_zero]
    rw [Rat.add_assoc _ (if x.val = 0 then (1 / 2 : Rat) else 0), rat_add4, ha, hb, rat_half_add_half]
  reversible := fun x y => by
    unfold uniformPi intervalKernel
    congr 1
    have h12 : (if y.val + 1 = x.val then (1 / 2 : Rat) else 0) +
        (if x.val + 1 = y.val then (1 / 2 : Rat) else 0) =
        (if x.val + 1 = y.val then (1 / 2 : Rat) else 0) +
        (if y.val + 1 = x.val then (1 / 2 : Rat) else 0) := Rat.add_comm _ _
    have h3 : (if x.val = 0 ∧ y.val = 0 then (1 / 2 : Rat) else 0) =
        (if y.val = 0 ∧ x.val = 0 then (1 / 2 : Rat) else 0) := by
      by_cases h : x.val = 0 ∧ y.val = 0
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      · rw [if_neg h, if_neg (fun hc => h ⟨hc.2, hc.1⟩)]
    have h4 : (if x.val + 1 = m ∧ y.val + 1 = m then (1 / 2 : Rat) else 0) =
        (if y.val + 1 = m ∧ x.val + 1 = m then (1 / 2 : Rat) else 0) := by
      by_cases h : x.val + 1 = m ∧ y.val + 1 = m
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      · rw [if_neg h, if_neg (fun hc => h ⟨hc.2, hc.1⟩)]
    rw [h12, h3, h4]

private def upPath (m : Nat) (a b : Nat) (hb : b < m) : List (Fin m) :=
  if h : a < b then
    ⟨a, by omega⟩ :: upPath m (a + 1) b hb
  else
    [⟨b, hb⟩]
termination_by b - a
decreasing_by omega

private def downPath (m : Nat) (a b : Nat) (ha : a < m) : List (Fin m) :=
  if h : b < a then
    ⟨a, ha⟩ :: downPath m (a - 1) b (by omega)
  else
    [⟨a, ha⟩]
termination_by a - b
decreasing_by omega

private def intervalPaths (m : Nat) (x y : Fin m) : List (Fin m) :=
  if x.val ≤ y.val then upPath m x.val y.val y.isLt else downPath m x.val y.val x.isLt

private theorem interval_adj_flow (m : Nat) (hm : 2 ≤ m) (u v : Fin m)
    (hadj : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    ergodicFlow (intervalChain m hm) u v = ((1 : Rat) / (m : Rat)) * (1 / 2 : Rat) := by
  unfold ergodicFlow intervalChain uniformPi intervalKernel
  dsimp only
  congr 1
  cases hadj with
  | inl h =>
    rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega),
        Rat.zero_add, Rat.add_zero, Rat.add_zero]
  | inr h =>
    rw [if_pos h, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        Rat.add_zero, Rat.add_zero, Rat.add_zero]

private theorem isChainPath_upPath (m : Nat) (hm : 2 ≤ m) (a b : Nat) (hab : a ≤ b) (hb : b < m) :
    IsChainPath (intervalChain m hm) ⟨a, by omega⟩ ⟨b, hb⟩ (upPath m a b hb) := by
  unfold upPath
  split
  · rename_i hlt
    have hrec := isChainPath_upPath m hm (a + 1) b (by omega) hb
    have hhead : ∃ r, upPath m (a + 1) b hb = ⟨a + 1, by omega⟩ :: r := by
      unfold upPath
      split
      · exact ⟨_, rfl⟩
      · rename_i hge
        have heq : a + 1 = b := by omega
        exact ⟨[], by congr 1; exact Fin.ext heq.symm⟩
    obtain ⟨r, hr⟩ := hhead
    rw [hr] at hrec ⊢
    refine ⟨rfl, ?_, hrec⟩
    rw [interval_adj_flow m hm ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (Or.inl rfl)]
    exact Rat.mul_pos (rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1))
      (Rat.natCast_pos.mpr (by omega : 0 < m))) rat_half_pos
  · rename_i hge
    have heq : a = b := by omega
    exact ⟨Fin.ext heq.symm, rfl⟩
termination_by b - a
decreasing_by omega

private theorem isChainPath_downPath (m : Nat) (hm : 2 ≤ m) (a b : Nat) (hba : b ≤ a) (ha : a < m) :
    IsChainPath (intervalChain m hm) ⟨a, ha⟩ ⟨b, by omega⟩ (downPath m a b ha) := by
  unfold downPath
  split
  · rename_i hlt
    have hrec := isChainPath_downPath m hm (a - 1) b (by omega) (by omega)
    have hhead : ∃ r, downPath m (a - 1) b (by omega) = ⟨a - 1, by omega⟩ :: r := by
      unfold downPath
      split
      · exact ⟨_, rfl⟩
      · exact ⟨[], rfl⟩
    obtain ⟨r, hr⟩ := hhead
    rw [hr] at hrec ⊢
    refine ⟨rfl, ?_, hrec⟩
    rw [interval_adj_flow m hm ⟨a, ha⟩ ⟨a - 1, by omega⟩ (Or.inr (by dsimp only; omega))]
    exact Rat.mul_pos (rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1))
      (Rat.natCast_pos.mpr (by omega : 0 < m))) rat_half_pos
  · rename_i hge
    have heq : a = b := by omega
    exact ⟨rfl, Fin.ext heq⟩
termination_by a - b
decreasing_by omega

private theorem edgeInPath_upPath (m : Nat) (a b : Nat) (hb : b < m) (u v : Fin m)
    (hin : edgeInPath u v (upPath m a b hb) = true) :
    v.val = u.val + 1 ∧ a ≤ u.val ∧ u.val < b := by
  unfold upPath at hin
  split at hin
  · rename_i hlt
    have hhead : ∃ r, upPath m (a + 1) b hb = ⟨a + 1, by omega⟩ :: r := by
      unfold upPath
      split
      · exact ⟨_, rfl⟩
      · rename_i hge
        have heq : a + 1 = b := by omega
        exact ⟨[], by congr 1; exact Fin.ext heq.symm⟩
    obtain ⟨r, hr⟩ := hhead
    rw [hr] at hin
    simp only [edgeInPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
    cases hin with
    | inl hab =>
      rcases hab with ⟨hu, hv⟩
      have huv1 := congrArg Fin.val hu
      have huv2 := congrArg Fin.val hv
      dsimp only at huv1 huv2
      exact ⟨by omega, by omega, by omega⟩
    | inr htail =>
      rw [← hr] at htail
      rcases edgeInPath_upPath m (a + 1) b hb u v htail with ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
  · simp only [edgeInPath] at hin; exact Bool.noConfusion hin
termination_by b - a
decreasing_by omega

private theorem edgeInPath_downPath (m : Nat) (a b : Nat) (ha : a < m) (u v : Fin m)
    (hin : edgeInPath u v (downPath m a b ha) = true) :
    u.val = v.val + 1 ∧ b ≤ v.val ∧ v.val < a := by
  unfold downPath at hin
  split at hin
  · rename_i hlt
    have hhead : ∃ r, downPath m (a - 1) b (by omega) = ⟨a - 1, by omega⟩ :: r := by
      unfold downPath
      split
      · exact ⟨_, rfl⟩
      · exact ⟨[], rfl⟩
    obtain ⟨r, hr⟩ := hhead
    rw [hr] at hin
    simp only [edgeInPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
    cases hin with
    | inl hab =>
      rcases hab with ⟨hu, hv⟩
      have huv1 := congrArg Fin.val hu
      have huv2 := congrArg Fin.val hv
      dsimp only at huv1 huv2
      exact ⟨by omega, by omega, by omega⟩
    | inr htail =>
      rw [← hr] at htail
      rcases edgeInPath_downPath m (a - 1) b (by omega) u v htail with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
  · simp only [edgeInPath] at hin; exact Bool.noConfusion hin
termination_by a - b
decreasing_by omega

private theorem interval_congestion (m : Nat) (hm : 2 ≤ m) :
    HasCongestionBound (intervalChain m hm) (intervalPaths m) ((m : Rat) / 2) := by
  have hm_pos : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr (by omega)
  have hrho_pos : (0 : Rat) < (m : Rat) / 2 := rat_div_pos hm_pos rat_two_pos
  have hinv_nn : (0 : Rat) ≤ (1 : Rat) / (m : Rat) :=
    rat_div_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))) (Rat.le_of_lt hm_pos)
  have hsq_inv_nn : (0 : Rat) ≤ ((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat)) :=
    Rat.mul_nonneg hinv_nn hinv_nn
  refine ⟨hrho_pos, ?_, ?_⟩
  · intro x y
    unfold intervalPaths
    by_cases hxy : x.val ≤ y.val
    · rw [if_pos hxy]
      exact isChainPath_upPath m hm x.val y.val hxy y.isLt
    · rw [if_neg hxy]
      exact isChainPath_downPath m hm x.val y.val (by omega) x.isLt
  · intro u v hfl
    have hstep_bound : ∀ (k : Nat), k < m →
        (((k + 1 : Nat) : Rat) * ((m - (k + 1) : Nat) : Rat)) *
          (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) ≤
        ((m : Rat) / 2) * (((1 : Rat) / (m : Rat)) * (1 / 2 : Rat)) := by
      intro k hk
      have hsum_m : ((k + 1 : Nat) : Rat) + ((m - (k + 1) : Nat) : Rat) = (m : Rat) := by
        have hnat : (k + 1) + (m - (k + 1)) = m := by omega
        rw [← Rat.natCast_add, hnat]
      have hamgm := rat_four_mul_le_sq_add ((k + 1 : Nat) : Rat) ((m - (k + 1) : Nat) : Rat)
      rw [hsum_m] at hamgm
      have h4pos : (0 : Rat) < 4 := Rat.natCast_pos.mpr (by omega : 0 < 4)
      have hab_le : ((k + 1 : Nat) : Rat) * ((m - (k + 1) : Nat) : Rat) ≤ ((m : Rat) * (m : Rat)) / 4 := by
        rw [rat_le_div_iff h4pos, Rat.mul_comm]
        exact hamgm
      have hmul := Rat.mul_le_mul_of_nonneg_right hab_le hsq_inv_nn
      have hrhs_eq : (((m : Rat) * (m : Rat)) / 4) * (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) =
          ((m : Rat) / 2) * (((1 : Rat) / (m : Rat)) * (1 / 2 : Rat)) := by
        have hm_ne : (m : Rat) ≠ 0 := rat_ne_zero_of_pos hm_pos
        have h2_ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos rat_two_pos
        have h4_eq : (4 : Rat) = 2 * 2 := by
          have h22 : (2 : Rat) + 2 = 4 := (Rat.natCast_add 2 2).symm
          have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
          rw [← h22, ← h11, Rat.add_mul, Rat.one_mul]
        have hinv_cancel : ((m : Rat) * (m : Rat)) * (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) = 1 := by
          rw [rat_mul4, Rat.mul_comm (m : Rat) ((1 : Rat) / (m : Rat)), rat_div_mul_cancel hm_ne, Rat.mul_one]
        have hl : (((m : Rat) * (m : Rat)) / 4) * (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) =
            (1 : Rat) / 4 := by
          rw [Rat.div_def, Rat.mul_comm ((m : Rat) * (m : Rat)) (4⁻¹ : Rat), Rat.mul_assoc,
              hinv_cancel, Rat.mul_one, Rat.div_def, Rat.one_mul]
        have hr : ((m : Rat) / 2) * (((1 : Rat) / (m : Rat)) * (1 / 2 : Rat)) = (1 : Rat) / 4 := by
          rw [Rat.div_def (m : Rat) 2, Rat.div_def 1 (m : Rat), Rat.div_def 1 2, Rat.div_def 1 4,
              Rat.one_mul, Rat.one_mul, Rat.one_mul,
              rat_mul4 (m : Rat) (2⁻¹ : Rat) ((m : Rat)⁻¹) (2⁻¹ : Rat),
              Rat.mul_inv_cancel (m : Rat) hm_ne, Rat.one_mul, h4_eq]
          have hinv22 : (2⁻¹ : Rat) * 2⁻¹ = (2 * 2)⁻¹ := by
            have h4ne : (2 * 2 : Rat) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos rat_two_pos rat_two_pos)
            have hmul1 : ((2⁻¹ : Rat) * 2⁻¹) * (2 * 2) = 1 := by
              rw [rat_mul4, Rat.inv_mul_cancel 2 h2_ne, Rat.mul_one]
            have h1 := congrArg (fun z => z * (2 * 2)⁻¹) hmul1
            rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 * 2) h4ne, Rat.mul_one, Rat.one_mul] at h1
            exact h1
          exact hinv22
        rw [hl, hr]
      rw [← hrhs_eq]
      exact hmul
    by_cases hup : v.val = u.val + 1
    · rw [interval_adj_flow m hm u v (Or.inl hup.symm)]
      have hle_load : edgeLoad (intervalChain m hm) (intervalPaths m) u v ≤
          (((u.val + 1 : Nat) : Rat) * ((m - (u.val + 1) : Nat) : Rat)) *
            (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
        unfold edgeLoad
        have hpt : ∀ x y : Fin m,
            (if edgeInPath u v (intervalPaths m x y) = true
             then (intervalChain m hm).pi x * (intervalChain m hm).pi y else 0) ≤
            (if x.val ≤ u.val then (1 : Rat) else 0) * (if u.val < y.val then (1 : Rat) else 0) *
              (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
          intro x y
          cases hin : edgeInPath u v (intervalPaths m x y) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h01 : ∀ (P : Prop) [Decidable P], (0 : Rat) ≤ if P then (1 : Rat) else 0 := fun P _ => by
              by_cases h : P
              · rw [if_pos h]; exact Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))
              · rw [if_neg h]; exact Rat.le_refl
            exact Rat.mul_nonneg (Rat.mul_nonneg (h01 _) (h01 _)) hsq_inv_nn
          | true =>
            simp only [↓reduceIte]
            unfold intervalPaths at hin
            by_cases hxy : x.val ≤ y.val
            · rw [if_pos hxy] at hin
              rcases edgeInPath_upPath m x.val y.val y.isLt u v hin with ⟨_, hxu, huy⟩
              rw [if_pos hxu, if_pos huy, Rat.mul_one, Rat.one_mul]
              exact Rat.le_refl
            · rw [if_neg hxy] at hin
              rcases edgeInPath_downPath m x.val y.val x.isLt u v hin with ⟨hbad, _, _⟩
              omega
        have hsum := finSumRat_le (fun x => finSumRat_le (fun y => hpt x y))
        have hrhs : finSumRat m (fun x => finSumRat m (fun y =>
              (if x.val ≤ u.val then (1 : Rat) else 0) * (if u.val < y.val then (1 : Rat) else 0) *
                (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))))) =
            (((u.val + 1 : Nat) : Rat) * ((m - (u.val + 1) : Nat) : Rat)) *
              (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
          have hinner : ∀ x : Fin m, finSumRat m (fun y =>
                (if x.val ≤ u.val then (1 : Rat) else 0) * (if u.val < y.val then (1 : Rat) else 0) *
                  (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat)))) =
              (if x.val ≤ u.val then (1 : Rat) else 0) * ((m - (u.val + 1) : Nat) : Rat) *
                (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
            intro x
            rw [finSumRat_mul_right, finSumRat_mul_left, finSumRat_count_gt m u.val u.isLt]
          rw [finSumRat_congr hinner, finSumRat_mul_right, finSumRat_mul_right,
              finSumRat_count_le m u.val u.isLt]
        rw [hrhs] at hsum
        exact hsum
      exact Rat.le_trans hle_load (hstep_bound u.val u.isLt)
    · by_cases hdn : u.val = v.val + 1
      · rw [interval_adj_flow m hm u v (Or.inr hdn.symm)]
        have hle_load : edgeLoad (intervalChain m hm) (intervalPaths m) u v ≤
            (((v.val + 1 : Nat) : Rat) * ((m - (v.val + 1) : Nat) : Rat)) *
              (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
          unfold edgeLoad
          have hpt : ∀ x y : Fin m,
              (if edgeInPath u v (intervalPaths m x y) = true
               then (intervalChain m hm).pi x * (intervalChain m hm).pi y else 0) ≤
              (if v.val < x.val then (1 : Rat) else 0) * (if y.val ≤ v.val then (1 : Rat) else 0) *
                (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
            intro x y
            cases hin : edgeInPath u v (intervalPaths m x y) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h01 : ∀ (P : Prop) [Decidable P], (0 : Rat) ≤ if P then (1 : Rat) else 0 := fun P _ => by
                by_cases h : P
                · rw [if_pos h]; exact Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))
                · rw [if_neg h]; exact Rat.le_refl
              exact Rat.mul_nonneg (Rat.mul_nonneg (h01 _) (h01 _)) hsq_inv_nn
            | true =>
              simp only [↓reduceIte]
              unfold intervalPaths at hin
              by_cases hxy : x.val ≤ y.val
              · rw [if_pos hxy] at hin
                rcases edgeInPath_upPath m x.val y.val y.isLt u v hin with ⟨hbad, _, _⟩
                omega
              · rw [if_neg hxy] at hin
                rcases edgeInPath_downPath m x.val y.val x.isLt u v hin with ⟨_, hyv, hvx⟩
                rw [if_pos hvx, if_pos hyv, Rat.mul_one, Rat.one_mul]
                exact Rat.le_refl
          have hsum := finSumRat_le (fun x => finSumRat_le (fun y => hpt x y))
          have hrhs : finSumRat m (fun x => finSumRat m (fun y =>
                (if v.val < x.val then (1 : Rat) else 0) * (if y.val ≤ v.val then (1 : Rat) else 0) *
                  (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))))) =
              (((v.val + 1 : Nat) : Rat) * ((m - (v.val + 1) : Nat) : Rat)) *
                (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
            have hinner : ∀ x : Fin m, finSumRat m (fun y =>
                  (if v.val < x.val then (1 : Rat) else 0) * (if y.val ≤ v.val then (1 : Rat) else 0) *
                    (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat)))) =
                (if v.val < x.val then (1 : Rat) else 0) * ((v.val + 1 : Nat) : Rat) *
                  (((1 : Rat) / (m : Rat)) * ((1 : Rat) / (m : Rat))) := by
              intro x
              rw [finSumRat_mul_right, finSumRat_mul_left, finSumRat_count_le m v.val v.isLt]
            rw [finSumRat_congr hinner, finSumRat_mul_right, finSumRat_mul_right,
                finSumRat_count_gt m v.val v.isLt, Rat.mul_comm (((m - (v.val + 1) : Nat) : Rat))]
          rw [hrhs] at hsum
          exact hsum
        exact Rat.le_trans hle_load (hstep_bound v.val v.isLt)
      · -- Non-adjacent edge (including boundary self-loops): zero load!
        have hzero : edgeLoad (intervalChain m hm) (intervalPaths m) u v = 0 := by
          unfold edgeLoad
          trans (finSumRat m (fun _ => 0))
          · apply finSumRat_congr; intro x
            trans (finSumRat m (fun _ => 0))
            · apply finSumRat_congr; intro y
              cases hin : edgeInPath u v (intervalPaths m x y) with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]
              | true =>
                unfold intervalPaths at hin
                by_cases hxy : x.val ≤ y.val
                · rw [if_pos hxy] at hin
                  exact False.elim (hup (edgeInPath_upPath m x.val y.val y.isLt u v hin).1)
                · rw [if_neg hxy] at hin
                  exact False.elim (hdn (edgeInPath_downPath m x.val y.val x.isLt u v hin).1)
            · exact finSumRat_zero m
          · exact finSumRat_zero m
        rw [hzero]
        exact Rat.mul_nonneg (Rat.le_of_lt hrho_pos) (Rat.le_of_lt hfl)

private theorem part4_interval (m : Nat) (hm : 2 ≤ m) :
    ∃ P : ReversibleChain m,
      P.K = intervalKernel m ∧
      P.pi = uniformPi m ∧
      (∀ S : Fin m → Bool, 0 < setMeasure P S → setMeasure P S ≤ 1 / 2 →
        (1 : Rat) / (m : Rat) ≤ cheegerRatio P S) ∧
      (∃ S₀ : Fin m → Bool,
        0 < setMeasure P S₀ ∧ setMeasure P S₀ ≤ 1 / 2 ∧
        cheegerRatio P S₀ ≤ (2 : Rat) / (m : Rat)) ∧
      (∀ (n : Nat), 0 < n →
        ∃ Pn : ReversibleChain (m ^ n),
          Pn.K = prodKernel m n (by omega) P.K ∧
          Pn.pi = prodPi m n (by omega) P.pi ∧
          (∀ S : Fin (m ^ n) → Bool, 0 < setMeasure Pn S → setMeasure Pn S ≤ 1 / 2 →
            (1 : Rat) / ((n : Rat) * (m : Rat)) ≤ cheegerRatio Pn S) ∧
          (∀ f : Fin (m ^ n) → Rat,
            ((1 : Rat) / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat))) * variance Pn f ≤
              dirichletForm Pn f)) := by
  let P := intervalChain m hm
  have hcong := interval_congestion m hm
  have hm_pos : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr (by omega)
  have hm_ne : (m : Rat) ≠ 0 := rat_ne_zero_of_pos hm_pos
  have h2m2 : 2 * ((m : Rat) / 2) = (m : Rat) := by
    rw [Rat.mul_comm, rat_div_mul_cancel (rat_ne_zero_of_pos rat_two_pos)]
  refine ⟨P, rfl, rfl, ?_, ?_, ?_⟩
  · intro S hpos hle
    have h1 := part1_canonical_paths P (intervalPaths m) ((m : Rat) / 2) hcong S hpos hle
    rw [h2m2] at h1
    exact h1
  · -- Sharpness witness: `S₀ x := decide (x.val < m / 2)`
    let k := m / 2
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ m := by omega
    have hk_rat_pos : (0 : Rat) < (k : Rat) := Rat.natCast_pos.mpr hk_pos
    let S₀ : Fin m → Bool := fun x => decide (x.val < k)
    have hmeas : setMeasure P S₀ = (k : Rat) * ((1 : Rat) / (m : Rat)) := by
      unfold setMeasure
      have hc : finSumRat m (fun x => if S₀ x = true then P.pi x else 0) =
          finSumRat m (fun x => (if x.val < k then (1 : Rat) else 0) * ((1 : Rat) / (m : Rat))) := by
        apply finSumRat_congr; intro x
        dsimp only [S₀]
        by_cases hx : x.val < k
        · rw [if_pos (decide_eq_true_eq.mpr hx), if_pos hx, Rat.one_mul]; rfl
        · rw [if_neg (by rw [decide_eq_false hx]; exact Bool.false_ne_true), if_neg hx, Rat.zero_mul]
      rw [hc, finSumRat_mul_right, finSumRat_count_lt m k hk_le]
    have hmeas_pos : 0 < setMeasure P S₀ := by
      rw [hmeas]
      exact Rat.mul_pos hk_rat_pos (rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1)) hm_pos)
    have hmeas_le : setMeasure P S₀ ≤ 1 / 2 := by
      rw [hmeas, Rat.div_def 1 (m : Rat), Rat.one_mul, ← Rat.div_def]
      rw [rat_div_le_iff hm_pos, Rat.div_def 1 2, Rat.one_mul, Rat.mul_comm (2⁻¹ : Rat),
          ← Rat.div_def, rat_le_div_iff rat_two_pos]
      have h2k : 2 * k ≤ m := by omega
      have hcast : ((k * 2 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      rw [Rat.natCast_mul] at hcast
      exact hcast
    have hcut : cutFlow P S₀ = ((1 : Rat) / (m : Rat)) * (1 / 2 : Rat) := by
      unfold cutFlow
      have houter : finSumRat m (fun x =>
            if S₀ x = true then finSumRat m (fun y => if (!S₀ y) = true then ergodicFlow P x y else 0) else 0) =
          finSumRat m (fun x => if x = ⟨k - 1, by omega⟩ then ((1 : Rat) / (m : Rat)) * (1 / 2 : Rat) else 0) := by
        apply finSumRat_congr; intro x
        by_cases hxeq : x = ⟨k - 1, by omega⟩
        · subst hxeq
          have hsx : S₀ ⟨k - 1, by omega⟩ = true := decide_eq_true_eq.mpr (by dsimp only; omega)
          rw [if_pos hsx, if_pos rfl]
          have hinner : finSumRat m (fun y => if (!S₀ y) = true then ergodicFlow P ⟨k - 1, by omega⟩ y else 0) =
              finSumRat m (fun y => if y = ⟨k, by omega⟩ then ((1 : Rat) / (m : Rat)) * (1 / 2 : Rat) else 0) := by
            apply finSumRat_congr; intro y
            by_cases hyeq : y = ⟨k, by omega⟩
            · subst hyeq
              have hnsy : (!S₀ ⟨k, by omega⟩) = true := by
                dsimp only [S₀]; rw [decide_eq_false (by omega)]; rfl
              rw [if_pos hnsy, if_pos rfl]
              exact interval_adj_flow m hm ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Or.inl (by dsimp only; omega))
            · rw [if_neg hyeq]
              by_cases hnsy : (!S₀ y) = true
              · rw [if_pos hnsy]
                have hyge : k ≤ y.val := by
                  dsimp only [S₀] at hnsy
                  by_cases hlt : y.val < k
                  · rw [decide_eq_true_eq.mpr hlt] at hnsy; exact Bool.noConfusion hnsy
                  · omega
                have hyne : y.val ≠ k := fun h => hyeq (Fin.ext h)
                unfold ergodicFlow P intervalChain uniformPi intervalKernel
                dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.mul_zero]
              · rw [if_neg hnsy]
          rw [hinner, finSumRat_ite_eq]
        · rw [if_neg hxeq]
          by_cases hsx : S₀ x = true
          · rw [if_pos hsx]
            have hxlt : x.val < k := decide_eq_true_eq.mp hsx
            have hxne : x.val ≠ k - 1 := fun h => hxeq (Fin.ext h)
            trans (finSumRat m (fun _ => 0))
            · apply finSumRat_congr; intro y
              by_cases hnsy : (!S₀ y) = true
              · rw [if_pos hnsy]
                have hyge : k ≤ y.val := by
                  dsimp only [S₀] at hnsy
                  by_cases hlt : y.val < k
                  · rw [decide_eq_true_eq.mpr hlt] at hnsy; exact Bool.noConfusion hnsy
                  · omega
                unfold ergodicFlow P intervalChain uniformPi intervalKernel
                dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    Rat.add_zero, Rat.add_zero, Rat.add_zero, Rat.mul_zero]
              · rw [if_neg hnsy]
            · exact finSumRat_zero m
          · rw [if_neg hsx]
      rw [houter, finSumRat_ite_eq]
    refine ⟨S₀, hmeas_pos, hmeas_le, ?_⟩
    unfold cheegerRatio
    rw [hcut, hmeas]
    have hch_eq : (((1 : Rat) / (m : Rat)) * (1 / 2 : Rat)) / ((k : Rat) * ((1 : Rat) / (m : Rat))) =
        (1 : Rat) / (2 * (k : Rat)) := by
      have h2k_pos : (0 : Rat) < 2 * (k : Rat) := Rat.mul_pos rat_two_pos hk_rat_pos
      have hdenom_ne : (k : Rat) * ((1 : Rat) / (m : Rat)) ≠ 0 :=
        rat_ne_zero_of_pos (Rat.mul_pos hk_rat_pos (rat_div_pos (Rat.natCast_pos.mpr (by omega : 0 < 1)) hm_pos))
      have hmul : ((1 : Rat) / (2 * (k : Rat))) * ((k : Rat) * ((1 : Rat) / (m : Rat))) =
          ((1 : Rat) / (m : Rat)) * (1 / 2 : Rat) := by
        rw [Rat.div_def 1 (2 * (k : Rat)), Rat.one_mul, Rat.mul_comm (k : Rat),
            ← Rat.mul_assoc ((2 * (k : Rat))⁻¹), Rat.mul_comm ((2 * (k : Rat))⁻¹),
            Rat.mul_assoc ((1 : Rat) / (m : Rat))]
        congr 1
        have h2k_ne : (2 * (k : Rat)) ≠ 0 := rat_ne_zero_of_pos h2k_pos
        have h1 : (2 * (k : Rat))⁻¹ * (k : Rat) * 2 = 1 := by
          rw [Rat.mul_assoc, Rat.mul_comm (k : Rat) 2, Rat.inv_mul_cancel (2 * (k : Rat)) h2k_ne]
        have h2 := congrArg (fun z => z * (1 / 2 : Rat)) h1
        rw [Rat.mul_assoc, rat_two_mul_half, Rat.mul_one, Rat.one_mul] at h2
        exact h2
      rw [← hmul, rat_mul_div_cancel hdenom_ne]
    rw [hch_eq]
    have h2k_pos : (0 : Rat) < 2 * (k : Rat) := Rat.mul_pos rat_two_pos hk_rat_pos
    rw [rat_div_le_iff h2k_pos, Rat.div_def 2 (m : Rat), Rat.mul_assoc, Rat.mul_comm ((m : Rat)⁻¹),
        ← Rat.mul_assoc, ← Rat.div_def, rat_le_div_iff hm_pos, Rat.one_mul]
    have h4k : m ≤ 4 * k := by omega
    have hcast : (m : Rat) ≤ ((4 * k : Nat) : Rat) := Rat.natCast_le_natCast.mpr h4k
    have h4_eq : ((4 : Nat) : Rat) = 2 * 2 := by
      have h22 : ((2 + 2 : Nat) : Rat) = (2 : Rat) + 2 := Rat.natCast_add 2 2
      have h11 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
      change ((2 + 2 : Nat) : Rat) = 2 * 2
      rw [h22, ← h11, Rat.add_mul, Rat.one_mul]
    rw [Rat.natCast_mul, h4_eq, Rat.mul_assoc] at hcast
    exact hcast
  · -- Product interval chain `P_m^{⊗ n}` via Part 3 + Part 2!
    intro n hn
    obtain ⟨Pn, hPnK, hPnpi, hPntens⟩ := part3_product_chain m n (by omega) hn P
    obtain ⟨_, _, hPncheeger⟩ := hPntens (intervalPaths m) ((m : Rat) / 2) hcong
    have hnm_eq : 2 * (n : Rat) * ((m : Rat) / 2) = (n : Rat) * (m : Rat) := by
      rw [Rat.mul_comm 2 (n : Rat), Rat.mul_assoc (n : Rat) 2, h2m2]
    have hcheeger_Pn : ∀ S : Fin (m ^ n) → Bool, 0 < setMeasure Pn S → setMeasure Pn S ≤ 1 / 2 →
        (1 : Rat) / ((n : Rat) * (m : Rat)) ≤ cheegerRatio Pn S := by
      intro S hpos hle
      have h1 := hPncheeger S hpos hle
      rw [hnm_eq] at h1
      exact h1
    refine ⟨Pn, hPnK, hPnpi, hcheeger_Pn, ?_⟩
    intro f
    have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
    have hnm_pos : (0 : Rat) < (n : Rat) * (m : Rat) := Rat.mul_pos hn_pos hm_pos
    have hPhi_nn : 0 ≤ (1 : Rat) / ((n : Rat) * (m : Rat)) :=
      rat_div_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr (by omega : 0 < 1))) (Rat.le_of_lt hnm_pos)
    have hspec := part2_lower Pn ((1 : Rat) / ((n : Rat) * (m : Rat))) hPhi_nn hcheeger_Pn f
    have hcoef : ((1 : Rat) / ((n : Rat) * (m : Rat))) * ((1 : Rat) / ((n : Rat) * (m : Rat))) / 2 =
        (1 : Rat) / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat)) := by
      have h2_ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos rat_two_pos
      have hn_ne : (n : Rat) ≠ 0 := rat_ne_zero_of_pos hn_pos
      have hnm_ne : (n : Rat) * (m : Rat) ≠ 0 := rat_ne_zero_of_pos hnm_pos
      have hdenom_pos : (0 : Rat) < 2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat) :=
        Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos rat_two_pos hn_pos) hn_pos) hm_pos) hm_pos
      have hdenom_ne : 2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat) ≠ 0 :=
        rat_ne_zero_of_pos hdenom_pos
      have hdenom_eq : 2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat) =
          2 * (((n : Rat) * (m : Rat)) * ((n : Rat) * (m : Rat))) := by
        rw [rat_mul4 (n : Rat) (m : Rat) (n : Rat) (m : Rat), ← Rat.mul_assoc 2,
            Rat.mul_assoc (2 * (n : Rat) * (n : Rat)), Rat.mul_assoc 2 (n : Rat)]
      have hprod1 : (((1 : Rat) / ((n : Rat) * (m : Rat))) * ((1 : Rat) / ((n : Rat) * (m : Rat))) / 2) *
          (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat)) = 1 := by
        rw [hdenom_eq, ← Rat.mul_assoc _ 2, rat_div_mul_cancel h2_ne,
            rat_mul4, Rat.mul_comm ((1 : Rat) / ((n : Rat) * (m : Rat))),
            Rat.mul_comm ((n : Rat) * (m : Rat)) ((1 : Rat) / ((n : Rat) * (m : Rat))),
            rat_div_mul_cancel hnm_ne, Rat.mul_one]
      have h1 := congrArg (fun z => z / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat))) hprod1
      rw [rat_mul_div_cancel hdenom_ne] at h1
      exact h1
    rw [hcoef] at hspec
    exact hspec

/-! ### 5.3 Main Theorem Assembly -/

private theorem main_proof :
    (∀ (N : Nat) (C : ReversibleChain N) (paths : Fin N → Fin N → List (Fin N)) (rho : Rat),
      HasCongestionBound C paths rho →
      ∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        (1 : Rat) / (2 * rho) ≤ cheegerRatio C S) ∧
    (∀ (N : Nat) (C : ReversibleChain N),
      (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        let indS : Fin N → Rat := fun x => if S x then 1 else 0
        0 < variance C indS ∧
        dirichletForm C indS ≤ 2 * cheegerRatio C S * variance C indS) ∧
      (∀ Phi : Rat, 0 ≤ Phi →
        (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
          Phi ≤ cheegerRatio C S) →
        ∀ f : Fin N → Rat,
          (Phi * Phi / 2) * variance C f ≤ dirichletForm C f)) ∧
    (∀ (M n : Nat) (hM : 0 < M), 0 < n → ∀ (C : ReversibleChain M),
      ∃ Cprod : ReversibleChain (M ^ n),
        Cprod.K = prodKernel M n hM C.K ∧
        Cprod.pi = prodPi M n hM C.pi ∧
        (∀ (paths : Fin M → Fin M → List (Fin M)) (rho : Rat),
          HasCongestionBound C paths rho →
          ∃ prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)),
            HasCongestionBound Cprod prodPaths ((n : Rat) * rho) ∧
            (∀ S : Fin (M ^ n) → Bool, 0 < setMeasure Cprod S → setMeasure Cprod S ≤ 1 / 2 →
              (1 : Rat) / (2 * (n : Rat) * rho) ≤ cheegerRatio Cprod S))) ∧
    ((∀ (n : Nat), 0 < n →
      ∃ Q : ReversibleChain (2 ^ n),
        Q.K = prodKernel 2 n (by omega) twoPointKernel ∧
        Q.pi = prodPi 2 n (by omega) (uniformPi 2) ∧
        (∀ S : Fin (2 ^ n) → Bool, 0 < setMeasure Q S → setMeasure Q S ≤ 1 / 2 →
          (1 : Rat) / (n : Rat) ≤ cheegerRatio Q S) ∧
        (∃ S₀ : Fin (2 ^ n) → Bool,
          setMeasure Q S₀ = 1 / 2 ∧ cheegerRatio Q S₀ = (1 : Rat) / (n : Rat))) ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ P : ReversibleChain m,
        P.K = intervalKernel m ∧
        P.pi = uniformPi m ∧
        (∀ S : Fin m → Bool, 0 < setMeasure P S → setMeasure P S ≤ 1 / 2 →
          (1 : Rat) / (m : Rat) ≤ cheegerRatio P S) ∧
        (∃ S₀ : Fin m → Bool,
          0 < setMeasure P S₀ ∧ setMeasure P S₀ ≤ 1 / 2 ∧
          cheegerRatio P S₀ ≤ (2 : Rat) / (m : Rat)) ∧
        (∀ (n : Nat), 0 < n →
          ∃ Pn : ReversibleChain (m ^ n),
            Pn.K = prodKernel m n (by omega) P.K ∧
            Pn.pi = prodPi m n (by omega) P.pi ∧
            (∀ S : Fin (m ^ n) → Bool, 0 < setMeasure Pn S → setMeasure Pn S ≤ 1 / 2 →
              (1 : Rat) / ((n : Rat) * (m : Rat)) ≤ cheegerRatio Pn S) ∧
            (∀ f : Fin (m ^ n) → Rat,
              ((1 : Rat) / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat))) * variance Pn f ≤
                dirichletForm Pn f)))) :=
  ⟨fun _ C paths rho hcong S hpos hle => part1_canonical_paths C paths rho hcong S hpos hle,
   fun _ C => ⟨fun S hpos hle => part2_upper C S hpos hle,
               fun Phi hPhi hch f => part2_lower C Phi hPhi hch f⟩,
   part3_product_chain,
   ⟨part4_hypercube, part4_interval⟩⟩

end OMA.P_mo_125849

theorem OMA.solution : type_of% @OMA.S_mo_125849.main := OMA.P_mo_125849.main_proof
