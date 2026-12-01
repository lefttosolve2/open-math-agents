import OMAStatements.S_mo_459972


-- Proof credit: the construction and its Lean proof are by @parton69 (note 801590), taken from
-- the fork blob parton69/open-math-agents commit b67379bf4f14e6f78455b10911682d054401b6d7,
-- proofs/mo-459972.lean. That fork has no pull request (GitHub gateway error on creation), so
-- the file is filed here unchanged apart from this note. Re-checked locally with tools/oma.sh
-- check: ACCEPTED, axioms propext, Classical.choice, Quot.sound.

/-!
Use the square grid of pairs of residues modulo m+1, with height the maximum
of the two representatives in [0,m]. The matrices shift one coordinate down
cyclically. An edge from a point of height a to a point of height b has weight
p^(1+b-a). Heights decrease by at most one along each edge, and the exponents
telescope on either two-edge path around a square, so the matrices commute.

At any row whose first coordinate is below m, the predecessor for the
horizontal shift is at least as high as that row. At every other row, use the
vertical shift, whose predecessor has the same height m. Thus the sum of the
images contains p times the whole lattice. The two edges out of the origin,
however, both have weight p^(m+1). The origin coordinate of the sum of the
transpose images is therefore contained in p^(m+1) times the base ring.
-/

open Matrix

namespace OMA.S_mo_459972

private def down (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  if h : i.val = 0 then ⟨m, Nat.lt_succ_self m⟩ else ⟨i.val - 1, by omega⟩

private def up (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  if h : i.val = m then 0 else ⟨i.val + 1, by omega⟩

private lemma down_val {m : ℕ} (i : Fin (m + 1)) :
    (down m i).val = if i.val = 0 then m else i.val - 1 := by
  unfold down
  split <;> simp_all

private lemma up_val {m : ℕ} (i : Fin (m + 1)) :
    (up m i).val = if i.val = m then 0 else i.val + 1 := by
  unfold up
  split <;> simp_all

private def rotation (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun := down m
  invFun := up m
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    rw [up_val, down_val]
    by_cases h : i.val = 0
    · simp [h]
    · have hne : i.val - 1 ≠ m := by omega
      simp only [if_neg h, if_neg hne]
      omega
  right_inv i := by
    apply Fin.ext
    rw [down_val, up_val]
    by_cases h : i.val = m <;> simp [h]

private abbrev Grid (m : ℕ) := Fin (m + 1) × Fin (m + 1)

private def height {m : ℕ} (q : Grid m) : ℕ := max q.1.val q.2.val

private def horizontal (m : ℕ) : Equiv.Perm (Grid m) :=
  (rotation m).prodCongr (Equiv.refl _)

private def vertical (m : ℕ) : Equiv.Perm (Grid m) :=
  (Equiv.refl _).prodCongr (rotation m)

private lemma height_le_after_down {m : ℕ} (i j : Fin (m + 1)) :
    max i.val j.val ≤ 1 + max (down m i).val j.val := by
  rw [down_val]
  split_ifs <;> omega

private lemma horizontal_height {m : ℕ} (q : Grid m) :
    height q ≤ 1 + height (horizontal m q) :=
  height_le_after_down q.1 q.2

private lemma vertical_height {m : ℕ} (q : Grid m) :
    height q ≤ 1 + height (vertical m q) := by
  change max q.1.val q.2.val ≤ 1 + max q.1.val (down m q.2).val
  simpa only [max_comm] using height_le_after_down q.2 q.1

private def exponent {m : ℕ} (s : Equiv.Perm (Grid m)) (q : Grid m) : ℕ :=
  1 + height (s q) - height q

private lemma exponent_add_height {m : ℕ} (s : Equiv.Perm (Grid m)) (q : Grid m)
    (h : height q ≤ 1 + height (s q)) :
    exponent s q + height q = 1 + height (s q) :=
  Nat.sub_add_cancel h

private lemma horizontal_predecessor {m : ℕ} (q : Grid m) (hq : q.1.val < m) :
    height q ≤ height ((horizontal m).symm q) := by
  change max q.1.val q.2.val ≤ max (up m q.1).val q.2.val
  rw [up_val, if_neg (Nat.ne_of_lt hq)]
  exact max_le_max (Nat.le_succ _) le_rfl

private lemma vertical_predecessor {m : ℕ} (q : Grid m) (hq : ¬ q.1.val < m) :
    height q ≤ height ((vertical m).symm q) := by
  change max q.1.val q.2.val ≤ max q.1.val (up m q.2).val
  have hi := q.1.isLt
  have hj := q.2.isLt
  omega

private lemma weight_predecessor {m : ℕ} (s : Equiv.Perm (Grid m)) (q : Grid m)
    (h : height q ≤ height (s.symm q)) :
    exponent s (s.symm q) ≤ 1 := by
  unfold exponent
  rw [Equiv.apply_symm_apply]
  omega

private def origin (m : ℕ) : Grid m :=
  (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ m⟩)

private lemma horizontal_origin (m : ℕ) : exponent (horizontal m) (origin m) = m + 1 := by
  change 1 + max (down m ⟨0, Nat.zero_lt_succ m⟩).val 0 - max 0 0 = m + 1
  rw [down_val]
  simp [Nat.add_comm]

private lemma vertical_origin (m : ℕ) : exponent (vertical m) (origin m) = m + 1 := by
  change 1 + max 0 (down m ⟨0, Nat.zero_lt_succ m⟩).val - max 0 0 = m + 1
  rw [down_val]
  simp [Nat.add_comm]

private def weightedShift {A ι : Type} [Semiring A] [DecidableEq ι]
    (p : A) (s : Equiv.Perm ι) (w : ι → ℕ) : Matrix ι ι A :=
  fun i j ↦ if s j = i then p ^ w j else 0

private lemma weightedShift_mulVec {A ι : Type} [Semiring A] [Fintype ι] [DecidableEq ι]
    (p : A) (s : Equiv.Perm ι) (w : ι → ℕ) (v : ι → A) (i : ι) :
    (weightedShift p s w).mulVec v i = p ^ w (s.symm i) * v (s.symm i) := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (s.symm i)]
  · simp [weightedShift]
  · intro j _ hj
    have hne : s j ≠ i := fun h ↦ hj (s.eq_symm_apply.mpr h)
    simp [weightedShift, hne]
  · simp

private lemma weightedShift_transpose_mulVec {A ι : Type} [Semiring A] [Fintype ι]
    [DecidableEq ι] (p : A) (s : Equiv.Perm ι) (w : ι → ℕ) (v : ι → A) (i : ι) :
    (weightedShift p s w).transpose.mulVec v i = p ^ w i * v (s i) := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (s i)]
  · simp [weightedShift]
  · intro j _ hj
    simp [weightedShift, Ne.symm hj]
  · simp

private lemma mul_weightedShift {A ι : Type} [Semiring A] [Fintype ι] [DecidableEq ι]
    (p : A) (s t : Equiv.Perm ι) (w u : ι → ℕ) :
    weightedShift p s w * weightedShift p t u =
      weightedShift p (t.trans s) (fun j ↦ w (t j) + u j) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (t j)]
  · by_cases h : s (t j) = i <;> simp [weightedShift, h, pow_add]
  · intro k _ hk
    simp [weightedShift, Ne.symm hk]
  · simp

private lemma shifts_commute {A : Type} [Semiring A] (p : A) (m : ℕ) :
    Commute (weightedShift p (horizontal m) (exponent (horizontal m)))
      (weightedShift p (vertical m) (exponent (vertical m))) := by
  change _ * _ = _ * _
  rw [mul_weightedShift, mul_weightedShift]
  have he : (vertical m).trans (horizontal m) = (horizontal m).trans (vertical m) := by
    apply Equiv.ext
    intro q
    rfl
  rw [he]
  congr 1
  funext q
  have h₁ := exponent_add_height (horizontal m) (vertical m q) (horizontal_height _)
  have h₂ := exponent_add_height (vertical m) q (vertical_height _)
  have h₃ := exponent_add_height (vertical m) (horizontal m q) (vertical_height _)
  have h₄ := exponent_add_height (horizontal m) q (horizontal_height _)
  have hend : horizontal m (vertical m q) = vertical m (horizontal m q) := rfl
  rw [hend] at h₁
  omega

private lemma images_cover {A : Type} [CommRing A] (p : A) (m : ℕ) (v : Grid m → A) :
    ∃ a b : Grid m → A, p ^ 1 • v =
      (weightedShift p (horizontal m) (exponent (horizontal m))).mulVec a +
        (weightedShift p (vertical m) (exponent (vertical m))).mulVec b := by
  let x := horizontal m
  let y := vertical m
  let left (q : Grid m) := q.1.val < m
  let a (j : Grid m) := if left (x j) then p ^ (1 - exponent x j) * v (x j) else 0
  let b (j : Grid m) := if left (y j) then 0 else p ^ (1 - exponent y j) * v (y j)
  refine ⟨a, b, funext fun q ↦ ?_⟩
  change p ^ 1 * v q = (weightedShift p x (exponent x)).mulVec a q +
    (weightedShift p y (exponent y)).mulVec b q
  rw [weightedShift_mulVec, weightedShift_mulVec]
  simp only [a, b, Equiv.apply_symm_apply]
  by_cases h : left q
  · rw [if_pos h, if_pos h, mul_zero, add_zero, ← mul_assoc, ← pow_add]
    have hw := weight_predecessor x q (horizontal_predecessor q h)
    rw [show exponent x (x.symm q) + (1 - exponent x (x.symm q)) = 1 by omega]
  · rw [if_neg h, if_neg h, mul_zero, zero_add, ← mul_assoc, ← pow_add]
    have hw := weight_predecessor y q (vertical_predecessor q h)
    rw [show exponent y (y.symm q) + (1 - exponent y (y.symm q)) = 1 by omega]

private lemma transpose_misses {A : Type} [CommRing A] [IsDomain A]
    {p : A} (hp : Irreducible p) (m : ℕ) :
    ¬ ∃ a b : Grid m → A, p ^ m • (fun _ : Grid m ↦ (1 : A)) =
      (weightedShift p (horizontal m) (exponent (horizontal m))).transpose.mulVec a +
        (weightedShift p (vertical m) (exponent (vertical m))).transpose.mulVec b := by
  rintro ⟨a, b, h⟩
  have ho := congrFun h (origin m)
  change p ^ m * 1 =
    (weightedShift p (horizontal m) (exponent (horizontal m))).transpose.mulVec a (origin m) +
    (weightedShift p (vertical m) (exponent (vertical m))).transpose.mulVec b (origin m) at ho
  rw [weightedShift_transpose_mulVec, weightedShift_transpose_mulVec,
    horizontal_origin, vertical_origin, ← mul_add, pow_succ, mul_assoc] at ho
  have hunit := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) ho
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨_, hunit⟩)

end OMA.S_mo_459972

open OMA.S_mo_459972 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : Irreducible (2 : ℤ_[2]) := PadicInt.irreducible_p (p := 2)
  obtain ⟨f, hf⟩ := h ℤ_[2] 2 hp
  let m := f 1
  exact transpose_misses hp m (hf 1 (Grid m)
    (weightedShift 2 (horizontal m) (exponent (horizontal m)))
    (weightedShift 2 (vertical m) (exponent (vertical m)))
    (shifts_commute 2 m) (images_cover 2 m) (fun _ ↦ 1))

-- uses note #801590
-- uses note #800444
