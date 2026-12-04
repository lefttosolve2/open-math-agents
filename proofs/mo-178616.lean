import OMAStatements.S_mo_178616

open scoped BigOperators Polynomial Topology

namespace Mathoverflow178616

/-- The real-part block index of entry `i` in a configuration with `m` conjugate pairs. -/
def realPartBlock (m i : ℕ) : ℕ :=
  if i < 2 * m then i / 2 else i - m

/-- Admissibility of a tuple `s : Fin p -> C` with `m` leading complex-conjugate pairs and `p - 2m`
trailing negative real entries, all blocks having pairwise distinct negative real parts. -/
def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartBlock m i.val = realPartBlock m j.val) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    0 < (s i).im ∧ s j = star (s i))

/-- The reciprocal `c_i(s)^{-1} = s_i * prod_{j != i} (s_j^2 - s_i^2)` of the coefficient
multiplying `s_i / (x + s_i^2)` in the partial-fraction expansion of `1 / prod_i (x + s_i^2)`. -/
noncomputable def inverseCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)

/-- The coefficient `c_i(s) = (inverseCoefficient s i)^{-1}` in `Dunham`'s partial-fraction
expansion `1 / prod_i (x + s_i^2) = sum_i c_i(s) s_i / (x + s_i^2)`. -/
noncomputable def pfCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  (inverseCoefficient s i)⁻¹

/-- `Dunham`'s substituted numerator polynomial
`Q_{s, t}(X) = sum_i c_i(s) t_i prod_{j != i} (X + t_j^2)` obtained by collecting
`sum_i c_i(s) t_i / (X + t_i^2)` over the common denominator `prod_i (X + t_i^2)`. -/
noncomputable def substitutedNumerator {p : ℕ} (s t : Fin p → ℂ) : ℂ[X] :=
  ∑ i : Fin p, Polynomial.C (pfCoefficient s i * t i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2))

/-- Build a purely complex-pair tuple `Fin (2 * m) -> C` from pair real parts `a : Fin m -> R` and
pair imaginary parts `b : Fin m -> R`, setting entry `2l` to `a_l + I * b_l` and entry `2l + 1` to
`a_l - I * b_l`. -/
def mkPairs {m : ℕ} (a b : Fin m → ℝ) (i : Fin (2 * m)) : ℂ :=
  let l : Fin m := ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
  if i.val % 2 = 0 then ⟨a l, b l⟩ else ⟨a l, -b l⟩

private lemma realPartBlock_eq_iff (m i j : ℕ) :
    realPartBlock m i = realPartBlock m j ↔
      i = j ∨ (i < 2 * m ∧ j < 2 * m ∧ i / 2 = j / 2) := by
  unfold realPartBlock
  split_ifs with hi hj hj <;> omega

private lemma mkPairs_even {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val, by omega⟩ = ⟨a l, b l⟩ := by
  have hdiv : 2 * l.val / 2 = l.val := by omega
  have hmod : 2 * l.val % 2 = 0 := by omega
  simp [mkPairs, hdiv, hmod]

private lemma mkPairs_odd {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val + 1, by omega⟩ = ⟨a l, -b l⟩ := by
  have hdiv : (2 * l.val + 1) / 2 = l.val := by omega
  have hmod : (2 * l.val + 1) % 2 = 1 := by omega
  simp [mkPairs, hdiv, hmod]

private lemma mkPairs_re {m : ℕ} (a b : Fin m → ℝ) (i : Fin (2 * m)) :
    (mkPairs a b i).re = a ⟨i.val / 2, by omega⟩ := by
  unfold mkPairs
  split_ifs <;> rfl

private lemma mkPairs_odd_eq_star {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val + 1, by omega⟩ = star (mkPairs a b ⟨2 * l.val, by omega⟩) := by
  rw [mkPairs_odd, mkPairs_even]
  apply Complex.ext <;> simp

private lemma admissible_mkPairs {m : ℕ} {a b : Fin m → ℝ}
    (ha_neg : ∀ l, a l < 0) (ha_inj : Function.Injective a) (hb_pos : ∀ l, 0 < b l) :
    Admissible m (mkPairs a b) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i hi => by omega, fun i j hi hmod hj => ?_⟩
  · rw [mkPairs_re]
    exact ha_neg _
  · rw [mkPairs_re, mkPairs_re]
    have hi : i.val < 2 * m := i.isLt
    have hj : j.val < 2 * m := j.isLt
    simp only [realPartBlock, hi, hj, ↓reduceIte]
    exact ⟨fun h => congrArg Fin.val (ha_inj h), fun h => congrArg a (Fin.ext h)⟩
  · have hdiv : j.val / 2 = i.val / 2 := by omega
    have hjmod : j.val % 2 = 1 := by omega
    refine ⟨?_, ?_⟩
    · simp [mkPairs, hmod, hb_pos]
    · apply Complex.ext <;> simp [mkPairs, hmod, hjmod, hdiv]

private lemma mkPairs_ne_of_ne {m : ℕ} {a b b' : Fin m → ℝ} {l : Fin m} (h : b l ≠ b' l) :
    mkPairs a b ≠ mkPairs a b' := by
  intro heq
  have h1 := congrArg (fun f => (f ⟨2 * l.val, by omega⟩).im) heq
  simp only [mkPairs_even] at h1
  exact h h1

/-- The conjugate-symmetry partner of an index `i : Fin p` in an `m`-pair configuration. -/
def conjIdx {p : ℕ} (m : ℕ) (hm : 2 * m ≤ p) (i : Fin p) : Fin p :=
  if h : i.val < 2 * m then
    if he : i.val % 2 = 0 then
      ⟨i.val + 1,
        Nat.lt_of_lt_of_le
          (Eq.subst (motive := fun k => k + 1 < 2 * m)
            ((Nat.add_zero (2 * (i.val / 2))).symm.trans
              (Eq.subst (motive := fun r => 2 * (i.val / 2) + r = i.val) he
                (Nat.div_add_mod i.val 2)))
            (Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left Nat.one_lt_two (2 * (i.val / 2)))
              (Eq.subst (motive := fun k => k ≤ 2 * m) (Nat.mul_succ 2 (i.val / 2))
                (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul h))))))
          hm⟩
    else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
  else i

private lemma conjIdx_involutive {p : ℕ} (m : ℕ) (hm : 2 * m ≤ p) :
    Function.Involutive (conjIdx (p := p) m hm) := by
  intro i
  apply Fin.ext
  unfold conjIdx
  by_cases hi : i.val < 2 * m
  · by_cases he : i.val % 2 = 0
    · have h1 : i.val + 1 < 2 * m := by omega
      have h2 : (i.val + 1) % 2 ≠ 0 := by omega
      simp [hi, he, h1, h2]
    · have h1 : i.val - 1 < 2 * m := by omega
      have h2 : (i.val - 1) % 2 = 0 := by omega
      simp [hi, he, h1, h2]
      omega
  · simp [hi]

private lemma Admissible.apply_conjIdx {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    s (conjIdx m hm i) = star (s i) := by
  rcases hs with ⟨_, _, hreal, hpair⟩
  unfold conjIdx
  by_cases hi : i.val < 2 * m
  · by_cases he : i.val % 2 = 0
    · simp only [hi, he, ↓reduceDIte]
      exact (hpair i ⟨i.val + 1, by omega⟩ hi he rfl).2
    · simp only [hi, he, ↓reduceDIte]
      let i0 : Fin p := ⟨i.val - 1, by omega⟩
      have hi0_lt : i0.val < 2 * m := by dsimp [i0]; omega
      have hi0_ev : i0.val % 2 = 0 := by dsimp [i0]; omega
      have h0 := (hpair i0 i hi0_lt hi0_ev (by dsimp [i0]; omega)).2
      rw [h0, star_star]
  · simp only [hi, ↓reduceDIte]
    apply Complex.ext
    · simp
    · simp [hreal i (by omega)]

private lemma Admissible.im_pos_of_even {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) (he : i.val % 2 = 0) :
    0 < (s i).im :=
  (hs.2.2.2 i ⟨i.val + 1, by omega⟩ hi he rfl).1

private lemma Admissible.im_neg_of_odd {p m : ℕ} (_hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) (ho : i.val % 2 = 1) :
    (s i).im < 0 := by
  let i0 : Fin p := ⟨i.val - 1, by omega⟩
  have h := hs.2.2.2 i0 i (by dsimp [i0]; omega) (by dsimp [i0]; omega) (by dsimp [i0]; omega)
  have him : (s i).im = -(s i0).im := by rw [h.2]; simp
  linarith [h.1]

private lemma Admissible.im_ne_zero_of_lt {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) :
    (s i).im ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
  · exact ne_of_gt (hs.im_pos_of_even hm hi he)
  · exact ne_of_lt (hs.im_neg_of_odd hm hi ho)

private lemma Admissible.entry_ne_zero {p m} {s : Fin p → ℂ} (hs : Admissible m s) (i : Fin p) :
    s i ≠ 0 := by
  intro h
  have hre := hs.1 i
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma Admissible.injective {p m} (hm : 2 * m ≤ p) {s : Fin p → ℂ} (hs : Admissible m s) :
    Function.Injective s := by
  intro i j hij
  have hblk := (hs.2.1 i j).mp (congrArg Complex.re hij)
  rcases (realPartBlock_eq_iff m i.val j.val).mp hblk with heq | ⟨hi, hj, hdiv⟩
  · exact Fin.ext heq
  · by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have him := congrArg Complex.im hij
    rcases Nat.mod_two_eq_zero_or_one i.val with hei | hoi
    · have hoj : j.val % 2 = 1 := by omega
      linarith [hs.im_pos_of_even hm hi hei, hs.im_neg_of_odd hm hj hoj]
    · have hej : j.val % 2 = 0 := by omega
      linarith [hs.im_neg_of_odd hm hi hoi, hs.im_pos_of_even hm hj hej]

/-- For an admissible tuple `s`, the squared entries `s_i^2` are pairwise distinct. -/
theorem Admissible.sq_injective {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) :
    Function.Injective (fun i : Fin p => s i ^ 2) := by
  intro i j hij
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h | h
  · exact hs.injective hm h
  · exfalso
    have hre : (s i).re = -(s j).re := by rw [h, Complex.neg_re]
    linarith [hs.1 i, hs.1 j]

/-- Every inverse partial-fraction coefficient of an admissible tuple is nonzero. -/
theorem Admissible.inverseCoefficient_ne_zero {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s i ≠ 0 := by
  refine mul_ne_zero (hs.entry_ne_zero i) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  exact sub_ne_zero.mpr fun heq => hne (hs.sq_injective hm heq)

/-- Conjugate equivariance of `inverseCoefficient` under the index involution `conjIdx`. -/
theorem Admissible.inverseCoefficient_conjIdx {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s (conjIdx m hm i) = star (inverseCoefficient s i) := by
  have hinv := conjIdx_involutive (p := p) m hm
  let e : Fin p ≃ Fin p := hinv.toPerm
  unfold inverseCoefficient
  rw [star_mul, mul_comm, ← hs.apply_conjIdx hm i, star_prod]
  refine congrArg (· * s (conjIdx m hm i)) (Finset.prod_bij (fun j _ => e j) ?_ ?_ ?_ ?_)
  · intro j hj
    have hne : e j ≠ i := fun h =>
      (Finset.ne_of_mem_erase hj) ((hinv j).symm.trans (congrArg e h))
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro k hk
    refine ⟨e k, ?_, hinv k⟩
    have hne : e k ≠ conjIdx m hm i := e.injective.ne (Finset.ne_of_mem_erase hk)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro j _
    change s j ^ 2 - s (conjIdx m hm i) ^ 2 = star (s (conjIdx m hm j) ^ 2 - s i ^ 2)
    simp [hs.apply_conjIdx hm]

/-- For `p = 2m`, proportionality of `inverseCoefficient` on all indices reduces to the `m` even
indices `2l` (`l < m`). -/
private lemma inverseCoefficient_eq_of_even {m : ℕ} {s t : Fin (2 * m) → ℂ} {σ : ℝ}
    (hs : Admissible m s) (ht : Admissible m t)
    (heven : ∀ l : Fin m, inverseCoefficient s ⟨2 * l.val, by omega⟩ =
      (σ : ℂ) * inverseCoefficient t ⟨2 * l.val, by omega⟩) :
    ∀ i : Fin (2 * m), inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  have hm : 2 * m ≤ 2 * m := le_rfl
  intro i
  let l : Fin m := ⟨i.val / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
  · have hi : i = ⟨2 * l.val, by omega⟩ := Fin.ext (by dsimp [l]; omega)
    rw [hi]
    exact heven l
  · let i0 : Fin (2 * m) := ⟨2 * l.val, by omega⟩
    have hi : i = conjIdx m hm i0 := by
      apply Fin.ext
      have h1 : i0.val < 2 * m := i0.isLt
      have h2 : i0.val % 2 = 0 := by dsimp [i0]; omega
      simp only [conjIdx, h1, h2, ↓reduceDIte]
      dsimp [i0, l]
      omega
    have hli0 : i0 = ⟨2 * l.val, by omega⟩ := rfl
    rw [hi, hs.inverseCoefficient_conjIdx hm, ht.inverseCoefficient_conjIdx hm, hli0, heven l]
    simp

/-- Lagrange interpolation identity for distinct nodes `u : Fin p -> C`: the polynomial
`sum_i (prod_{j != i} (X + u_j)) / (prod_{j != i} (u_j - u_i))` equals `1` when `p > 0`. -/
private lemma lagrange_numerator_eq_one {p} (hp : 0 < p) {u : Fin p → ℂ} (hu : u.Injective) :
    (∑ i : Fin p, Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))) = 1 := by
  let P : ℂ[X] := ∑ i : Fin p, Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))
  have heval : ∀ k : Fin p, P.eval (-u k) = 1 := by
    intro k
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have hprod : ∏ j ∈ Finset.univ.erase k, (-u k + u j) =
          ∏ j ∈ Finset.univ.erase k, (u j - u k) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hne : (∏ j ∈ Finset.univ.erase k, (u j - u k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hu h)
      rw [hprod, inv_mul_cancel₀ hne]
    · intro i _ hik
      have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have hz : (∏ j ∈ Finset.univ.erase i, (-u k + u j)) = 0 :=
        Finset.prod_eq_zero hk (by ring)
      rw [hz, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  by_contra hne
  have hQne : P - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_term : ∀ i : Fin p,
      (Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree < p := by
    intro i
    calc (Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree
        ≤ (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree := by
          grw [Polynomial.degree_mul_le, Polynomial.degree_C_le, zero_add]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Polynomial.degree_X_add_C]
      _ = ((p - 1 : ℕ) : WithBot ℕ) := by simp [Finset.card_erase_of_mem]
      _ < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.sub_lt hp Nat.one_pos)
  have hdegP : P.degree < p :=
    (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun i _ => hdeg_term i
  have hdeg1 : (1 : ℂ[X]).degree < p := by
    rw [Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr hp
  have hdegQ : (P - 1).natDegree < p := by
    have hd : (P - 1).degree < p := (Polynomial.degree_sub_le P 1).trans_lt (max_lt hdegP hdeg1)
    exact WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hQne).symm.trans_lt hd)
  let img : Finset ℂ := Finset.univ.image (fun k : Fin p => -u k)
  have hsub : img.val ⊆ (P - 1).roots := by
    rw [Multiset.subset_iff]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
    exact (Polynomial.mem_roots hQne).mpr (by simp [Polynomial.IsRoot, heval k])
  have hcard : p ≤ (P - 1).roots.card := by
    have hinj : Function.Injective (fun k : Fin p => -u k) := fun a b h => hu (neg_inj.mp h)
    calc p = img.card := by simp [img, Finset.card_image_of_injective _ hinj]
      _ ≤ (P - 1).roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
  exact not_lt_of_ge (hcard.trans (Polynomial.card_roots' (P - 1))) hdegQ

/-- **Theorem 1a (Partial-fraction decomposition)**: for every admissible `s : Fin p -> C` with
`p > 0` and `2m <= p`, `1 / prod_i (x + s_i^2) = sum_i c_i(s) s_i / (x + s_i^2)` on
`C \ {-s_i^2}`. -/
theorem partial_fraction_identity {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (x : ℂ) (hx : ∀ i, x + s i ^ 2 ≠ 0) :
    (∏ i : Fin p, (x + s i ^ 2))⁻¹ = ∑ i : Fin p, pfCoefficient s i * s i / (x + s i ^ 2) := by
  have hP := congrArg (Polynomial.eval x) (lagrange_numerator_eq_one hp (hs.sq_injective hm))
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hP
  have hprod_ne : (∏ i : Fin p, (x + s i ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hprod_ne, Finset.sum_mul]
  rw [← hP]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : (∏ j : Fin p, (x + s j ^ 2)) =
      (x + s i ^ 2) * ∏ j ∈ Finset.univ.erase i, (x + s j ^ 2) := by
    rw [Finset.mul_prod_erase Finset.univ (fun j => x + s j ^ 2) (Finset.mem_univ i)]
  have hsi : s i ≠ 0 := hs.entry_ne_zero i
  have hxi : x + s i ^ 2 ≠ 0 := hx i
  rw [hsplit]
  unfold pfCoefficient inverseCoefficient
  rw [mul_inv]
  field_simp [hsi, hxi]

/-- **Theorem 1b (Equivalence with constant substituted numerator)**: for admissible `s, t` and any
`c : C`, `Q_{s, t}(X) = C(c)` if and only if `c * inverseCoefficient s i = inverseCoefficient t i`
for all `i`; in particular `Q_{s, t} = C(sigma^{-1})` iff `inverseCoefficient s i = sigma *
inverseCoefficient t i` for every `i`. -/
theorem substitutedNumerator_eq_C_iff {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t) (c : ℂ) :
    substitutedNumerator s t = Polynomial.C c ↔
      ∀ i : Fin p, c * inverseCoefficient s i = inverseCoefficient t i := by
  have heval : ∀ i : Fin p, (substitutedNumerator s t).eval (-t i ^ 2) =
      pfCoefficient s i * inverseCoefficient t i := by
    intro i
    simp only [substitutedNumerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_eq_single i]
    · have hpr : ∏ j ∈ Finset.univ.erase i, (-t i ^ 2 + t j ^ 2) =
          ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hpr, mul_assoc]
      rfl
    · intro k _ hki
      have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hi (by ring), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  constructor
  · intro hQ i
    have hi := heval i
    rw [hQ, Polynomial.eval_C] at hi
    have hsne := hs.inverseCoefficient_ne_zero hm i
    unfold pfCoefficient at hi
    calc c * inverseCoefficient s i = inverseCoefficient s i * c := mul_comm _ _
      _ = inverseCoefficient s i * ((inverseCoefficient s i)⁻¹ * inverseCoefficient t i) := by
        rw [hi]
      _ = inverseCoefficient t i := by rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  · intro hrel
    have hcoeff : ∀ i : Fin p, pfCoefficient s i * t i =
        c * (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ := by
      intro i
      have hsne := hs.inverseCoefficient_ne_zero hm i
      have htne : (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (ht.sq_injective hm h)
      have hri := hrel i
      unfold inverseCoefficient at hri
      unfold pfCoefficient
      apply mul_left_cancel₀ hsne
      apply mul_right_cancel₀ htne
      calc inverseCoefficient s i * ((inverseCoefficient s i)⁻¹ * t i) *
            ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)
          = t i * ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
        _ = c * inverseCoefficient s i := hri.symm
        _ = inverseCoefficient s i *
            (c * (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹) *
            ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) := by
            have : (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ *
                ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) = 1 := inv_mul_cancel₀ htne
            calc c * inverseCoefficient s i
                = c * inverseCoefficient s i * 1 := (mul_one _).symm
              _ = c * inverseCoefficient s i *
                  ((∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ *
                    ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)) := by rw [this]
              _ = _ := by ring
    unfold substitutedNumerator
    calc ∑ i : Fin p, Polynomial.C (pfCoefficient s i * t i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2))
        = Polynomial.C c * ∑ i : Fin p,
            Polynomial.C ((∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcoeff i, map_mul, mul_assoc]
      _ = Polynomial.C c := by
          rw [lagrange_numerator_eq_one hp (ht.sq_injective hm), mul_one]

private lemma exists_implicit_curve {k : ℕ} {F : ℝ × (Fin k → ℝ) → Fin k → ℝ}
    {x₀ : Fin k → ℝ}
    (hC : ContDiffAt ℝ 1 F (0, x₀)) (h0 : F (0, x₀) = 0)
    (hinj : Function.Injective (fderiv ℝ (fun x => F (0, x)) x₀)) :
    ∃ g : ℝ → Fin k → ℝ,
      g 0 = x₀ ∧
      ContinuousAt g 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, g ε) = 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), Function.Injective (fderiv ℝ (fun x => F (ε, x)) (g ε))) := by
  have hF : HasStrictFDerivAt F (fderiv ℝ F (0, x₀)) (0, x₀) :=
    hC.hasStrictFDerivAt one_ne_zero
  let D := fderiv ℝ F (0, x₀)
  let D₁ : ℝ →L[ℝ] Fin k → ℝ := D.comp (ContinuousLinearMap.inl ℝ ℝ (Fin k → ℝ))
  let D₂ : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := D.comp (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ))
  have hD₂_eq : fderiv ℝ (fun x => F (0, x)) x₀ = D₂ :=
    (hF.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (0 : ℝ) x₀)).fderiv
  have hD₂_inj : Function.Injective D₂.toLinearMap := by
    change Function.Injective D₂
    rwa [← hD₂_eq]
  let e₂ : (Fin k → ℝ) ≃L[ℝ] Fin k → ℝ :=
    (LinearEquiv.ofBijective D₂.toLinearMap
      ⟨hD₂_inj, LinearMap.injective_iff_surjective.mp hD₂_inj⟩).toContinuousLinearEquiv
  have he₂_apply : ∀ v : Fin k → ℝ, e₂ v = D (0, v) := fun _ => rfl
  have hD_decomp : ∀ p : ℝ × (Fin k → ℝ), D p = D₁ p.1 + e₂ p.2 := by
    intro ⟨r, v⟩
    have hsplit : (r, v) = (r, (0 : Fin k → ℝ)) + ((0 : ℝ), v) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add]
    rfl
  let L : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ) := (ContinuousLinearMap.fst ℝ ℝ _).prod D
  let Linv : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (e₂.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ _ - D₁.comp (ContinuousLinearMap.fst ℝ ℝ _)))
  let E : (ℝ × (Fin k → ℝ)) ≃L[ℝ] ℝ × (Fin k → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L Linv
      (fun ⟨r, v⟩ => by
        change (r, e₂.symm (D (r, v) - D₁ r)) = (r, v)
        rw [hD_decomp (r, v), add_sub_cancel_left, e₂.symm_apply_apply])
      (fun ⟨r, w⟩ => by
        change (r, D (r, e₂.symm (w - D₁ r))) = (r, w)
        rw [hD_decomp, e₂.apply_symm_apply, add_sub_cancel])
  let Φ : ℝ × (Fin k → ℝ) → ℝ × (Fin k → ℝ) := fun p => (p.1, F p)
  have hΦ : HasStrictFDerivAt Φ (E : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ)) (0, x₀) :=
    hasStrictFDerivAt_fst.prodMk hF
  let ψ := hΦ.toOpenPartialHomeomorph Φ
  have hΦ0 : Φ (0, x₀) = (0, 0) := by simp [Φ, h0]
  let g : ℝ → Fin k → ℝ := fun ε => (ψ.symm (ε, 0)).2
  have hg0 : g 0 = x₀ := by
    have hsrc : (0, x₀) ∈ ψ.source := hΦ.mem_toOpenPartialHomeomorph_source
    have hlinv := ψ.left_inv hsrc
    have hcoe : ψ (0, x₀) = (0, 0) := hΦ0
    rw [hcoe] at hlinv
    exact congrArg Prod.snd hlinv
  have hcont_emb : ContinuousAt (fun ε : ℝ => (ε, (0 : Fin k → ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have htgt : ((0 : ℝ), (0 : Fin k → ℝ)) ∈ ψ.target := by
    rw [← hΦ0]
    exact hΦ.image_mem_toOpenPartialHomeomorph_target
  have hg_cont : ContinuousAt g 0 :=
    (ContinuousAt.comp (g := ψ.symm) (f := fun ε : ℝ => (ε, (0 : Fin k → ℝ)))
      (ψ.continuousAt_symm htgt) hcont_emb).snd
  have hzero : ∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, g ε) = 0 := by
    have hrinv0 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Fin k → ℝ)), Φ (ψ.symm q) = q := by
      filter_upwards [ψ.open_target.mem_nhds htgt] with q hq
      exact ψ.right_inv hq
    have hrinv := hcont_emb.eventually hrinv0
    filter_upwards [hrinv] with ε hε
    have h1 : (ψ.symm (ε, 0)).1 = ε := congrArg Prod.fst hε
    have h2 : F (ψ.symm (ε, 0)) = 0 := congrArg Prod.snd hε
    have hpair : ψ.symm (ε, 0) = (ε, g ε) := Prod.ext h1 rfl
    rwa [hpair] at h2
  have hinj_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), Function.Injective (fderiv ℝ (fun x => F (ε, x)) (g ε)) := by
    let pmap : ℝ → ℝ × (Fin k → ℝ) := fun ε => (ε, g ε)
    have hp_cont : ContinuousAt pmap 0 := continuousAt_id.prodMk hg_cont
    have hp0 : pmap 0 = (0, x₀) := by simp [pmap, hg0]
    let inrL : (Fin k → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)
    let idL : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ContinuousLinearMap.id ℝ (Fin k → ℝ)
    let opMap : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] Fin k → ℝ := fun p =>
      e₂.symm.toContinuousLinearMap.comp ((fderiv ℝ F p).comp inrL) - idL
    have hop_cont : ContinuousAt opMap (0, x₀) := by
      have hfd : ContinuousAt (fderiv ℝ F) (0, x₀) := hC.continuousAt_fderiv one_ne_zero
      have hlin : Continuous (fun T : (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ =>
          e₂.symm.toContinuousLinearMap.comp (T.comp inrL)) := by
        let lm : ((ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →L[ℝ] Fin k → ℝ :=
          { toFun := fun T => e₂.symm.toContinuousLinearMap.comp (T.comp inrL)
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        exact lm.continuous_of_finiteDimensional
      exact (ContinuousAt.comp (g := fun T : (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ =>
        e₂.symm.toContinuousLinearMap.comp (T.comp inrL)) hlin.continuousAt hfd).sub
        continuousAt_const
    have hop0 : opMap (0, x₀) = 0 := by
      ext v i
      have h1 : e₂.symm (D₂ v) = v := e₂.symm_apply_apply v
      change (e₂.symm (D₂ v) - v) i = 0
      rw [h1, sub_self, Pi.zero_apply]
    have hnorm_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ‖opMap p‖ < 1 := by
      have hnc : ContinuousAt (fun p => ‖opMap p‖) (0, x₀) := hop_cont.norm
      exact hnc.eventually (Iio_mem_nhds (by simp [hop0]))
    have hdiff_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), DifferentiableAt ℝ F p :=
      (hC.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero
    have hp_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (pmap ε) :=
      hp_cont.eventually (hp0.symm ▸ hdiff_ev)
    have hp_norm : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖opMap (pmap ε)‖ < 1 :=
      hp_cont.eventually (hp0.symm ▸ hnorm_ev)
    filter_upwards [hp_diff, hp_norm] with ε hdiff hlt
    have hf_eq : fderiv ℝ (fun x => F (ε, x)) (g ε) = (fderiv ℝ F (ε, g ε)).comp inrL :=
      (hdiff.hasFDerivAt.comp (g ε) (hasFDerivAt_prodMk_right ε (g ε))).fderiv
    rw [hf_eq]
    intro v₁ v₂ hv
    by_contra hne
    have hv_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle := ContinuousLinearMap.le_opNorm (opMap (ε, g ε)) (v₁ - v₂)
    have happ : opMap (ε, g ε) (v₁ - v₂) = -(v₁ - v₂) := by
      dsimp [opMap, idL]
      rw [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hv, sub_self,
        map_zero, ContinuousLinearMap.id_apply, zero_sub]
    rw [happ, norm_neg] at hle
    linarith [mul_lt_mul_of_pos_right hlt hv_pos]
  exact ⟨g, hg0, hg_cont, hzero, hinj_ev⟩

private def rescaledPairRe (a b : Fin 3 → ℝ) (ε : ℝ) (l j₁ j₂ : Fin 3) : ℝ :=
  let d₁ := b l ^ 2 - b j₁ ^ 2 + ε ^ 2 * (a j₁ ^ 2 - a l ^ 2)
  let P₁ := d₁ ^ 2 + 4 * ε ^ 2 * (a j₁ ^ 2 * b j₁ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₁ := 4 * b l * d₁
  let d₂ := b l ^ 2 - b j₂ ^ 2 + ε ^ 2 * (a j₂ ^ 2 - a l ^ 2)
  let P₂ := d₂ ^ 2 + 4 * ε ^ 2 * (a j₂ ^ 2 * b j₂ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₂ := 4 * b l * d₂
  let ea := ε ^ 2 * a l ^ 2
  b l * (b l * (P₁ * P₂ - ea * Q₁ * Q₂) - ea * (P₁ * Q₂ + P₂ * Q₁))

/-- Pairwise imaginary polynomial factor of `inverseCoefficient` for three conjugate pairs with
entries `eps * a_l + I * b_l`. -/
private def rescaledPairIm (a b : Fin 3 → ℝ) (ε : ℝ) (l j₁ j₂ : Fin 3) : ℝ :=
  let d₁ := b l ^ 2 - b j₁ ^ 2 + ε ^ 2 * (a j₁ ^ 2 - a l ^ 2)
  let P₁ := d₁ ^ 2 + 4 * ε ^ 2 * (a j₁ ^ 2 * b j₁ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₁ := 4 * b l * d₁
  let d₂ := b l ^ 2 - b j₂ ^ 2 + ε ^ 2 * (a j₂ ^ 2 - a l ^ 2)
  let P₂ := d₂ ^ 2 + 4 * ε ^ 2 * (a j₂ ^ 2 * b j₂ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₂ := 4 * b l * d₂
  let ea := ε ^ 2 * a l ^ 2
  b l * (P₁ * P₂ - ea * Q₁ * Q₂ + b l * (P₁ * Q₂ + P₂ * Q₁))

/-- Exact polynomial factorization of `inverseCoefficient` for three conjugate pairs. -/
private lemma inverseCoefficient_mkPairs_three (a b : Fin 3 → ℝ) :
    inverseCoefficient (mkPairs a (fun l => b l)) 0 =
        ⟨4 * a 0 * rescaledPairRe a b 1 0 1 2, -4 * a 0 ^ 2 * rescaledPairIm a b 1 0 1 2⟩ ∧
      inverseCoefficient (mkPairs a (fun l => b l)) 2 =
        ⟨4 * a 1 * rescaledPairRe a b 1 1 0 2, -4 * a 1 ^ 2 * rescaledPairIm a b 1 1 0 2⟩ ∧
      inverseCoefficient (mkPairs a (fun l => b l)) 4 =
        ⟨4 * a 2 * rescaledPairRe a b 1 2 0 1, -4 * a 2 ^ 2 * rescaledPairIm a b 1 2 0 1⟩ := by
  have hprod : ∀ i : Fin 6, ∀ f : Fin 6 → ℂ,
      (∏ j ∈ Finset.univ.erase i, f j) =
        ∏ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)).erase i, f j := fun _ _ => rfl
  have hm0 : mkPairs a b 0 = ⟨a 0, b 0⟩ := rfl
  have hm1 : mkPairs a b 1 = ⟨a 0, -b 0⟩ := rfl
  have hm2 : mkPairs a b 2 = ⟨a 1, b 1⟩ := rfl
  have hm3 : mkPairs a b 3 = ⟨a 1, -b 1⟩ := rfl
  have hm4 : mkPairs a b 4 = ⟨a 2, b 2⟩ := rfl
  have hm5 : mkPairs a b 5 = ⟨a 2, -b 2⟩ := rfl
  have hpair : ∀ (ar ai br bi : ℝ),
      ((⟨br, bi⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) *
        ((⟨br, -bi⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) =
        ⟨(ai ^ 2 - bi ^ 2 + (br ^ 2 - ar ^ 2)) ^ 2 + 4 * (br ^ 2 * bi ^ 2 - ar ^ 2 * ai ^ 2),
          -4 * ar * ai * (ai ^ 2 - bi ^ 2 + (br ^ 2 - ar ^ 2))⟩ := by
    intro ar ai br bi
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]; ring
  have hself : ∀ (ar ai : ℝ),
      (⟨ar, ai⟩ : ℂ) * ((⟨ar, -ai⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) =
        ⟨4 * ar * ai ^ 2, -4 * ar ^ 2 * ai⟩ := by
    intro ar ai
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · have herase : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 0, b 0⟩ : ℂ) *
        (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            (((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
              (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
                ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2))))) =
        ((⟨a 0, b 0⟩ : ℂ) * ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) *
          (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · have herase : (Finset.univ.erase (2 : Fin 6)) = {3, 0, 1, 4, 5} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 1, b 1⟩ : ℂ) *
        (((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
              (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
                ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2))))) =
        ((⟨a 1, b 1⟩ : ℂ) * ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) *
          (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · have herase : (Finset.univ.erase (4 : Fin 6)) = {5, 0, 1, 2, 3} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 2, b 2⟩ : ℂ) *
        (((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
              (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
                ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2))))) =
        ((⟨a 2, b 2⟩ : ℂ) * ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring

private lemma rescaledPair_scale (a b : Fin 3 → ℝ) {ε : ℝ} (hε : ε ≠ 0) (l j₁ j₂ : Fin 3) :
    rescaledPairRe a (fun k => b k / ε) 1 l j₁ j₂ = ε⁻¹ ^ 10 * rescaledPairRe a b ε l j₁ j₂ ∧
      rescaledPairIm a (fun k => b k / ε) 1 l j₁ j₂ = ε⁻¹ ^ 9 * rescaledPairIm a b ε l j₁ j₂ := by
  unfold rescaledPairRe rescaledPairIm
  constructor <;> field_simp [hε]

/-- The smooth polynomial rescaled map `F_a : R x (Fin 6 -> R) -> (Fin 6 -> R)` for the `(6, 3)`
imaginary-axis equilibrium, with unknowns `(b_1, b_2, b'_0, b'_1, b'_2, sigma)` and `b_0 = 1`. -/
private def sixThreeMap (a : Fin 3 → ℝ) (p : ℝ × (Fin 6 → ℝ)) : Fin 6 → ℝ :=
  let ε := p.1
  let x := p.2
  let b : Fin 3 → ℝ := ![1, x 0, x 1]
  let b' : Fin 3 → ℝ := ![x 2, x 3, x 4]
  let σ := x 5
  ![rescaledPairRe a b ε 0 1 2 - σ * rescaledPairRe a b' ε 0 1 2,
    rescaledPairRe a b ε 1 0 2 - σ * rescaledPairRe a b' ε 1 0 2,
    rescaledPairRe a b ε 2 0 1 - σ * rescaledPairRe a b' ε 2 0 1,
    rescaledPairIm a b ε 0 1 2 - σ * rescaledPairIm a b' ε 0 1 2,
    rescaledPairIm a b ε 1 0 2 - σ * rescaledPairIm a b' ε 1 0 2,
    rescaledPairIm a b ε 2 0 1 - σ * rescaledPairIm a b' ε 2 0 1]

/-- The explicit closed-form critical-transposition equilibrium
`((sqrt 6 + 1) / sqrt 19, (sqrt 6 - 1) / sqrt 19, 1, (sqrt 6 - 1) / sqrt 19,
(sqrt 6 + 1) / sqrt 19, 1)` of the `(p, m) = (6, 3)` limiting logarithmic potential. -/
private noncomputable def sixThreeBase : Fin 6 → ℝ :=
  ![(Real.sqrt 6 + 1) / Real.sqrt 19,
    (Real.sqrt 6 - 1) / Real.sqrt 19,
    1,
    (Real.sqrt 6 - 1) / Real.sqrt 19,
    (Real.sqrt 6 + 1) / Real.sqrt 19,
    1]

private lemma sixThreeMap_contDiff (a : Fin 3 → ℝ) : ContDiff ℝ ⊤ (sixThreeMap a) := by
  rw [contDiff_pi]
  intro i
  have hb : ∀ k : Fin 3,
      ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => (![1, p.2 0, p.2 1] : Fin 3 → ℝ) k) := by
    intro k
    fin_cases k
    · exact contDiff_const
    · exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  have hb' : ∀ k : Fin 3,
      ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => (![p.2 2, p.2 3, p.2 4] : Fin 3 → ℝ) k) := by
    intro k
    fin_cases k
    · exact (contDiff_apply ℝ ℝ 2).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 3).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 4).comp contDiff_snd
  have hσ : ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => p.2 5) :=
    (contDiff_apply ℝ ℝ 5).comp contDiff_snd
  have hre : ∀ (f : (ℝ × (Fin 6 → ℝ)) → Fin 3 → ℝ), (∀ k, ContDiff ℝ ⊤ (fun p => f p k)) →
      ∀ l j₁ j₂, ContDiff ℝ ⊤ (fun p => rescaledPairRe a (f p) p.1 l j₁ j₂) := by
    intro f hf l j₁ j₂
    unfold rescaledPairRe
    fun_prop
  have him : ∀ (f : (ℝ × (Fin 6 → ℝ)) → Fin 3 → ℝ), (∀ k, ContDiff ℝ ⊤ (fun p => f p k)) →
      ∀ l j₁ j₂, ContDiff ℝ ⊤ (fun p => rescaledPairIm a (f p) p.1 l j₁ j₂) := by
    intro f hf l j₁ j₂
    unfold rescaledPairIm
    fun_prop
  fin_cases i
  · exact (hre _ hb 0 1 2).sub (hσ.mul (hre _ hb' 0 1 2))
  · exact (hre _ hb 1 0 2).sub (hσ.mul (hre _ hb' 1 0 2))
  · exact (hre _ hb 2 0 1).sub (hσ.mul (hre _ hb' 2 0 1))
  · exact (him _ hb 0 1 2).sub (hσ.mul (him _ hb' 0 1 2))
  · exact (him _ hb 1 0 2).sub (hσ.mul (him _ hb' 1 0 2))
  · exact (him _ hb 2 0 1).sub (hσ.mul (him _ hb' 2 0 1))

/-- Exact directional derivatives of the `m = 3` limiting polynomials `Phi_0` and `Phi_0 * Psi_0`
along a perturbation `v` at a point `b`. -/
private def phiZero (x y z : ℝ) : ℝ := x ^ 2 * (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 - z ^ 2) ^ 2

/-- Limiting polynomial `Phi_0 * Psi_0` at `(x, y, z)`. -/
private def chiZero (x y z : ℝ) : ℝ :=
  x * (x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) *
    ((x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) + 4 * x ^ 2 * (x ^ 2 - z ^ 2) +
      4 * x ^ 2 * (x ^ 2 - y ^ 2))

/-- Directional derivative of `phiZero` at `(x, y, z)` along `(dx, dy, dz)`. -/
private def dPhiZero (x y z dx dy dz : ℝ) : ℝ :=
  2 * x * (x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) *
    ((x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) * dx +
      2 * x * (x ^ 2 - z ^ 2) * (x * dx - y * dy) +
      2 * x * (x ^ 2 - y ^ 2) * (x * dx - z * dz))

/-- Directional derivative of `chiZero` at `(x, y, z)` along `(dx, dy, dz)`. -/
private def dChiZero (x y z dx dy dz : ℝ) : ℝ :=
  let u := x ^ 2 - y ^ 2
  let w := x ^ 2 - z ^ 2
  let du := 2 * (x * dx - y * dy)
  let dw := 2 * (x * dx - z * dz)
  let S := u * w + 4 * x ^ 2 * w + 4 * x ^ 2 * u
  let dS := du * w + u * dw + 8 * x * dx * (w + u) + 4 * x ^ 2 * (dw + du)
  (dx * u * w + x * du * w + x * u * dw) * S + x * u * w * dS

private lemma hasDerivAt_phiZero {f g h : ℝ → ℝ} {fx gx hx df dg dh : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (hh : HasDerivAt h dh 0)
    (hfx : f 0 = fx) (hgx : g 0 = gx) (hhx : h 0 = hx) :
    HasDerivAt (fun t => phiZero (f t) (g t) (h t)) (dPhiZero fx gx hx df dg dh) 0 := by
  unfold phiZero dPhiZero
  have hu : HasDerivAt (fun t => f t ^ 2 - g t ^ 2) (2 * (fx * df - gx * dg)) 0 := by
    have h0 := (hf.pow 2).sub (hg.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * g 0 ^ (2 - 1) * dg =
        2 * (fx * df - gx * dg) := by rw [hfx, hgx]; push_cast; ring
    exact he ▸ h0
  have hw : HasDerivAt (fun t => f t ^ 2 - h t ^ 2) (2 * (fx * df - hx * dh)) 0 := by
    have h0 := (hf.pow 2).sub (hh.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * h 0 ^ (2 - 1) * dh =
        2 * (fx * df - hx * dh) := by rw [hfx, hhx]; push_cast; ring
    exact he ▸ h0
  have hraw := ((hf.pow 2).mul (hu.pow 2)).mul (hw.pow 2)
  have heq : (((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df * ((f 0 ^ 2 - g 0 ^ 2) ^ 2) +
        f 0 ^ 2 * (((2 : ℕ) : ℝ) * (f 0 ^ 2 - g 0 ^ 2) ^ (2 - 1) *
          (2 * (fx * df - gx * dg)))) * ((f 0 ^ 2 - h 0 ^ 2) ^ 2) +
      f 0 ^ 2 * (f 0 ^ 2 - g 0 ^ 2) ^ 2 *
        (((2 : ℕ) : ℝ) * (f 0 ^ 2 - h 0 ^ 2) ^ (2 - 1) * (2 * (fx * df - hx * dh))) =
      2 * fx * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) *
        ((fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) * df +
          2 * fx * (fx ^ 2 - hx ^ 2) * (fx * df - gx * dg) +
          2 * fx * (fx ^ 2 - gx ^ 2) * (fx * df - hx * dh)) := by
    rw [hfx, hgx, hhx]; push_cast; ring
  exact heq ▸ hraw

private lemma hasDerivAt_chiZero {f g h : ℝ → ℝ} {fx gx hx df dg dh : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (hh : HasDerivAt h dh 0)
    (hfx : f 0 = fx) (hgx : g 0 = gx) (hhx : h 0 = hx) :
    HasDerivAt (fun t => chiZero (f t) (g t) (h t)) (dChiZero fx gx hx df dg dh) 0 := by
  unfold chiZero dChiZero
  have hu : HasDerivAt (fun t => f t ^ 2 - g t ^ 2) (2 * (fx * df - gx * dg)) 0 := by
    have h0 := (hf.pow 2).sub (hg.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * g 0 ^ (2 - 1) * dg =
        2 * (fx * df - gx * dg) := by rw [hfx, hgx]; push_cast; ring
    exact he ▸ h0
  have hw : HasDerivAt (fun t => f t ^ 2 - h t ^ 2) (2 * (fx * df - hx * dh)) 0 := by
    have h0 := (hf.pow 2).sub (hh.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * h 0 ^ (2 - 1) * dh =
        2 * (fx * df - hx * dh) := by rw [hfx, hhx]; push_cast; ring
    exact he ▸ h0
  have hf2 : HasDerivAt (fun t => 4 * f t ^ 2) (8 * fx * df) 0 := by
    have hp := (hf.pow 2).const_mul 4
    have he : 4 * (((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df) = 8 * fx * df := by
      rw [hfx]; push_cast; ring
    exact he ▸ hp
  have hP : HasDerivAt (fun t => f t * (f t ^ 2 - g t ^ 2) * (f t ^ 2 - h t ^ 2))
      (df * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) +
        fx * (2 * (fx * df - gx * dg)) * (fx ^ 2 - hx ^ 2) +
        fx * (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh))) 0 := by
    have hraw := (hf.mul hu).mul hw
    have he : (df * (f 0 ^ 2 - g 0 ^ 2) + f 0 * (2 * (fx * df - gx * dg))) *
          (f 0 ^ 2 - h 0 ^ 2) +
        f 0 * (f 0 ^ 2 - g 0 ^ 2) * (2 * (fx * df - hx * dh)) =
        df * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) +
          fx * (2 * (fx * df - gx * dg)) * (fx ^ 2 - hx ^ 2) +
          fx * (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) := by
      rw [hfx, hgx, hhx]; ring
    exact he ▸ hraw
  have hS : HasDerivAt (fun t => (f t ^ 2 - g t ^ 2) * (f t ^ 2 - h t ^ 2) +
        4 * f t ^ 2 * (f t ^ 2 - h t ^ 2) + 4 * f t ^ 2 * (f t ^ 2 - g t ^ 2))
      (2 * (fx * df - gx * dg) * (fx ^ 2 - hx ^ 2) +
        (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) +
        8 * fx * df * (fx ^ 2 - hx ^ 2 + (fx ^ 2 - gx ^ 2)) +
        4 * fx ^ 2 * (2 * (fx * df - hx * dh) + 2 * (fx * df - gx * dg))) 0 := by
    have hraw := ((hu.mul hw).add (hf2.mul hw)).add (hf2.mul hu)
    have he : 2 * (fx * df - gx * dg) * (f 0 ^ 2 - h 0 ^ 2) +
          (f 0 ^ 2 - g 0 ^ 2) * (2 * (fx * df - hx * dh)) +
          (8 * fx * df * (f 0 ^ 2 - h 0 ^ 2) +
            4 * f 0 ^ 2 * (2 * (fx * df - hx * dh))) +
          (8 * fx * df * (f 0 ^ 2 - g 0 ^ 2) +
            4 * f 0 ^ 2 * (2 * (fx * df - gx * dg))) =
        2 * (fx * df - gx * dg) * (fx ^ 2 - hx ^ 2) +
          (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) +
          8 * fx * df * (fx ^ 2 - hx ^ 2 + (fx ^ 2 - gx ^ 2)) +
          4 * fx ^ 2 * (2 * (fx * df - hx * dh) + 2 * (fx * df - gx * dg)) := by
      rw [hfx, hgx, hhx]; ring
    exact he ▸ hraw
  have hraw := hP.mul hS
  rw [hfx, hgx, hhx] at hraw
  exact hraw

/-- Exact normalized derivative evaluations of `phiZero` and `chiZero` at the equilibrium
`(1, (sqrt 6 + 1) / sqrt 19, (sqrt 6 - 1) / sqrt 19)`. -/
private lemma sixThree_deriv_eval :
    let s6 := Real.sqrt 6
    let s19 := Real.sqrt 19
    let β₁ := (s6 + 1) / s19
    let β₂ := (s6 - 1) / s19
    (∀ dx dy dz : ℝ, (130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz =
      (86 / 5) * dx + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dy +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz =
      (38 / 5 + (19 / 15) * s6) * dy + (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx +
        (-s19 + (1 / 6) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz =
      (38 / 5 - (19 / 15) * s6) * dy + (s19 + (1 / 6) * (s6 * s19)) * dz +
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx) ∧
    (∀ dx dy dz : ℝ,
      (130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ dx dy dz -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz) =
      -(3989 / 75) * dx + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ,
      (2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ dx dy dz +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz) =
      ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (-(12749 / 300) - (171 / 25) * s6) * dx + (95 / 12) * dz) ∧
    (∀ dx dy dz : ℝ,
      (2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ dx dy dz +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz) =
      (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (95 / 12) * dz + (-(12749 / 300) + (171 / 25) * s6) * dx) := by
  intro s6 s19 β₁ β₂
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by linear_combination s6 * hs6_sq
  have hs6_4 : s6 ^ 4 = 36 := by linear_combination (s6 ^ 2 + 6) * hs6_sq
  have hs6_5 : s6 ^ 5 = 36 * s6 := by linear_combination s6 * hs6_4
  have hβ₁ : β₁ = (s6 * s19 + s19) / 19 := by
    dsimp [β₁]; rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 + 1) * hs19_sq
  have hβ₂ : β₂ = (s6 * s19 - s19) / 19 := by
    dsimp [β₂]; rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 - 1) * hs19_sq
  have hu1 : β₁ ^ 2 = (7 + 2 * s6) / 19 := by
    rw [hβ₁]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hu2 : β₂ ^ 2 = (7 - 2 * s6) / 19 := by
    rw [hβ₂]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hP0 : ∀ dx dy dz : ℝ, (130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz =
      (86 / 5) * dx + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dy +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dz := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_4, hs6_3, hs6_sq]; ring
  have hP1 : ∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz =
      (38 / 5 + (19 / 15) * s6) * dy + (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx +
        (-s19 + (1 / 6) * (s6 * s19)) * dz := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]
    have hs6_6 : s6 ^ 6 = 216 := by linear_combination s6 ^ 2 * hs6_4 + 36 * hs6_sq
    have h19_3 : s19 ^ 3 = 19 * s19 := by linear_combination s19 * hs19_sq
    ring_nf; simp only [hs6_6, hs6_5, hs6_4, hs6_3, hs6_sq, h19_3, hs19_sq]; ring
  have hP2 : ∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz =
      (38 / 5 - (19 / 15) * s6) * dy + (s19 + (1 / 6) * (s6 * s19)) * dz +
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]
    have hs6_6 : s6 ^ 6 = 216 := by linear_combination s6 ^ 2 * hs6_4 + 36 * hs6_sq
    have h19_3 : s19 ^ 3 = 19 * s19 := by linear_combination s19 * hs19_sq
    ring_nf; simp only [hs6_6, hs6_5, hs6_4, hs6_3, hs6_sq, h19_3, hs19_sq]; ring
  refine ⟨hP0, hP1, hP2, fun dx dy dz => ?_, fun dx dy dz => ?_, fun dx dy dz => ?_⟩
  · rw [hP0]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_4, hs6_3, hs6_sq]; ring
  · rw [hP1]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq, hs19_sq]; ring
  · rw [hP2]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq, hs19_sq]; ring

/-- Rational block-diagonal elimination for the `6 x 6` vertical Jacobian of `sixThreeMap`. -/
private lemma sixThree_linear_solve (v : Fin 6 → ℝ) :
    let s6 := Real.sqrt 6
    let s19 := Real.sqrt 19
    (86 / 5) * (-v 2) + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 0 - v 4) +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 1 - v 3) - v 5 = 0 →
    (38 / 5 - (19 / 15) * s6) * (-v 2) +
        (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 0 + (-s19 + (1 / 6) * (s6 * s19)) * v 1 -
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 3 - (s19 + (1 / 6) * (s6 * s19)) * v 4 -
        v 5 = 0 →
    (38 / 5 + (19 / 15) * s6) * (-v 2) +
        (s19 + (1 / 6) * (s6 * s19)) * v 0 + ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 1 -
        (-s19 + (1 / 6) * (s6 * s19)) * v 3 - (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 4 -
        v 5 = 0 →
    -(3989 / 75) * (-v 2) + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 0 - v 4) +
        (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 1 - v 3) = 0 →
    (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
        (-(12749 / 300) - (171 / 25) * s6) * v 0 + (95 / 12) * v 1 -
        (-(12749 / 300) + (171 / 25) * s6) * v 3 - (95 / 12) * v 4 = 0 →
    ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
        (95 / 12) * v 0 + (-(12749 / 300) + (171 / 25) * s6) * v 1 -
        (95 / 12) * v 3 - (-(12749 / 300) - (171 / 25) * s6) * v 4 = 0 →
    v = 0 := by
  intro s6 s19 hA0 hA1 hA2 hB0 hB1 hB2
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have h114 : (s6 * s19) ^ 2 = 114 := by rw [mul_pow, hs6_sq, hs19_sq]; norm_num
  let p0 : ℝ := -v 2
  let p1 : ℝ := v 0 - v 4
  let p2 : ℝ := v 1 - v 3
  let q1 : ℝ := s19 * (p1 - p2)
  let q2 : ℝ := s6 * s19 * (p1 + p2)
  have hr1 : (96 / 5) * p0 - (12 / 5) * q1 - (6 / 5) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]; linear_combination 2 * hA0 - hA1 - hA2
  have hr2 : -(3989 / 75) * p0 + (361 / 75) * q1 + (57 / 25) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]; linear_combination hB0
  have hr3 : (12996 / 25) * p0 - (1026 / 25) * q1 - (1729 / 50) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]
    linear_combination (s6 * s19) * (hB1 + hB2) - (114 / 25) * (-v 2) * h114 +
      (171 / 25) * s19 * (v 0 - v 4 - (v 1 - v 3)) * hs6_sq
  have hp0 : p0 = 0 := by linarith only [hr1, hr2, hr3]
  have hq1 : q1 = 0 := by linarith only [hr1, hr2, hr3]
  have hq2 : q2 = 0 := by linarith only [hr1, hr2, hr3]
  have hv2 : v 2 = 0 := by change -v 2 = 0 at hp0; linarith only [hp0]
  have hp_diff : v 0 - v 4 - (v 1 - v 3) = 0 := (mul_eq_zero.mp hq1).resolve_left hs19_pos.ne'
  have hp_sum : v 0 - v 4 + (v 1 - v 3) = 0 :=
    (mul_eq_zero.mp hq2).resolve_left (mul_ne_zero hs6_pos.ne' hs19_pos.ne')
  have hv4 : v 4 = v 0 := by linarith only [hp_diff, hp_sum]
  have hv3 : v 3 = v 1 := by linarith only [hp_diff, hp_sum]
  have hv5 : v 5 = 0 := by
    have h0' : (86 / 5) * (-v 2) - v 5 = 0 := by
      rw [hv3, hv4] at hA0; ring_nf at hA0 ⊢; exact hA0
    rw [hv2] at h0'; linarith only [h0']
  let r1 : ℝ := s19 * (v 0 + v 1)
  let r2 : ℝ := s6 * s19 * (v 0 - v 1)
  have hs1 : -(6 / 5) * r1 - (1 / 15) * r2 = 0 := by
    rw [hv2, hv3, hv4, hv5] at hA1; dsimp [r1, r2]; linear_combination hA1
  have hs2 : -(1026 / 25) * r1 - (3781 / 75) * r2 = 0 := by
    rw [hv2, hv3, hv4] at hB1; dsimp [r1, r2]
    linear_combination (s6 * s19) * hB1 + (171 / 25) * s19 * (v 0 + v 1) * hs6_sq
  have hr1z : r1 = 0 := by linarith only [hs1, hs2]
  have hr2z : r2 = 0 := by linarith only [hs1, hs2]
  have hv_sum : v 0 + v 1 = 0 := (mul_eq_zero.mp hr1z).resolve_left hs19_pos.ne'
  have hv_diff : v 0 - v 1 = 0 :=
    (mul_eq_zero.mp hr2z).resolve_left (mul_ne_zero hs6_pos.ne' hs19_pos.ne')
  have hv0 : v 0 = 0 := by linarith only [hv_sum, hv_diff]
  have hv1 : v 1 = 0 := by linarith only [hv_sum, hv_diff]
  ext ⟨k, hk⟩
  match k with
  | 0 => exact hv0
  | 1 => exact hv1
  | 2 => exact hv2
  | 3 => exact hv3.trans hv1
  | 4 => exact hv4.trans hv0
  | 5 => exact hv5
  | n + 6 => omega

/-- Vanishing of `sixThreeMap a` at `(0, sixThreeBase)` and non-singularity of its `6 x 6`
vertical Jacobian (whose normalized determinant equals `7594065312 / 3125 != 0`). -/
private lemma sixThreeMap_zero_and_injective (a : Fin 3 → ℝ) :
    sixThreeMap a (0, sixThreeBase) = 0 ∧
      Function.Injective (fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase) := by
  let s6 : ℝ := Real.sqrt 6
  let s19 : ℝ := Real.sqrt 19
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by linear_combination s6 * hs6_sq
  have hs6_4 : s6 ^ 4 = 36 := by linear_combination (s6 ^ 2 + 6) * hs6_sq
  have hs6_5 : s6 ^ 5 = 36 * s6 := by linear_combination s6 * hs6_4
  let β₁ : ℝ := (s6 + 1) / s19
  let β₂ : ℝ := (s6 - 1) / s19
  have hβ₁ : β₁ = (s6 * s19 + s19) / 19 := by
    dsimp [β₁]
    rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 + 1) * hs19_sq
  have hβ₂ : β₂ = (s6 * s19 - s19) / 19 := by
    dsimp [β₂]
    rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 - 1) * hs19_sq
  have hre0 : ∀ b : Fin 3 → ℝ, ∀ l j₁ j₂,
      rescaledPairRe a b 0 l j₁ j₂ = phiZero (b l) (b j₁) (b j₂) := by
    intro b l j₁ j₂; unfold rescaledPairRe phiZero; ring
  have him0 : ∀ b : Fin 3 → ℝ, ∀ l j₁ j₂,
      rescaledPairIm a b 0 l j₁ j₂ = chiZero (b l) (b j₁) (b j₂) := by
    intro b l j₁ j₂; unfold rescaledPairIm chiZero; ring
  have hu1 : β₁ ^ 2 = (7 + 2 * s6) / 19 := by
    rw [hβ₁]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hu2 : β₂ ^ 2 = (7 - 2 * s6) / 19 := by
    rw [hβ₂]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hphi0 : phiZero 1 β₁ β₂ = 14400 / 130321 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_4, hs6_sq]; ring
  have hphi1 : phiZero β₁ 1 β₂ = 57600 / 2476099 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hphi2 : phiZero β₂ 1 β₁ = 57600 / 2476099 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hchi0 : chiZero 1 β₁ β₂ = 233280 / 130321 := by
    unfold chiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_4, hs6_sq]; ring
  have hchi1 : chiZero β₁ 1 β₂ = -(5760 / 2476099) * (s6 * s19) := by
    unfold chiZero; rw [hu1, hu2]; rw [hβ₁]
    ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hchi2 : chiZero β₂ 1 β₁ = -(5760 / 2476099) * (s6 * s19) := by
    unfold chiZero; rw [hu1, hu2]; rw [hβ₂]
    ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hzero : sixThreeMap a (0, sixThreeBase) = 0 := by
    ext i
    fin_cases i <;>
      simp only [sixThreeMap, sixThreeBase, hre0, him0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, one_mul]
    · change phiZero 1 β₁ β₂ - phiZero 1 β₂ β₁ = 0
      unfold phiZero; ring
    · change phiZero β₁ 1 β₂ - phiZero β₂ 1 β₁ = 0
      rw [hphi1, hphi2, sub_self]
    · change phiZero β₂ 1 β₁ - phiZero β₁ 1 β₂ = 0
      rw [hphi1, hphi2, sub_self]
    · change chiZero 1 β₁ β₂ - chiZero 1 β₂ β₁ = 0
      unfold chiZero; ring
    · change chiZero β₁ 1 β₂ - chiZero β₂ 1 β₁ = 0
      rw [hchi1, hchi2, sub_self]
    · change chiZero β₂ 1 β₁ - chiZero β₁ 1 β₂ = 0
      rw [hchi1, hchi2, sub_self]
  refine ⟨hzero, ?_⟩
  -- Prove injectivity of the vertical Jacobian at sixThreeBase.
  have hdiff : DifferentiableAt ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase :=
    (((sixThreeMap_contDiff a).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp
      sixThreeBase (hasFDerivAt_prodMk_right (0 : ℝ) sixThreeBase).differentiableAt
  intro v₁ v₂ hfv
  let v : Fin 6 → ℝ := v₁ - v₂
  have hfv0 : fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase v = 0 := by
    simp [v, map_sub, hfv]
  have hdir : ∀ i : Fin 6,
      HasDerivAt (fun t : ℝ => sixThreeMap a (0, sixThreeBase + t • v) i) 0 0 := by
    intro i
    have hcurve : HasDerivAt (fun t : ℝ => sixThreeBase + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add sixThreeBase
    have hdiff' : HasFDerivAt (fun x => sixThreeMap a (0, x))
        (fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase) (sixThreeBase + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := hdiff'.comp_hasDerivAt (0 : ℝ) hcurve
    have hi := (hasDerivAt_pi.mp hcomp) i
    simpa [hfv0] using hi
  have hlin : ∀ k : Fin 6, HasDerivAt (fun t : ℝ => sixThreeBase k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (sixThreeBase k)
  have hc1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have hsub_phi : ∀ (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃ : ℝ),
      HasDerivAt f₁ df₁ 0 → HasDerivAt f₂ df₂ 0 → HasDerivAt f₃ df₃ 0 →
      HasDerivAt g₁ dg₁ 0 → HasDerivAt g₂ dg₂ 0 → HasDerivAt g₃ dg₃ 0 →
      f₁ 0 = x₁ → f₂ 0 = x₂ → f₃ 0 = x₃ → g₁ 0 = y₁ → g₂ 0 = y₂ → g₃ 0 = y₃ →
      HasDerivAt (fun t => phiZero (f₁ t) (f₂ t) (f₃ t) -
          (sixThreeBase 5 + t * v 5) * phiZero (g₁ t) (g₂ t) (g₃ t))
        (dPhiZero x₁ x₂ x₃ df₁ df₂ df₃ - v 5 * phiZero y₁ y₂ y₃ -
          dPhiZero y₁ y₂ y₃ dg₁ dg₂ dg₃) 0 := by
    intro f₁ f₂ f₃ g₁ g₂ g₃ x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃
      hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ hx₁ hx₂ hx₃ hy₁ hy₂ hy₃
    have hA := hasDerivAt_phiZero hf₁ hf₂ hf₃ hx₁ hx₂ hx₃
    have hB := hasDerivAt_phiZero hg₁ hg₂ hg₃ hy₁ hy₂ hy₃
    have hraw := hA.sub ((hlin 5).mul hB)
    have h5 : sixThreeBase 5 = 1 := rfl
    rw [h5, zero_mul, add_zero, one_mul, hy₁, hy₂, hy₃, ← sub_sub] at hraw
    exact hraw
  have hsub_chi : ∀ (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃ : ℝ),
      HasDerivAt f₁ df₁ 0 → HasDerivAt f₂ df₂ 0 → HasDerivAt f₃ df₃ 0 →
      HasDerivAt g₁ dg₁ 0 → HasDerivAt g₂ dg₂ 0 → HasDerivAt g₃ dg₃ 0 →
      f₁ 0 = x₁ → f₂ 0 = x₂ → f₃ 0 = x₃ → g₁ 0 = y₁ → g₂ 0 = y₂ → g₃ 0 = y₃ →
      HasDerivAt (fun t => chiZero (f₁ t) (f₂ t) (f₃ t) -
          (sixThreeBase 5 + t * v 5) * chiZero (g₁ t) (g₂ t) (g₃ t))
        (dChiZero x₁ x₂ x₃ df₁ df₂ df₃ - v 5 * chiZero y₁ y₂ y₃ -
          dChiZero y₁ y₂ y₃ dg₁ dg₂ dg₃) 0 := by
    intro f₁ f₂ f₃ g₁ g₂ g₃ x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃
      hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ hx₁ hx₂ hx₃ hy₁ hy₂ hy₃
    have hA := hasDerivAt_chiZero hf₁ hf₂ hf₃ hx₁ hx₂ hx₃
    have hB := hasDerivAt_chiZero hg₁ hg₂ hg₃ hy₁ hy₂ hy₃
    have hraw := hA.sub ((hlin 5).mul hB)
    have h5 : sixThreeBase 5 = 1 := rfl
    rw [h5, zero_mul, add_zero, one_mul, hy₁, hy₂, hy₃, ← sub_sub] at hraw
    exact hraw
  have eq0 : dPhiZero 1 β₁ β₂ 0 (v 0) (v 1) - v 5 * phiZero 1 β₂ β₁ -
      dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = 0 :=
    (hsub_phi _ _ _ _ _ _ 1 β₁ β₂ 1 β₂ β₁ 0 (v 0) (v 1) (v 2) (v 3) (v 4)
      hc1 (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4)
      rfl (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 0)
  have eq1 : dPhiZero β₁ 1 β₂ (v 0) 0 (v 1) - v 5 * phiZero β₂ 1 β₁ -
      dPhiZero β₂ 1 β₁ (v 3) (v 2) (v 4) = 0 :=
    (hsub_phi _ _ _ _ _ _ β₁ 1 β₂ β₂ 1 β₁ (v 0) 0 (v 1) (v 3) (v 2) (v 4)
      (hlin 0) hc1 (hlin 1) (hlin 3) (hlin 2) (hlin 4)
      (by simp [sixThreeBase, β₁, s6, s19]) rfl (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₂, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 1)
  have eq2 : dPhiZero β₂ 1 β₁ (v 1) 0 (v 0) - v 5 * phiZero β₁ 1 β₂ -
      dPhiZero β₁ 1 β₂ (v 4) (v 2) (v 3) = 0 :=
    (hsub_phi _ _ _ _ _ _ β₂ 1 β₁ β₁ 1 β₂ (v 1) 0 (v 0) (v 4) (v 2) (v 3)
      (hlin 1) hc1 (hlin 0) (hlin 4) (hlin 2) (hlin 3)
      (by simp [sixThreeBase, β₂, s6, s19]) rfl (by simp [sixThreeBase, β₁, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₂, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 2)
  have eq3 : dChiZero 1 β₁ β₂ 0 (v 0) (v 1) - v 5 * chiZero 1 β₂ β₁ -
      dChiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = 0 :=
    (hsub_chi _ _ _ _ _ _ 1 β₁ β₂ 1 β₂ β₁ 0 (v 0) (v 1) (v 2) (v 3) (v 4)
      hc1 (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4)
      rfl (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 3)
  have eq4 : dChiZero β₁ 1 β₂ (v 0) 0 (v 1) - v 5 * chiZero β₂ 1 β₁ -
      dChiZero β₂ 1 β₁ (v 3) (v 2) (v 4) = 0 :=
    (hsub_chi _ _ _ _ _ _ β₁ 1 β₂ β₂ 1 β₁ (v 0) 0 (v 1) (v 3) (v 2) (v 4)
      (hlin 0) hc1 (hlin 1) (hlin 3) (hlin 2) (hlin 4)
      (by simp [sixThreeBase, β₁, s6, s19]) rfl (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₂, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 4)
  have eq5 : dChiZero β₂ 1 β₁ (v 1) 0 (v 0) - v 5 * chiZero β₁ 1 β₂ -
      dChiZero β₁ 1 β₂ (v 4) (v 2) (v 3) = 0 :=
    (hsub_chi _ _ _ _ _ _ β₂ 1 β₁ β₁ 1 β₂ (v 1) 0 (v 0) (v 4) (v 2) (v 3)
      (hlin 1) hc1 (hlin 0) (hlin 4) (hlin 2) (hlin 3)
      (by simp [sixThreeBase, β₂, s6, s19]) rfl (by simp [sixThreeBase, β₁, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₂, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 5)
  -- Normalize dPhiZero and dChiZero into the exact A and B coefficients.
  obtain ⟨hdP0, hdP1, hdP2, hdB0, hdB1, hdB2⟩ := sixThree_deriv_eval
  -- Form the 6 normalized linear equations in v 0..v 5.
  have hphi0' : phiZero 1 β₂ β₁ = 14400 / 130321 := by
    rw [← hphi0]; unfold phiZero; ring
  have hchi0' : chiZero 1 β₂ β₁ = 233280 / 130321 := by
    rw [← hchi0]; unfold chiZero; ring
  have hA0 : (86 / 5) * (-v 2) + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 0 - v 4) +
      ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 1 - v 3) - v 5 = 0 := by
    have h := congrArg ((130321 / 14400 : ℝ) * ·) eq0
    have hswap : dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dPhiZero; ring
    rw [mul_zero, mul_sub, mul_sub, hswap, hdP0, hdP0, hphi0'] at h
    linear_combination h
  have hA1 : (38 / 5 - (19 / 15) * s6) * (-v 2) +
      (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 0 + (-s19 + (1 / 6) * (s6 * s19)) * v 1 -
      ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 3 - (s19 + (1 / 6) * (s6 * s19)) * v 4 -
      v 5 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq1
    rw [mul_zero, mul_sub, mul_sub, hdP1, hdP2, hphi2] at h
    linear_combination h
  have hA2 : (38 / 5 + (19 / 15) * s6) * (-v 2) +
      (s19 + (1 / 6) * (s6 * s19)) * v 0 + ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 1 -
      (-s19 + (1 / 6) * (s6 * s19)) * v 3 - (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 4 -
      v 5 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq2
    rw [mul_zero, mul_sub, mul_sub, hdP2, hdP1, hphi1] at h
    linear_combination h
  have hB0 : -(3989 / 75) * (-v 2) + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 0 - v 4) +
      (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 1 - v 3) = 0 := by
    have h := congrArg ((130321 / 14400 : ℝ) * ·) eq3
    have h0 := congrArg ((130321 / 14400 : ℝ) * ·) eq0
    have hswapP : dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dPhiZero; ring
    have hswapC : dChiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dChiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dChiZero; ring
    have hcomb : ((130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ 0 (v 0) (v 1) -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ 0 (v 0) (v 1))) -
      ((130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ (v 2) (v 4) (v 3) -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3))) = 0 := by
      rw [mul_zero, hswapC, mul_sub, mul_sub, hchi0'] at h
      rw [mul_zero, hswapP, mul_sub, mul_sub, hphi0'] at h0
      linear_combination h - (81 / 5) * h0
    rw [hdB0, hdB0] at hcomb
    linear_combination hcomb
  have hB1 : (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
      (-(12749 / 300) - (171 / 25) * s6) * v 0 + (95 / 12) * v 1 -
      (-(12749 / 300) + (171 / 25) * s6) * v 3 - (95 / 12) * v 4 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq4
    have h0 := congrArg ((2476099 / 57600 : ℝ) * ·) eq1
    have hcomb : ((2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ (v 0) 0 (v 1) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ (v 0) 0 (v 1))) -
      ((2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ (v 3) (v 2) (v 4) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ (v 3) (v 2) (v 4))) = 0 := by
      rw [mul_zero, mul_sub, mul_sub, hchi2] at h
      rw [mul_zero, mul_sub, mul_sub, hphi2] at h0
      linear_combination h + (s6 * s19 / 10) * h0
    rw [hdB1, hdB2] at hcomb
    linear_combination hcomb
  have hB2 : ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
      (95 / 12) * v 0 + (-(12749 / 300) + (171 / 25) * s6) * v 1 -
      (95 / 12) * v 3 - (-(12749 / 300) - (171 / 25) * s6) * v 4 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq5
    have h0 := congrArg ((2476099 / 57600 : ℝ) * ·) eq2
    have hcomb : ((2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ (v 1) 0 (v 0) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ (v 1) 0 (v 0))) -
      ((2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ (v 4) (v 2) (v 3) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ (v 4) (v 2) (v 3))) = 0 := by
      rw [mul_zero, mul_sub, mul_sub, hchi1] at h
      rw [mul_zero, mul_sub, mul_sub, hphi1] at h0
      linear_combination h + (s6 * s19 / 10) * h0
    rw [hdB2, hdB1] at hcomb
    linear_combination hcomb
  exact sub_eq_zero.mp (sixThree_linear_solve v hA0 hA1 hA2 hB0 hB1 hB2)

/-- **Theorem 4 (Universal prescribed-real-parts counterexample family at `(p, m) = (6, 3)`)**:
for every triple of pairwise distinct negative real numbers `a_0, a_1, a_2 < 0`, there exists
`eps_0 > 0` such that for all `eps in (0, eps_0)` there exist distinct admissible tuples
`s, t : Fin 6 -> C` with pair real parts `a_0, a_1, a_2` and a positive real `sigma` satisfying
`inverseCoefficient s i = sigma * inverseCoefficient t i` for all `i`, with `sigma -> 1` and
`eps * Im(s), eps * Im(t)` converging to `(1, (sqrt 6 +- 1) / sqrt 19, (sqrt 6 -+ 1) / sqrt 19)`.
Consequently `Q_{s, t}(X) = C(sigma^{-1})` is a nonzero constant polynomial. -/
theorem prescribed_real_parts_counterexample_six_three (a : Fin 3 → ℝ)
    (ha_neg : ∀ l, a l < 0) (ha_inj : Function.Injective a) :
    ∃ (ε₀ : ℝ) (S T : ℝ → Fin 6 → ℂ) (σ : ℝ → ℝ),
      0 < ε₀ ∧
      Filter.Tendsto σ (𝓝[>] 0) (𝓝 1) ∧
      Filter.Tendsto (fun ε => ε * (S ε 2).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 + 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (S ε 4).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 - 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (T ε 2).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 - 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (T ε 4).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 + 1) / Real.sqrt 19)) ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        Admissible 3 (S ε) ∧ Admissible 3 (T ε) ∧
        (∀ l : Fin 3, (S ε ⟨2 * l.val, Nat.mul_lt_mul_of_pos_left l.isLt Nat.zero_lt_two⟩).re =
          a l) ∧
        (∀ i : Fin 6, (S ε i).re = (T ε i).re) ∧
        S ε ≠ T ε ∧ 0 < σ ε ∧
        (∀ i : Fin 6, inverseCoefficient (S ε) i = (σ ε : ℂ) * inverseCoefficient (T ε) i) ∧
        substitutedNumerator (S ε) (T ε) = Polynomial.C (((σ ε : ℂ))⁻¹) := by
  obtain ⟨h0, hinj⟩ := sixThreeMap_zero_and_injective a
  obtain ⟨g, hg0, hg_cont, hg_zero, _⟩ := exists_implicit_curve
    (((sixThreeMap_contDiff a).contDiffAt).of_le le_top) h0 hinj
  have hs6_gt1 : 1 < Real.sqrt 6 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs19_pos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  have hβ₁_pos : 0 < (Real.sqrt 6 + 1) / Real.sqrt 19 := div_pos (by linarith) hs19_pos
  have hβ₂_pos : 0 < (Real.sqrt 6 - 1) / Real.sqrt 19 := div_pos (by linarith) hs19_pos
  have hβ_lt : (Real.sqrt 6 - 1) / Real.sqrt 19 < (Real.sqrt 6 + 1) / Real.sqrt 19 :=
    div_lt_div_of_pos_right (by linarith) hs19_pos
  have hc : ∀ k : Fin 6, ContinuousAt (fun ε => g ε k) 0 :=
    fun k => ContinuousAt.comp (g := fun x : Fin 6 → ℝ => x k) (continuousAt_apply k _) hg_cont
  have hpos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < g ε 0 ∧ 0 < g ε 1 ∧ 0 < g ε 2 ∧ 0 < g ε 3 ∧ 0 < g ε 4 ∧ 0 < g ε 5 ∧ g ε 3 < g ε 0 := by
    have h0p := (hc 0).eventually (Ioi_mem_nhds (show 0 < g 0 0 by rw [hg0]; exact hβ₁_pos))
    have h1p := (hc 1).eventually (Ioi_mem_nhds (show 0 < g 0 1 by rw [hg0]; exact hβ₂_pos))
    have h2p := (hc 2).eventually (Ioi_mem_nhds (show (0 : ℝ) < g 0 2 by simp [hg0, sixThreeBase]))
    have h3p := (hc 3).eventually (Ioi_mem_nhds (show 0 < g 0 3 by rw [hg0]; exact hβ₂_pos))
    have h4p := (hc 4).eventually (Ioi_mem_nhds (show 0 < g 0 4 by rw [hg0]; exact hβ₁_pos))
    have h5p := (hc 5).eventually (Ioi_mem_nhds (show (0 : ℝ) < g 0 5 by simp [hg0, sixThreeBase]))
    have hlt := ((hc 0).sub (hc 3)).eventually (Ioi_mem_nhds
      (show (0 : ℝ) < g 0 0 - g 0 3 by rw [hg0]; exact sub_pos.mpr hβ_lt))
    filter_upwards [h0p, h1p, h2p, h3p, h4p, h5p, hlt] with ε h0' h1' h2' h3' h4' h5' hlt'
    change 0 < g ε 0 - g ε 3 at hlt'
    exact ⟨h0', h1', h2', h3', h4', h5', by linarith⟩
  rcases Metric.eventually_nhds_iff.mp (hg_zero.and hpos_ev) with ⟨ε₀, hε₀, hball⟩
  let bs : ℝ → Fin 3 → ℝ := fun ε => ![1 / ε, g ε 0 / ε, g ε 1 / ε]
  let bt : ℝ → Fin 3 → ℝ := fun ε => ![g ε 2 / ε, g ε 3 / ε, g ε 4 / ε]
  let S : ℝ → Fin 6 → ℂ := fun ε => mkPairs a (bs ε)
  let T : ℝ → Fin 6 → ℂ := fun ε => mkPairs a (bt ε)
  let σ : ℝ → ℝ := fun ε => g ε 5
  have hmul_div : ∀ (f : ℝ → ℝ) (L : ℝ), ContinuousAt f 0 → f 0 = L →
      Filter.Tendsto (fun ε : ℝ => ε * (f ε / ε)) (𝓝[>] 0) (𝓝 L) := by
    intro f L hf hL
    have htend : Filter.Tendsto f (𝓝[>] 0) (𝓝 L) :=
      hL ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (mul_div_cancel₀ (f ε) hε.ne').symm
  refine ⟨ε₀, S, T, σ, hε₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : g 0 5 = 1 := by simp [hg0, sixThreeBase]
    exact h5 ▸ (hc 5).tendsto.mono_left nhdsWithin_le_nhds
  · exact hmul_div (fun ε => g ε 0) _ (hc 0) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 1) _ (hc 1) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 3) _ (hc 3) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 4) _ (hc 4) (by simp [hg0, sixThreeBase])
  · intro ε hε_pos hε_lt
    have hdist : dist ε 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt
    obtain ⟨hF, hg0p, hg1p, hg2p, hg3p, hg4p, hg5p, hg30⟩ := hball hdist
    have hbs_pos : ∀ l : Fin 3, 0 < bs ε l := fun l => by
      fin_cases l <;> dsimp [bs]
      · exact div_pos zero_lt_one hε_pos
      · exact div_pos hg0p hε_pos
      · exact div_pos hg1p hε_pos
    have hbt_pos : ∀ l : Fin 3, 0 < bt ε l := fun l => by
      fin_cases l <;> dsimp [bt]
      · exact div_pos hg2p hε_pos
      · exact div_pos hg3p hε_pos
      · exact div_pos hg4p hε_pos
    have hS_adm : Admissible 3 (S ε) := admissible_mkPairs ha_neg ha_inj hbs_pos
    have hT_adm : Admissible 3 (T ε) := admissible_mkPairs ha_neg ha_inj hbt_pos
    have hST_ne : S ε ≠ T ε :=
      mkPairs_ne_of_ne (l := 1) (ne_of_gt (div_lt_div_of_pos_right hg30 hε_pos))
    have hrel : ∀ i : Fin 6,
        inverseCoefficient (S ε) i = (σ ε : ℂ) * inverseCoefficient (T ε) i := by
      refine inverseCoefficient_eq_of_even hS_adm hT_adm fun l => ?_
      obtain ⟨hs0, hs1, hs2⟩ := inverseCoefficient_mkPairs_three a (bs ε)
      obtain ⟨ht0, ht1, ht2⟩ := inverseCoefficient_mkPairs_three a (bt ε)
      let b0 : Fin 3 → ℝ := ![1, g ε 0, g ε 1]
      let b0' : Fin 3 → ℝ := ![g ε 2, g ε 3, g ε 4]
      have hbs_eq : bs ε = fun k => b0 k / ε := by ext k; fin_cases k <;> rfl
      have hbt_eq : bt ε = fun k => b0' k / ε := by ext k; fin_cases k <;> rfl
      have hF_coord : ∀ k : Fin 6, sixThreeMap a (ε, g ε) k = 0 :=
        fun k => congrFun hF k
      fin_cases l
      · change inverseCoefficient (S ε) 0 = (σ ε : ℂ) * inverseCoefficient (T ε) 0
        rw [hs0, ht0, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 0 1 2).1,
          (rescaledPair_scale a b0 hε_pos.ne' 0 1 2).2,
          (rescaledPair_scale a b0' hε_pos.ne' 0 1 2).1,
          (rescaledPair_scale a b0' hε_pos.ne' 0 1 2).2]
        have hr : rescaledPairRe a b0 ε 0 1 2 = σ ε * rescaledPairRe a b0' ε 0 1 2 :=
          sub_eq_zero.mp (hF_coord 0)
        have hi : rescaledPairIm a b0 ε 0 1 2 = σ ε * rescaledPairIm a b0' ε 0 1 2 :=
          sub_eq_zero.mp (hF_coord 3)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
      · change inverseCoefficient (S ε) 2 = (σ ε : ℂ) * inverseCoefficient (T ε) 2
        rw [hs1, ht1, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 1 0 2).1,
          (rescaledPair_scale a b0 hε_pos.ne' 1 0 2).2,
          (rescaledPair_scale a b0' hε_pos.ne' 1 0 2).1,
          (rescaledPair_scale a b0' hε_pos.ne' 1 0 2).2]
        have hr : rescaledPairRe a b0 ε 1 0 2 = σ ε * rescaledPairRe a b0' ε 1 0 2 :=
          sub_eq_zero.mp (hF_coord 1)
        have hi : rescaledPairIm a b0 ε 1 0 2 = σ ε * rescaledPairIm a b0' ε 1 0 2 :=
          sub_eq_zero.mp (hF_coord 4)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
      · change inverseCoefficient (S ε) 4 = (σ ε : ℂ) * inverseCoefficient (T ε) 4
        rw [hs2, ht2, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 2 0 1).1,
          (rescaledPair_scale a b0 hε_pos.ne' 2 0 1).2,
          (rescaledPair_scale a b0' hε_pos.ne' 2 0 1).1,
          (rescaledPair_scale a b0' hε_pos.ne' 2 0 1).2]
        have hr : rescaledPairRe a b0 ε 2 0 1 = σ ε * rescaledPairRe a b0' ε 2 0 1 :=
          sub_eq_zero.mp (hF_coord 2)
        have hi : rescaledPairIm a b0 ε 2 0 1 = σ ε * rescaledPairIm a b0' ε 2 0 1 :=
          sub_eq_zero.mp (hF_coord 5)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
    have hQ : substitutedNumerator (S ε) (T ε) = Polynomial.C (((σ ε : ℂ))⁻¹) := by
      rw [substitutedNumerator_eq_C_iff (by omega) (by omega) hS_adm hT_adm]
      intro i
      have hσc : (σ ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg5p.ne'
      rw [hrel i, ← mul_assoc, inv_mul_cancel₀ hσc, one_mul]
    refine ⟨hS_adm, hT_adm, fun l => by simp [S, mkPairs_even],
      fun i => by simp [S, T, mkPairs_re], hST_ne, hg5p, hrel, hQ⟩

/-- **Main Disproof (`Mathoverflow178616`)**: `Dunham`'s partial-fraction projective-injectivity
claim is false (already at `p = 6`, `m = 3`, e.g. for pair real parts `(-1, -2, -3)`). -/
theorem not_mathoverflow_178616 :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
      ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
      (∀ i, (s i).re = (t i).re) → s ≠ t →
      ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) := by
  intro hall
  let a : Fin 3 → ℝ := ![-1, -2, -3]
  have ha_neg : ∀ l : Fin 3, a l < 0 := fun l => by fin_cases l <;> norm_num [a]
  have ha_inj : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [a] at h ⊢
  obtain ⟨ε₀, S, T, σ, hε₀, _, _, _, _, _, hspec⟩ :=
    prescribed_real_parts_counterexample_six_three a ha_neg ha_inj
  obtain ⟨hS, hT, _, hre, hne, hσ_pos, hrel, _⟩ :=
    hspec (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  exact hall 6 3 (by omega) (by omega) (S (ε₀ / 2)) (T (ε₀ / 2)) hS hT hre hne
    ⟨σ (ε₀ / 2), hσ_pos.ne', hrel⟩

end Mathoverflow178616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178616.main) :=
  Mathoverflow178616.not_mathoverflow_178616
