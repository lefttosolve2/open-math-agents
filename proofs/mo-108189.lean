import OMAStatements.S_mo_108189
import Mathlib

/-!
Proof outline. Write `n` for the dimension and `m = n - 1`.

* Neighbours: `hamming x y = 1` exactly when `y` is `x` with one coordinate flipped, so the ordered
  edge count between `S` and `T` is `∑ x ∈ S, #{i | flip x i ∈ T}`.
* Half cube: every vertex has `n - 1` neighbours inside and one outside, so the ratio is `1/(n-1)`.
* Ball of radius `r` around `c`: a vertex at distance `w < r` keeps all `n` neighbours in the ball,
  one at distance `r` keeps the `r` that move inwards. Summing over the `C(n, w)` vertices at each
  distance gives volume `2n ∑_{j<r} C(m, j)` and boundary `n C(m, r)`.
* `C(m, r+1) C(m, j) ≤ C(m, r) C(m, j+1)` for `j ≤ r` makes `C(m, r) / (2 ∑_{j<r} C(m, j))`
  non-increasing in `r ≥ 1`; admissible radii are `1 ≤ r ≤ n/2` by the symmetry of binomial sums.
* `16^k ≤ 4k C(2k, k)^2` (induction) makes the best ball ratio about `1/√n` against `1/(n-1)`.
-/

open Finset

namespace OMA.P108189

open OMA.S_mo_108189

/-! ### Flipping one coordinate -/

def flip {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n := Function.update x i (!x i)

lemma flip_self {n : ℕ} (x : Vertex n) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

lemma flip_ne {n : ℕ} (x : Vertex n) {i j : Fin n} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, Function.update_apply, h]

lemma flip_flip {n : ℕ} (x : Vertex n) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip_self]
  · rw [flip_ne _ h, flip_ne _ h]

lemma flip_injective {n : ℕ} (x : Vertex n) : Function.Injective (flip x) := by
  intro i j hij
  by_contra h
  have := congrFun hij i
  rw [flip_self, flip_ne _ h] at this
  cases hx : x i <;> simp [hx] at this

lemma hamming_eq_one_iff {n : ℕ} (x y : Vertex n) : hamming x y = 1 ↔ ∃ i, y = flip x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    have hj : ∀ j, x j ≠ y j ↔ j = i := by
      intro j
      have := congrArg (j ∈ ·) hi
      simpa using this
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [flip_self]
      have := (hj j).2 rfl
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [flip_ne _ hji]
      by_contra hc
      exact hji ((hj j).1 (Ne.symm hc))
  · rintro ⟨i, rfl⟩
    unfold hamming
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [flip_self]
    · simp [flip_ne _ hji, hji]

/-- Ordered edges from `S` to `T`. -/
lemma pairs_card {n : ℕ} (S T : Finset (Vertex n)) :
    ((S.product T).filter fun xy : Vertex n × Vertex n => hamming xy.1 xy.2 = 1).card =
      ∑ x ∈ S, (univ.filter fun i => flip x i ∈ T).card := by
  rw [Finset.card_filter, show S.product T = S ×ˢ T from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  have : (T.filter fun y => hamming x y = 1) = (univ.filter fun i => flip x i ∈ T).image (flip x) := by
    ext y
    simp only [mem_filter, mem_image, mem_univ, true_and, hamming_eq_one_iff]
    constructor
    · rintro ⟨hy, i, rfl⟩; exact ⟨i, hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
  rw [this, card_image_of_injective _ (flip_injective x)]

lemma iv_eq {n : ℕ} (S : Finset (Vertex n)) :
    inducedVolume S = ∑ x ∈ S, (univ.filter fun i => flip x i ∈ S).card := by
  unfold inducedVolume; exact pairs_card S S

lemma be_eq {n : ℕ} (S : Finset (Vertex n)) :
    boundaryEdges S = ∑ x ∈ S, (univ.filter fun i => flip x i ∉ S).card := by
  unfold boundaryEdges
  rw [pairs_card]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; ext i; simp

lemma iv_univ (n : ℕ) : inducedVolume (Finset.univ : Finset (Vertex n)) = 2 ^ n * n := by
  rw [iv_eq]; simp

/-! ### Distance from a centre -/

lemma hamming_flip_of_ne {n : ℕ} (c x : Vertex n) (i : Fin n) (h : c i ≠ x i) :
    hamming c (flip x i) + 1 = hamming c x := by
  unfold hamming
  have : (univ.filter fun j => c j ≠ flip x i j) = (univ.filter fun j => c j ≠ x j).erase i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hj : j = i
    · subst hj
      rw [flip_self]
      cases hc : c j <;> cases hx : x j <;> simp_all
    · rw [flip_ne _ hj]; simp [hj]
  rw [this, Finset.card_erase_add_one]
  simpa using h

lemma hamming_flip_of_eq {n : ℕ} (c x : Vertex n) (i : Fin n) (h : c i = x i) :
    hamming c (flip x i) = hamming c x + 1 := by
  have h' : c i ≠ flip x i i := by
    rw [flip_self, h]; cases x i <;> simp
  have := hamming_flip_of_ne c (flip x i) i h'
  rw [flip_flip] at this
  exact this.symm

lemma layer_card {n : ℕ} (c : Vertex n) (w : ℕ) :
    (univ.filter fun x : Vertex n => hamming c x = w).card = n.choose w := by
  have hc : n.choose w = (powersetCard w (univ : Finset (Fin n))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hc]
  refine Finset.card_nbij' (fun x => univ.filter fun i => c i ≠ x i)
    (fun s => fun i => if i ∈ s then !c i else c i) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe] at hx ⊢
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_powersetCard, subset_univ, true_and]
    exact hx
  · intro s hs
    rw [mem_coe] at hs ⊢
    simp only [mem_powersetCard, subset_univ, true_and] at hs
    simp only [mem_filter, mem_univ, true_and]
    unfold hamming
    convert hs using 2
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  · intro x _
    funext i
    by_cases h : c i = x i
    · simp [h]
    · have : x i = !c i := by cases hc : c i <;> cases hx : x i <;> simp_all
      simp [h, this]
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

lemma mem_ball {n : ℕ} (c x : Vertex n) (r : ℕ) : x ∈ hammingBall c r ↔ hamming c x ≤ r := by
  simp [hammingBall]

lemma sum_ball {n : ℕ} (c : Vertex n) (r : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ hammingBall c r, g (hamming c x) = ∑ w ∈ range (r + 1), n.choose w * g w := by
  have hmaps : ∀ x ∈ hammingBall c r, hamming c x ∈ range (r + 1) := by
    intro x hx
    rw [mem_ball] at hx
    rw [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  have hfib : ((hammingBall c r).filter fun x => hamming c x = w) =
      univ.filter fun x : Vertex n => hamming c x = w := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_ball]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, smul_eq_mul,
    hfib, layer_card]

lemma card_in_ball {n : ℕ} (c x : Vertex n) (r : ℕ) (hx : hamming c x ≤ r) :
    (univ.filter fun i => flip x i ∈ hammingBall c r).card =
      if hamming c x < r then n else hamming c x := by
  split_ifs with hlt
  · rw [Finset.filter_true_of_mem, card_univ, Fintype.card_fin]
    intro i _
    rw [mem_ball]
    by_cases h : c i = x i
    · rw [hamming_flip_of_eq c x i h]; omega
    · have := hamming_flip_of_ne c x i h; omega
  · have hfe : (univ.filter fun i => flip x i ∈ hammingBall c r) =
        univ.filter fun i => c i ≠ x i := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_ball]
      by_cases h : c i = x i
      · rw [hamming_flip_of_eq c x i h]
        constructor
        · intro hh; omega
        · intro hh; exact absurd h hh
      · have := hamming_flip_of_ne c x i h
        constructor
        · intro _; exact h
        · intro _; omega
    rw [hfe]; rfl

lemma card_out_ball {n : ℕ} (c x : Vertex n) (r : ℕ) (hx : hamming c x ≤ r) :
    (univ.filter fun i => flip x i ∉ hammingBall c r).card =
      if hamming c x < r then 0 else n - hamming c x := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => flip x i ∈ hammingBall c r)
  rw [card_in_ball c x r hx, card_univ, Fintype.card_fin] at hsum
  split_ifs at hsum ⊢ with hlt
  · omega
  · omega

/-! ### Closed forms for balls (dimension `m + 1`) -/

lemma iv_aux (m r : ℕ) :
    (m + 1) * ∑ w ∈ range r, (m + 1).choose w + r * (m + 1).choose r =
      2 * (m + 1) * ∑ j ∈ range r, m.choose j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, sum_range_succ]
    have e1 : (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) := by
      have h1 := Nat.choose_succ_right_eq m r
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      rcases le_or_gt r m with h | h
      · zify [h] at h1 ⊢
        linear_combination (-1 : ℤ) * h1
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m < r + 1)]
        simp
    have e2 := Nat.choose_mul_succ_eq m r
    have e3 : (m + 1) * (m + 1).choose r = r * (m + 1).choose r + (m + 1 - r) * (m + 1).choose r := by
      rcases le_or_gt r (m + 1) with h | h
      · rw [← add_mul]; congr 1; omega
      · rw [Nat.choose_eq_zero_of_lt h]; simp
    nlinarith [e1, e2, e3, ih]

lemma iv_ball (m : ℕ) (c : Vertex (m + 1)) (r : ℕ) :
    inducedVolume (hammingBall c r) = 2 * (m + 1) * ∑ j ∈ range r, m.choose j := by
  rw [iv_eq, Finset.sum_congr rfl (fun x hx => card_in_ball c x r ((mem_ball c x r).1 hx))]
  rw [sum_ball c r (fun w => if w < r then m + 1 else w), sum_range_succ, ← iv_aux]
  simp only [lt_irrefl, if_false]
  rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    rw [if_pos hw]; ring
  · ring

lemma be_ball (m : ℕ) (c : Vertex (m + 1)) (r : ℕ) :
    boundaryEdges (hammingBall c r) = (m + 1) * m.choose r := by
  rw [be_eq, Finset.sum_congr rfl (fun x hx => card_out_ball c x r ((mem_ball c x r).1 hx))]
  rw [sum_ball c r (fun w => if w < r then 0 else m + 1 - w), sum_range_succ]
  rw [Finset.sum_eq_zero (fun w hw => by rw [mem_range] at hw; simp [hw])]
  simp only [lt_irrefl, if_false, zero_add]
  have := Nat.choose_mul_succ_eq m r
  linarith

/-! ### Binomial sums -/

lemma two_sum_le (m k : ℕ) (hk : 2 * k ≤ m + 1) :
    2 * ∑ j ∈ range k, m.choose j ≤ 2 ^ m := by
  set A := range k
  set A' := A.image (fun i => m - i)
  have hdisj : Disjoint A A' := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [A', A, mem_image, mem_range] at hj hj'
    obtain ⟨i, hi, rfl⟩ := hj'
    omega
  have hinj : Set.InjOn (fun i => m - i) (A : Set ℕ) := by
    intro i hi j hj h
    simp only [A, coe_range, Set.mem_Iio] at hi hj
    simp only at h
    omega
  have hA' : ∑ j ∈ A', m.choose j = ∑ j ∈ A, m.choose j := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [A, mem_range] at hi
    exact Nat.choose_symm (by omega)
  have hsub : A ∪ A' ⊆ range (m + 1) := by
    intro j hj
    simp only [A', A, mem_union, mem_image, mem_range] at hj ⊢
    omega
  calc 2 * ∑ j ∈ A, m.choose j = ∑ j ∈ A ∪ A', m.choose j := by
        rw [Finset.sum_union hdisj, hA']; ring
    _ ≤ ∑ j ∈ range (m + 1), m.choose j := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ m := Nat.sum_range_choose m

lemma two_sum_gt (m k : ℕ) (hk : m ≤ 2 * k) (hkm : k ≤ m) :
    2 ^ m < 2 * ∑ j ∈ range (k + 1), m.choose j := by
  set A := range (k + 1)
  set A' := A.image (fun i => m - i)
  have hinj : Set.InjOn (fun i => m - i) (A : Set ℕ) := by
    intro i hi j hj h
    simp only [A, coe_range, Set.mem_Iio] at hi hj
    simp only at h
    omega
  have hA' : ∑ j ∈ A', m.choose j = ∑ j ∈ A, m.choose j := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [A, mem_range] at hi
    exact Nat.choose_symm (by omega)
  have hsup : range (m + 1) ⊆ A ∪ A' := by
    intro j hj
    simp only [A', A, mem_union, mem_image, mem_range] at hj ⊢
    by_cases h : j ≤ k
    · left; omega
    · right; exact ⟨m - j, by omega, by omega⟩
  have hk_in : k ∈ A ∩ A' := by
    simp only [A', A, mem_inter, mem_image, mem_range]
    exact ⟨by omega, m - k, by omega, by omega⟩
  have hpos : 0 < ∑ j ∈ A ∩ A', m.choose j :=
    lt_of_lt_of_le (Nat.choose_pos hkm) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk_in)
  have hui := Finset.sum_union_inter (s₁ := A) (s₂ := A') (f := fun j => m.choose j)
  have hle : ∑ j ∈ range (m + 1), m.choose j ≤ ∑ j ∈ A ∪ A', m.choose j :=
    Finset.sum_le_sum_of_subset hsup
  rw [Nat.sum_range_choose] at hle
  omega

lemma choose_cross (m j r : ℕ) (h : j ≤ r) :
    m.choose (r + 1) * m.choose j ≤ m.choose r * m.choose (j + 1) := by
  have key : (m - r) * (j + 1) ≤ (m - j) * (r + 1) := by
    rcases le_or_gt r m with h' | h'
    · have hjm : j ≤ m := h.trans h'
      zify [h', hjm]
      nlinarith
    · simp [Nat.sub_eq_zero_of_le h'.le]
  have e1 := Nat.choose_succ_right_eq m r
  have e2 := Nat.choose_succ_right_eq m j
  refine Nat.le_of_mul_le_mul_right (c := (r + 1) * (j + 1)) ?_ (by positivity)
  calc m.choose (r + 1) * m.choose j * ((r + 1) * (j + 1))
        = (m.choose (r + 1) * (r + 1)) * m.choose j * (j + 1) := by ring
    _ = m.choose r * (m - r) * m.choose j * (j + 1) := by rw [e1]
    _ = m.choose r * m.choose j * ((m - r) * (j + 1)) := by ring
    _ ≤ m.choose r * m.choose j * ((m - j) * (r + 1)) := Nat.mul_le_mul_left _ key
    _ = m.choose r * (m.choose j * (m - j)) * (r + 1) := by ring
    _ = m.choose r * (m.choose (j + 1) * (j + 1)) * (r + 1) := by rw [e2]
    _ = m.choose r * m.choose (j + 1) * ((r + 1) * (j + 1)) := by ring

lemma step_le (m r : ℕ) :
    m.choose (r + 1) * ∑ j ∈ range r, m.choose j ≤
      m.choose r * ∑ j ∈ range (r + 1), m.choose j := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ range r, m.choose (r + 1) * m.choose j
        ≤ ∑ j ∈ range r, m.choose r * m.choose (j + 1) :=
          Finset.sum_le_sum fun j hj => choose_cross m j r (le_of_lt (mem_range.1 hj))
    _ = m.choose r * ∑ j ∈ range r, m.choose (j + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ m.choose r * ∑ j ∈ range (r + 1), m.choose j := by
        apply Nat.mul_le_mul_left
        rw [Finset.sum_range_succ' (fun j => m.choose j)]
        omega

/-- The ratio of a ball, in closed form. -/
noncomputable def f (m r : ℕ) : ℝ := (m.choose r : ℝ) / (2 * ∑ j ∈ range r, (m.choose j : ℝ))

lemma sum_pos (m r : ℕ) (hr : 1 ≤ r) : 0 < ∑ j ∈ range r, (m.choose j : ℝ) := by
  have : (1 : ℝ) ≤ ∑ j ∈ range r, (m.choose j : ℝ) := by
    have h0 : (0 : ℕ) ∈ range r := mem_range.2 hr
    have := Finset.single_le_sum (f := fun j => (m.choose j : ℝ)) (fun _ _ => by positivity) h0
    simpa using this
  linarith

lemma f_succ_le (m r : ℕ) (hr : 1 ≤ r) : f m (r + 1) ≤ f m r := by
  unfold f
  have h1 := sum_pos m r hr
  have h2 := sum_pos m (r + 1) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := step_le m r
  have hc : ((m.choose (r + 1) * ∑ j ∈ range r, m.choose j : ℕ) : ℝ) ≤
      ((m.choose r * ∑ j ∈ range (r + 1), m.choose j : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at hc
  nlinarith

lemma f_anti (m r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) : f m s ≤ f m r := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_refl _
  | succ s hs ih => exact (f_succ_le m s (by omega)).trans ih

/-- The ratio of a ball through the closed forms. -/
lemma ratio_ball (m : ℕ) (c : Vertex (m + 1)) (r : ℕ) :
    expansionRatio (hammingBall c r) = f m r := by
  unfold expansionRatio f
  rw [iv_ball, be_ball]
  push_cast
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · have := sum_pos m r h
    field_simp

lemma admissible_iff (m : ℕ) (c : Vertex (m + 1)) (r : ℕ) :
    IsAdmissible (hammingBall c r) ↔
      1 ≤ r ∧ 2 * ∑ j ∈ range r, m.choose j ≤ 2 ^ m := by
  unfold IsAdmissible
  rw [iv_ball, iv_univ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at h1
      · exact h
    · have : 2 * (2 * (m + 1) * ∑ j ∈ range r, m.choose j) ≤ 2 ^ (m + 1) * (m + 1) := h2
      rw [pow_succ] at this
      nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : 0 < ∑ j ∈ range r, m.choose j :=
        lt_of_lt_of_le (by simp) (Finset.single_le_sum (f := fun j => m.choose j)
          (fun _ _ => Nat.zero_le _) (mem_range.2 h1))
      positivity
    · rw [pow_succ]
      nlinarith

lemma admissible_le (m : ℕ) (hm : 1 ≤ m) (c : Vertex (m + 1)) (r : ℕ)
    (h : IsAdmissible (hammingBall c r)) : 1 ≤ r ∧ r ≤ (m + 1) / 2 := by
  rw [admissible_iff] at h
  refine ⟨h.1, ?_⟩
  by_contra hlt
  push_neg at hlt
  have hgt := two_sum_gt m ((m + 1) / 2) (by omega) (by omega)
  have hmono : ∑ j ∈ range ((m + 1) / 2 + 1), m.choose j ≤ ∑ j ∈ range r, m.choose j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

lemma admissible_mid (m : ℕ) (hm : 1 ≤ m) (c : Vertex (m + 1)) :
    IsAdmissible (hammingBall c ((m + 1) / 2)) := by
  rw [admissible_iff]
  exact ⟨by omega, two_sum_le m _ (by omega)⟩

/-! ### Half cube -/

lemma half_in (d : ℕ) (x : Vertex (d + 2)) (hx : x ∈ coordinateHalf d) :
    (univ.filter fun i => flip x i ∈ coordinateHalf d).card = d + 1 := by
  simp only [coordinateHalf, mem_filter, mem_univ, true_and] at hx
  have : (univ.filter fun i => flip x i ∈ coordinateHalf d) = univ.erase 0 := by
    ext i
    simp only [coordinateHalf, mem_filter, mem_univ, true_and, mem_erase, and_true]
    by_cases h : i = 0
    · subst h; rw [flip_self, hx]; simp
    · rw [flip_ne _ (Ne.symm h), hx]; simp [h]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

lemma half_out (d : ℕ) (x : Vertex (d + 2)) (hx : x ∈ coordinateHalf d) :
    (univ.filter fun i => flip x i ∉ coordinateHalf d).card = 1 := by
  simp only [coordinateHalf, mem_filter, mem_univ, true_and] at hx
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  simp only [coordinateHalf, mem_filter, mem_univ, true_and, mem_singleton]
  by_cases h : i = 0
  · subst h; rw [flip_self, hx]; simp
  · rw [flip_ne _ (Ne.symm h), hx]; simp [h]

lemma half_card (d : ℕ) : 2 * (coordinateHalf d).card = 2 ^ (d + 2) := by
  have hbij : (coordinateHalf d).card = (univ.filter fun x : Vertex (d + 2) => ¬ x 0 = false).card := by
    refine Finset.card_nbij' (fun x => flip x 0) (fun x => flip x 0) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coordinateHalf, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hx ⊢
      rw [flip_self, hx]; simp
    · intro x hx
      simp only [coordinateHalf, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hx ⊢
      rw [flip_self]; cases h : x 0 <;> simp_all
    · intro x _; exact flip_flip x 0
    · intro x _; exact flip_flip x 0
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Vertex (d + 2)))) (fun x => x 0 = false)
  rw [card_univ] at hsum
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  unfold coordinateHalf
  rw [← hsum]
  unfold coordinateHalf at hbij
  omega

lemma half_iv (d : ℕ) : inducedVolume (coordinateHalf d) = (coordinateHalf d).card * (d + 1) := by
  rw [iv_eq, Finset.sum_congr rfl (fun x hx => half_in d x hx), sum_const, smul_eq_mul]

lemma half_be (d : ℕ) : boundaryEdges (coordinateHalf d) = (coordinateHalf d).card := by
  rw [be_eq, Finset.sum_congr rfl (fun x hx => half_out d x hx), sum_const, smul_eq_mul, mul_one]

lemma half_ratio (d : ℕ) : expansionRatio (coordinateHalf d) = 1 / ((d : ℝ) + 1) := by
  unfold expansionRatio
  rw [half_iv, half_be]
  have hc : (0 : ℝ) < (coordinateHalf d).card := by
    have := half_card d
    have : 0 < (coordinateHalf d).card := by
      have : 0 < 2 ^ (d + 2) := by positivity
      omega
    exact_mod_cast this
  push_cast
  field_simp

lemma half_admissible (d : ℕ) : IsAdmissible (coordinateHalf d) := by
  unfold IsAdmissible
  rw [half_iv, iv_univ]
  have := half_card d
  refine ⟨?_, ?_⟩
  · have : 0 < (coordinateHalf d).card := by
      have : 0 < 2 ^ (d + 2) := by positivity
      omega
    positivity
  · nlinarith

/-! ### Central binomial bound -/

lemma central_bound (k : ℕ) (hk : 1 ≤ k) : 16 ^ k ≤ 4 * k * (Nat.centralBinom k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    have e := Nat.succ_mul_centralBinom_succ k
    have h2 : 16 ^ (k + 1) * (k + 1) ≤ 4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2 * (k + 1) := by
      calc 16 ^ (k + 1) * (k + 1) = 16 * (16 ^ k * (k + 1)) := by ring
        _ ≤ 16 * (4 * k * (Nat.centralBinom k) ^ 2 * (k + 1)) := by gcongr
        _ ≤ 16 * ((2 * k + 1) ^ 2 * (Nat.centralBinom k) ^ 2) := by
            apply Nat.mul_le_mul_left
            have : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
            calc 4 * k * (Nat.centralBinom k) ^ 2 * (k + 1)
                = (4 * k * (k + 1)) * (Nat.centralBinom k) ^ 2 := by ring
              _ ≤ (2 * k + 1) ^ 2 * (Nat.centralBinom k) ^ 2 := Nat.mul_le_mul_right _ this
        _ = 4 * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by rw [e]; ring
        _ = 4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2 * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos k)

/-! ### The statement's dimension `d + 2` -/

lemma ratio_ball' (d : ℕ) (c : Vertex (d + 2)) (r : ℕ) :
    expansionRatio (hammingBall c r) = f (d + 1) r := ratio_ball (d + 1) c r

lemma admissible_le' (d : ℕ) (c : Vertex (d + 2)) (r : ℕ) (h : IsAdmissible (hammingBall c r)) :
    1 ≤ r ∧ r ≤ (d + 2) / 2 := admissible_le (d + 1) (by omega) c r h

lemma admissible_mid' (d : ℕ) (c : Vertex (d + 2)) :
    IsAdmissible (hammingBall c ((d + 2) / 2)) := admissible_mid (d + 1) (by omega) c

end OMA.P108189

open OMA.P108189 OMA.S_mo_108189 in
theorem OMA.solution : type_of% @OMA.S_mo_108189.main := by
  refine ⟨fun d => ⟨half_admissible d, half_ratio d⟩, ?_, ?_⟩
  · intro d center
    intro r₀ B
    refine ⟨admissible_mid' d center, ratio_ball' d center r₀, ?_⟩
    intro r hr
    show expansionRatio (hammingBall center r₀) ≤ expansionRatio (hammingBall center r)
    rw [ratio_ball' d center r₀, ratio_ball' d center r]
    obtain ⟨h1, h2⟩ := admissible_le' d center r hr
    exact f_anti (d + 1) r r₀ h1 h2
  · intro C hC
    obtain ⟨k, hk⟩ : ∃ k : ℕ, C ^ 2 < (k : ℝ) + 1 := by
      refine ⟨⌈C ^ 2⌉₊, ?_⟩
      have := Nat.le_ceil (C ^ 2)
      linarith
    refine ⟨2 * k + 1, fun center r hr => ?_⟩
    set K := k + 1 with hK
    obtain ⟨h1, h2⟩ := admissible_le' (2 * k + 1) center r hr
    have hmid : (2 * k + 1 + 2) / 2 = K := by omega
    rw [hmid] at h2
    rw [half_ratio, ratio_ball' (2 * k + 1) center r]
    refine lt_of_lt_of_le ?_ (f_anti _ r K h1 h2)
    -- `f (2K) K ≥ C(2K, K) / 4 ^ K`
    have hsum := two_sum_le (2 * k + 1 + 1) K (by omega)
    have hm2 : 2 * k + 1 + 1 = 2 * K := by omega
    have hcb : (2 * k + 1 + 1).choose K = Nat.centralBinom K := by
      rw [hm2, Nat.centralBinom_eq_two_mul_choose]
    have hcen := central_bound K (by omega)
    unfold f
    rw [hcb]
    have hS := sum_pos (2 * k + 1 + 1) K (by omega)
    have hsumR : 2 * ∑ j ∈ range K, ((2 * k + 1 + 1).choose j : ℝ) ≤ 4 ^ K := by
      have : ((2 * ∑ j ∈ range K, (2 * k + 1 + 1).choose j : ℕ) : ℝ) ≤ ((2 ^ (2 * k + 1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsum
      push_cast at this
      rw [hm2, pow_mul] at this
      norm_num at this
      exact this
    have hcenR : (16 : ℝ) ^ K ≤ 4 * K * (Nat.centralBinom K : ℝ) ^ 2 := by exact_mod_cast hcen
    have hKR : C ^ 2 < (K : ℝ) := by rw [hK]; push_cast; linarith
    have hcpos : (0 : ℝ) < Nat.centralBinom K := by exact_mod_cast Nat.centralBinom_pos K
    have h4pos : (0 : ℝ) < 4 ^ K := by positivity
    have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
    -- `C * 4^K < 2K * C(2K,K)` from the squares
    have h16 : (16 : ℝ) ^ K = (4 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : (C * 4 ^ K) ^ 2 < (2 * K * Nat.centralBinom K) ^ 2 := by
      have : (C * 4 ^ K) ^ 2 = C ^ 2 * 16 ^ K := by rw [h16]; ring
      rw [this]
      calc C ^ 2 * 16 ^ K < K * 16 ^ K := by
            apply mul_lt_mul_of_pos_right hKR; positivity
        _ ≤ K * (4 * K * (Nat.centralBinom K : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hcenR hKpos.le
        _ = (2 * K * Nat.centralBinom K) ^ 2 := by ring
    have hlt : C * 4 ^ K < 2 * K * Nat.centralBinom K := by
      have hb : (0 : ℝ) ≤ 2 * K * Nat.centralBinom K := by positivity
      nlinarith [sq_nonneg (C * 4 ^ K - 2 * K * Nat.centralBinom K),
        sq_nonneg (C * 4 ^ K + 2 * K * Nat.centralBinom K)]
    have hd : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * K := by rw [hK]; push_cast; ring
    rw [hd]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc C * (2 * ∑ j ∈ range K, ((2 * k + 1 + 1).choose j : ℝ))
        ≤ C * 4 ^ K := by apply mul_le_mul_of_nonneg_left hsumR hC.le
      _ < Nat.centralBinom K * (2 * K) := by linarith
