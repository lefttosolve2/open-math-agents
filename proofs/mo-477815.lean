import OMAStatements.S_mo_477815

open scoped BigOperators
open OMA.S_mo_477815

namespace OMA.Quadratic

lemma separateRows {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ι → ℝ)
    (h : ∀ y ∈ stdSimplex ℝ ι, (∑ i, y i • r i) ≠ 0) :
    ∃ v : ι → ℝ, ∀ i, 0 < ∑ j, r i j * v j := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := ∑ i, (LinearMap.proj i).smulRight (r i)
  have hL (y : ι → ℝ) : L y = ∑ i, y i • r i := by
    simp [L, LinearMap.sum_apply]
  have hz : (0 : ι → ℝ) ∉ L '' stdSimplex ℝ ι := by
    rintro ⟨y, hy, he⟩
    exact h y hy ((hL y).symm.trans he)
  have hc : Convex ℝ (L '' stdSimplex ℝ ι) := (convex_stdSimplex ℝ ι).linear_image L
  have hclosed : IsClosed (L '' stdSimplex ℝ ι) :=
    ((isCompact_stdSimplex ℝ ι).image L.continuous_of_finiteDimensional).isClosed
  obtain ⟨f, u, hfu, hf⟩ := geometric_hahn_banach_point_closed hc hclosed hz
  have hu : 0 < u := by simpa using hfu
  refine ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
  have hv (i : ι) : L (Pi.single i 1) = r i := by
    rw [hL, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hr : u < f (r i) := hf _ ⟨_, single_mem_stdSimplex ℝ i, hv i⟩
  have he : (∑ j, r i j • Pi.single j (1 : ℝ)) = r i := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have hf' := congrArg (fun z => f z) he
  rw [map_sum] at hf'
  simp only [map_smul, smul_eq_mul] at hf'
  rw [hf']
  exact hu.trans hr

lemma expanding {n : ℕ} (rows : (i : Fin n) → Row i)
    (hc : @Quiver.IsStronglyConnected (Fin n) (dependencyQuiver rows))
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (hi : satisfiesInequalities rows s) :
    ∃ v : Fin n → ℝ, ∀ i, (positiveDegree (rows i) : ℝ) * v i <
      ∑ j, ((negativeIndices (rows i)).count j : ℝ) * v j := by
  let N (i j : Fin n) : ℝ := (negativeIndices (rows i)).count j
  let d (i : Fin n) : ℝ := positiveDegree (rows i)
  let r (i j : Fin n) := N i j - (if i = j then d i else 0)
  have hN (i j : Fin n) : 0 ≤ N i j := by dsimp [N]; positivity
  obtain ⟨v, hv⟩ := separateRows r (by
    intro y hy hz
    have he (j : Fin n) : (∑ i, N i j * y i) = d j * y j := by
      have hzj := congrFun hz j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, r,
        mul_comm (y _), sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at hzj
      exact sub_eq_zero.mp hzj
    have hy0 : ∀ i, 0 ≤ y i := hy.1
    have hyp : ∃ i, 0 < y i := by
      by_contra! h
      have hz' (i : Fin n) : y i = 0 := le_antisymm (h i) (hy0 i)
      have ht := hy.2
      simp [hz'] at ht
    obtain ⟨k, hk⟩ := hyp
    have hedge (i j : Fin n) (hm : j ∈ negativeIndices (rows i)) (hyi : 0 < y i) : 0 < y j := by
      have hp : 0 < N i j := by
        change 0 < (((negativeIndices (rows i)).count j : ℕ) : ℝ)
        exact_mod_cast List.count_pos_iff.mpr hm
      have hle : N i j * y i ≤ ∑ z, N z j * y z :=
        Finset.single_le_sum (fun z _ => mul_nonneg (hN z j) (hy0 z)) (Finset.mem_univ i)
      by_contra! hn
      rw [he, le_antisymm hn (hy0 j), mul_zero] at hle
      exact (mul_pos hp hyi).not_ge hle
    have hypos (j : Fin n) : 0 < y j := by
      letI : Quiver (Fin n) := dependencyQuiver rows
      obtain ⟨p⟩ := hc k j
      induction p with
      | nil => exact hk
      | @cons i j p e ih =>
        have hm : PLift (j ∈ negativeIndices (rows i)) := e
        exact hedge i j hm.down ih
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun i => y i / s i)
      ⟨k, Finset.mem_univ k⟩
    let t := y m / s m
    have ht : 0 < t := div_pos (hypos m) (hs m)
    have htm : t * s m = y m := div_mul_cancel₀ _ (hs m).ne'
    have hty (j : Fin n) : t * s j ≤ y j := (le_div_iff₀ (hs j)).mp (hm j (Finset.mem_univ j))
    have hi' : d m * s m < ∑ j, N j m * s j := hi m
    apply (mul_lt_mul_of_pos_left hi' ht).not_ge
    calc
      t * (∑ j, N j m * s j) = ∑ j, N j m * (t * s j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j, N j m * y j := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hty j) (hN j m))
      _ = t * (d m * s m) := by rw [he, ← htm]; ring)
  refine ⟨v, fun i => ?_⟩
  have h := hv i
  simp only [r, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  exact sub_pos.mp h

lemma count_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (v : ι → ℝ) : (∑ j, (l.count j : ℝ) * v j) = (l.map v).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have h (j : ι) : (((k :: l).count j : ℕ) : ℝ) * v j =
        (l.count j : ℝ) * v j + (if k = j then v j else 0) := by
      by_cases e : k = j
      · subst j
        simp [add_mul]
      · simp [List.count_cons_of_ne e, e]
    simp [h, Finset.sum_add_distrib, ih, add_comm]

lemma prod_exp_neg {ι : Type*} (l : List ι) (v : ι → ℝ) :
    (l.map (fun j => Real.exp (-v j))).prod = Real.exp (-(l.map v).sum) := by
  induction l with
  | nil => simp
  | cons j l ih => simp [ih, Real.exp_add, mul_comm]

lemma prod_mono {ι : Type*} (l : List ι) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    (l.map x).prod ≤ (l.map y).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hxy i) ih
      (List.prod_nonneg (by simpa using fun j (_ : j ∈ l) => hx j)) ((hx i).trans (hxy i))

lemma realize {n : ℕ} (rows : (i : Fin n) → Row i) {b w : Fin n → ℝ}
    (hb : ∀ i, 0 < b i) (hw : ∀ i, 0 < w i)
    (h : ∀ i, ((negativeIndices (rows i)).map b).prod + w i ≤
      b i ^ positiveDegree (rows i)) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∀ i,
      x i ^ positiveDegree (rows i) = ((negativeIndices (rows i)).map x).prod + w i := by
  let d (i : Fin n) := positiveDegree (rows i)
  have hd (i : Fin n) : d i = 1 ∨ d i = 2 := by
    unfold d
    rcases rows i with j | (j | j) <;> simp [positiveDegree]
  let P (x : Fin n → ℝ) (i : Fin n) := ((negativeIndices (rows i)).map x).prod + w i
  have hP (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin n) : 0 < P x i := by
    apply add_pos_of_nonneg_of_pos _ (hw i)
    exact List.prod_nonneg (by simpa using fun j (_ : j ∈ negativeIndices (rows i)) => hx j)
  let G (x : Fin n → ℝ) (i : Fin n) := if d i = 2 then Real.sqrt (P x i) else P x i
  have hG (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin n) : 0 < G x i := by
    dsimp [G]
    split
    · exact Real.sqrt_pos.2 (hP x hx i)
    · exact hP x hx i
  have hGm {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i)
      (i : Fin n) : G x i ≤ G y i := by
    have hh : P x i ≤ P y i := add_le_add_left (prod_mono _ hx hxy) _
    by_cases hh' : d i = 2
    · simp only [G, hh', if_true]
      exact Real.sqrt_le_sqrt hh
    · simpa only [G, hh', if_false] using hh
  letI (i : Fin n) : Fact ((0 : ℝ) ≤ b i) := ⟨(hb i).le⟩
  let Box := (i : Fin n) → Set.Icc (0 : ℝ) (b i)
  let val (u : Box) (i : Fin n) : ℝ := (u i).val
  have hval (u : Box) (i : Fin n) : 0 ≤ val u i := (u i).property.1
  have hGb (i : Fin n) : G b i ≤ b i := by
    have hi : P b i ≤ b i ^ d i := h i
    rcases hd i with h1 | h2
    · simpa [G, h1] using hi
    · simp only [G, h2, if_true]
      exact (Real.sqrt_le_left (hb i).le).2 (by simpa only [h2] using hi)
  let T : Box →o Box :=
    { toFun := fun u i => ⟨G (val u) i, (hG _ (hval u) i).le,
        (hGm (hval u) (fun j => (u j).property.2) i).trans (hGb i)⟩
      monotone' := fun u v huv i => hGm (hval u) (fun j => huv j) i }
  let u := T.lfp
  have he (i : Fin n) : G (val u) i = val u i :=
    congrArg (fun z : Box => val z i) T.map_lfp
  refine ⟨val u, fun i => (he i) ▸ hG _ (hval u) i, fun i => ?_⟩
  change val u i ^ d i = P (val u) i
  rw [← he i]
  rcases hd i with h1 | h2
  · simp [G, h1]
  · simpa only [G, h2, if_true] using Real.sq_sqrt (hP _ (hval u) i).le

end OMA.Quadratic

open OMA.Quadratic

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  intro n a rows ha hc hs
  obtain ⟨s, hs, hi⟩ := hs
  obtain ⟨v, hv⟩ := expanding rows hc hs hi
  let b (i : Fin n) := Real.exp (-v i)
  have hb (i : Fin n) : 0 < b i := Real.exp_pos _
  let g (i : Fin n) := b i ^ positiveDegree (rows i) - ((negativeIndices (rows i)).map b).prod
  have hg (i : Fin n) : 0 < g i := by
    apply sub_pos.mpr
    dsimp only [b]
    rw [prod_exp_neg, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    rw [← count_sum]
    simpa only [mul_neg] using neg_lt_neg (hv i)
  let w (i : Fin n) := s i / a i
  have hw (i : Fin n) : 0 < w i := div_pos (hs i) (ha i)
  let R := 1 + ∑ i, w i / g i
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => div_nonneg (hw i).le (hg i).le))
  let t := 1 / R
  have ht : 0 < t := one_div_pos.mpr hR
  have htg (i : Fin n) : t * w i ≤ g i := by
    have hh : w i / g i ≤ R := by
      have hsum : w i / g i ≤ ∑ j, w j / g j :=
        Finset.single_le_sum (fun j _ => div_nonneg (hw j).le (hg j).le) (Finset.mem_univ i)
      dsimp [R]
      linarith
    dsimp [t]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using (div_le_iff₀ (hg i)).mp hh)
  obtain ⟨x, hx, he⟩ := realize rows hb (fun i => mul_pos ht (hw i)) (fun i => by
    have hgi := htg i
    dsimp [g] at hgi
    linarith)
  refine ⟨x, fun i => t * s i, hx, fun i => mul_pos ht (hs i), fun i => ?_, ?_⟩
  · rw [he i, add_sub_cancel_left]
    have hwa : a i * w i = s i := by
      dsimp [w]
      rw [mul_comm, div_mul_cancel₀ _ (ha i).ne']
    calc
      t * s i = t * (a i * w i) := by rw [hwa]
      _ = a i * (t * w i) := by ring
  · intro i
    have hh := mul_lt_mul_of_pos_left (hi i) ht
    rw [Finset.mul_sum] at hh
    simpa only [mul_left_comm] using hh
