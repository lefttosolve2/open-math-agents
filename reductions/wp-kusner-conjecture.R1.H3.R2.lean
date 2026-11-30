import OMAReductions.R_wp_kusner_conjecture_R1

/-!
An axis-parallel edge forces every other vertex onto its coordinate midplane.
Deleting that coordinate then embeds all but the two endpoints isometrically
in one dimension less. Thus above the base dimension only configurations
without an axis-parallel edge need an independent bound. The coordinate-level
rank bound and its equality condition settle every configuration with at most
2d non-base levels, including all sets with at most three levels per coordinate.
One coordinate may be omitted from the level count altogether. A pair whose
projected metric embeds in the line can be contracted. The remaining tests
only concern samples of exactly 2d+1 lattice points in the box [0,2k]^d,
with common distance 2k and k at least 3. The distance-four case is settled
in every positive dimension by deleting the endpoints of an unequal two-coordinate edge.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R2

open OMA.S_wp_kusner_conjecture
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset (Fin 5 → ℝ), S.card = 11 →
    ∀ k : ℕ, 3 ≤ k →
    (∀ x ∈ S, ∀ i, ∃ z : Fin (2*k+1), x i = z.val) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = 2*(k:ℝ)) →
    (∀ i : Fin 5, 10 < 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)) → False

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ S : Finset (Fin d → ℝ), S.card = 2*d+1 →
    ∀ k : ℕ, 3 ≤ k →
    (∀ x ∈ S, ∀ i, ∃ z : Fin (2*k+1), x i = z.val) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = 2*(k:ℝ)) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin d, ∃ j ≠ i, a j ≠ b j) →
    (∀ i : Fin d, 2*d < 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)) →
    (∀ i j : Fin d, i ≠ j → ∀ v : (Fin d → ℝ) → ℝ, ∃ x ∈ S, ∃ y ∈ S,
      |v x - v y| ≠ |x i-y i| + |x j-y j|) →
    False

/-- The sum of distances to a finite nonempty sample on a line cannot take the
same value at three distinct sample levels. The middle sample gives strict
inequality in the convex chord estimate. -/
lemma line_levels {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ)
    (h : ∀ x y, (∑ z, |v x - v z|) = ∑ z, |v y - v z|) :
    (Finset.univ.image v).card ≤ 2 := by
  classical
  let L := Finset.univ.image v
  have hn : L.Nonempty := Finset.univ_nonempty.image v
  let a := L.min' hn
  let c := L.max' hn
  by_contra! hcard
  change 2 < L.card at hcard
  have mid : ∃ b ∈ L, b ≠ a ∧ b ≠ c := by
    by_contra! hall
    have sub : L ⊆ {a,c} := by
      intro b hb
      by_cases eq : b = a
      · simp [eq]
      · simp [hall b hb eq]
    have hc := Finset.card_le_card sub
    have hp : ({a,c} : Finset ℝ).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    omega
  obtain ⟨b,hb,hba,hbc⟩ := mid
  have hab : a < b := lt_of_le_of_ne (L.min'_le _ hb) hba.symm
  have hbc' : b < c := lt_of_le_of_ne (L.le_max' _ hb) hbc
  obtain ⟨A,_,hA⟩ := Finset.mem_image.mp (L.min'_mem hn)
  obtain ⟨B,_,hB⟩ := Finset.mem_image.mp hb
  obtain ⟨C,_,hC⟩ := Finset.mem_image.mp (L.max'_mem hn)
  have chord (z : α) : (c-a)*|b-v z| ≤ (c-b)*|a-v z| + (b-a)*|c-v z| := by
    have e : (c-a)*(b-v z) = (c-b)*(a-v z) + (b-a)*(c-v z) := by ring
    calc (c-a)*|b-v z| = |(c-a)*(b-v z)| := by
           rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ c-a)]
         _ ≤ _ := by
           rw [e]
           simpa [abs_mul, abs_of_pos (sub_pos.mpr hab), abs_of_pos (sub_pos.mpr hbc')] using
             abs_add_le ((c-b)*(a-v z)) ((b-a)*(c-v z))
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun z _ => chord z)
    (Exists.intro B ⟨Finset.mem_univ _, by
      rw [hB,sub_self,abs_zero,mul_zero]
      positivity⟩)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at strict
  have ab := h A B
  have cb := h C B
  rw [hA,hB] at ab
  rw [hC,hB] at cb
  rw [ab,cb] at strict
  linarith

lemma level_fiber_sum {d : ℕ} (S : Finset (Fin d → ℝ)) (b : Fin d → ℝ)
    (c : S → ℝ) (i : Fin d) (y : S) (total : ∑ x, c x = 0)
    (fiber : ∀ t ∈ (S.image (fun x => x i)).erase (b i),
      ∑ x : S, (if x.val i = t then c x else 0) = 0) :
    ∑ x : S, c x * |x.val i - y.val i| = 0 := by
  classical
  let f (t : ℝ) := |t - y.val i|
  let L := (S.image (fun x => x i)).erase (b i)
  have expand (x : S) : f (x.val i) = f (b i) +
      ∑ t ∈ L, if x.val i = t then f t - f (b i) else 0 := by
    by_cases h : x.val i = b i
    · simp [h, L]
    · have hx : x.val i ∈ L := Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ x.property⟩
      simp [hx]
  change ∑ x : S, c x * f (x.val i) = 0
  simp_rw [expand, mul_add, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, total, zero_mul, zero_add, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  simpa only [ite_mul, zero_mul, Finset.sum_mul] using
    congrArg (fun z : ℝ => z * (f t - f (b i))) (fiber t ht)

lemma coefficient_zero {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ) (hr : 0 < r)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) (c : S → ℝ) (y : S)
    (total : ∑ x, c x = 0)
    (coord : ∀ i : Fin d, ∑ x : S, c x * |x.val i - y.val i| = 0) : c y = 0 := by
  classical
  have weighted : ∑ x : S, c x * l1dist x.val y.val = 0 := by
    simp_rw [l1dist, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => coord i
  have each (x : S) : l1dist x.val y.val = if x = y then 0 else r := by
    split_ifs with h
    · simp [h,l1dist]
    · exact he _ x.property _ y.property (fun e => h (Subtype.ext e))
  simp_rw [each, mul_ite, mul_zero] at weighted
  have eq (x : S) : (if x = y then 0 else c x * r) =
      c x * r - (if x = y then c x * r else 0) := by split <;> simp
  simp_rw [eq] at weighted
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total] at weighted
  simpa [hr.ne', mul_eq_zero] using weighted

/-- One constant and one indicator per non-base coordinate level suffice to
distinguish all the rows of a positive equilateral distance matrix. -/
lemma level_bounds {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) :
    S.card ≤ 1 + ∑ i, ((S.image (fun x => x i)).card - 1) ∧
    (S.card = 1 + ∑ i, ((S.image (fun x => x i)).card - 1) →
      ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 2) := by
  classical
  by_cases hr : 0 < r
  swap
  · have h := OMA.R_wp_kusner_conjecture_R1.card_le_one_of_nonpos S r (le_of_not_gt hr) he
    refine ⟨by omega, fun _ i => ?_⟩
    exact (Finset.card_image_le.trans h).trans (by decide)
  obtain hEmpty | ⟨b, hb⟩ := S.eq_empty_or_nonempty
  · simp [hEmpty]
  let levels (i : Fin d) := S.image (fun x => x i)
  let I := Option ((i : Fin d) × ↥((levels i).erase (b i)))
  let row (x : S) : I → ℝ := fun k => match k with
    | none => 1
    | some ⟨i,t⟩ => if x.val i = t.val then 1 else 0
  have li : LinearIndependent ℝ row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc y
    have atCol (k : I) : ∑ x, c x * row x k = 0 := by
      simpa [Finset.sum_apply] using congrFun hc k
    have total : ∑ x, c x = 0 := by simpa [row] using atCol none
    have fiber (i : Fin d) (t : ℝ) (ht : t ∈ (levels i).erase (b i)) :
        ∑ x : S, (if x.val i = t then c x else 0) = 0 := by
      simpa [row, mul_ite] using atCol (some ⟨i, ⟨t,ht⟩⟩)
    exact coefficient_zero S r hr he c y total (fun i => level_fiber_sum S b c i y total (fiber i))
  have bound := li.fintype_card_le_finrank
  have hm (i : Fin d) : b i ∈ levels i := Finset.mem_image_of_mem _ hb
  refine ⟨?_, ?_⟩
  · simpa [I, Module.finrank_pi, Fintype.card_sigma, Finset.card_erase_of_mem, hm,
      levels, Nat.add_comm] using bound
  intro sat
  have full := li.span_eq_top_of_card_eq_finrank' (by
    simpa [I, Module.finrank_pi, Fintype.card_sigma, Finset.card_erase_of_mem, hm,
      levels, Nat.add_comm] using sat)
  let f (i : Fin d) (t : ℝ) := ∑ y : S, |t - y.val i|
  have const (x : S) : ∑ i, f i (x.val i) = ∑ i, f i (b i) := by
    have same (z : S) : ∑ i, f i (z.val i) = (S.card-1 : ℕ)*r := by
      unfold f
      rw [Finset.sum_comm]
      have each (y : S) : (∑ i, |z.val i-y.val i|) = if y = z then 0 else r := by
        split_ifs with e
        · simp [e]
        · exact he _ z.property _ y.property (fun eq => e (Subtype.ext eq.symm))
      simp_rw [each]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
      simp [Finset.sum_ite, Finset.filter_true_of_mem, Finset.card_erase_of_mem]
    exact (same x).trans (same ⟨b,hb⟩).symm
  let weight (k : I) : ℝ := match k with
    | none => 0
    | some ⟨i,t⟩ => f i t.val - f i (b i)
  let form : (I → ℝ) →ₗ[ℝ] ℝ := ∑ k, weight k • LinearMap.proj k
  have van (x : S) : form (row x) = 0 := by
    change (∑ k : I, weight k • LinearMap.proj k : (I → ℝ) →ₗ[ℝ] ℝ) (row x) = 0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [weight, row, zero_add, mul_ite, mul_one, mul_zero]
    have term (i : Fin d) : (∑ j : ↥((levels i).erase (b i)),
        if x.val i = j.val then f i j.val - f i (b i) else 0) =
        f i (x.val i) - f i (b i) := by
      rw [Finset.sum_coe_sort _ (fun t : ℝ => if x.val i = t then f i t - f i (b i) else 0)]
      by_cases e : x.val i = b i
      · simp [e]
      · have hx : x.val i ∈ (levels i).erase (b i) :=
          Finset.mem_erase.mpr ⟨e, Finset.mem_image_of_mem _ x.property⟩
        simp [hx]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, const, sub_self]
  have incl : Submodule.span ℝ (Set.range row) ≤ LinearMap.ker form :=
    Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact van x)
  rw [full] at incl
  have wzero (k : I) : weight k = 0 := by
    have hv : form (Pi.single k 1) = 0 := incl (Submodule.mem_top)
    have aux : (∑ j : I, if j = k then weight j else 0) = weight k := by
      rw [Finset.sum_eq_single k] <;> simp_all
    rw [← aux]
    simpa [form, Pi.single_apply] using hv
  have fixed (x : S) (i : Fin d) : f i (x.val i) = f i (b i) := by
    by_cases e : x.val i = b i
    · rw [e]
    · exact sub_eq_zero.mp (wzero (some ⟨i, ⟨x.val i, Finset.mem_erase.mpr
        ⟨e, Finset.mem_image_of_mem _ x.property⟩⟩⟩))
  intro i
  let : Nonempty ↥S := ⟨⟨b,hb⟩⟩
  have hh := line_levels (fun x : S => x.val i) (fun x y => (fixed x i).trans (fixed y i).symm)
  have images : Finset.univ.image (fun x : S => x.val i) = S.image (fun x => x i) := by
    ext t
    simp
  rwa [images] at hh

/-- With at most two levels on each coordinate, there are at most d+1 points. -/
lemma binary_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (hb : ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 2) : S.card ≤ d+1 := by
  have h := (level_bounds S r he).1
  have h' : (∑ i : Fin d, ((S.image (fun x => x i)).card - 1)) ≤ ∑ _ : Fin d, 1 :=
    Finset.sum_le_sum fun i _ => by have := hb i; omega
  simp at h'
  omega

/-- The endpoint of the level-count bound already suffices for Kusner's inequality. -/
lemma budget_bound {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (hc : (∑ i, ((S.image (fun x => x i)).card - 1)) ≤ 2*d) : S.card ≤ 2*d := by
  obtain ⟨le, rigidity⟩ := level_bounds S r he
  by_contra! large
  have binary := rigidity (by omega)
  have := binary_bound S r he binary
  omega

/-- In positive dimension, any equilateral set with at most three levels per
coordinate has at most twice the dimension many points. -/
lemma ternary_bound {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (ht : ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 3) : S.card ≤ 2*d := by
  apply budget_bound hd S r he
  calc
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum fun i _ => by have := ht i; omega
    _ = _ := by simp [Nat.mul_comm]

/-- Each coordinate in E costs only one column if each nonempty subset of S
has a point which is extreme in every coordinate of E. The choices of minimum
and maximum may depend on both the coordinate and the subset. -/
lemma corner_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) (E : Finset (Fin d))
    (corners : ∀ T : Finset ↥S, T.Nonempty → ∃ y ∈ T, ∀ j ∈ E,
      (∀ x ∈ T, y.val j ≤ x.val j) ∨ (∀ x ∈ T, x.val j ≤ y.val j)) :
    S.card ≤ 1 + E.card + ∑ j ∈ Finset.univ \ E, ((S.image (fun x => x j)).card - 1) := by
  classical
  by_cases hr : 0 < r
  swap
  · have h := OMA.R_wp_kusner_conjecture_R1.card_le_one_of_nonpos S r (le_of_not_gt hr) he
    omega
  obtain hEmpty | ⟨b, hb⟩ := S.eq_empty_or_nonempty
  · simp [hEmpty]
  let levels (j : Fin d) := S.image (fun x => x j)
  let J := Finset.univ \ E
  let I := Option (↥E ⊕ ((j : ↥J) × ↥((levels j.val).erase (b j.val))))
  let row (x : S) : I → ℝ := fun k => match k with
    | none => 1
    | some (Sum.inl i) => x.val i.val
    | some (Sum.inr ⟨j,t⟩) => if x.val j.val = t.val then 1 else 0
  have li : LinearIndependent ℝ row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc z
    by_contra hz
    let T := Finset.univ.filter (fun x : S => c x ≠ 0)
    have hT : T.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    obtain ⟨y,hy,extreme⟩ := corners T hT
    have atCol (k : I) : ∑ x, c x * row x k = 0 := by
      simpa [Finset.sum_apply] using congrFun hc k
    have total : ∑ x, c x = 0 := by simpa [row] using atCol none
    apply (Finset.mem_filter.mp hy).2
    apply coefficient_zero S r hr he c y total
    intro j
    by_cases hj : j ∈ E
    · have moment : ∑ x, c x * x.val j = 0 := atCol (some (Sum.inl ⟨j,hj⟩))
      rcases extreme j hj with low | high
      · have signed (x : S) : c x * |x.val j - y.val j| = c x * (x.val j - y.val j) := by
          by_cases h : c x = 0
          · simp [h]
          · rw [abs_of_nonneg (sub_nonneg.mpr (low _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))]
        simp_rw [signed, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, moment]
        ring
      · have signed (x : S) : c x * |x.val j - y.val j| = c x * (y.val j - x.val j) := by
          by_cases h : c x = 0
          · simp [h]
          · rw [abs_of_nonpos (sub_nonpos.mpr (high _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))]
            ring
        simp_rw [signed, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, moment]
        ring
    · apply level_fiber_sum S b c j y total
      intro t ht
      have hj' : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
      simpa [row, mul_ite] using atCol (some (Sum.inr ⟨⟨j,hj'⟩,⟨t,ht⟩⟩))
  have bound := li.fintype_card_le_finrank
  have hm (j : Fin d) : b j ∈ levels j := Finset.mem_image_of_mem _ hb
  simp only [I, Module.finrank_pi, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe,
    Finset.card_erase_of_mem (hm _)] at bound
  rw [Finset.sum_coe_sort J (fun j => (levels j).card - 1)] at bound
  change S.card ≤ 1 + E.card + ∑ j ∈ J, ((levels j).card - 1)
  omega

/-- Up to |E|-1 exceptional points may be discarded if the remaining sample
has a common coordinate extreme in E on every nonempty subset, and every
coordinate outside E is at most ternary on that sample. -/
lemma corner_after_deletions {d : ℕ} (S T : Finset (Fin d → ℝ)) (hTS : T ⊆ S)
    (r : ℝ) (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (E : Finset (Fin d)) (hdel : (S \ T).card < E.card)
    (ht : ∀ j ∉ E, (T.image (fun x => x j)).card ≤ 3)
    (corners : ∀ U : Finset ↥T, U.Nonempty → ∃ y ∈ U, ∀ j ∈ E,
      (∀ x ∈ U, y.val j ≤ x.val j) ∨ (∀ x ∈ U, x.val j ≤ y.val j)) :
    S.card ≤ 2*d := by
  classical
  have bound := corner_bound T r (fun x hx y hy => he x (hTS hx) y (hTS hy)) E corners
  have hsum : (∑ j ∈ Finset.univ \ E, ((T.image (fun x => x j)).card - 1)) ≤
      ∑ _j ∈ Finset.univ \ E, 2 := Finset.sum_le_sum fun j hj => by
    have := ht j (Finset.mem_sdiff.mp hj).2
    omega
  have card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  have dels := Finset.card_sdiff_add_card_eq_card hTS
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  simp only [Finset.card_univ,Fintype.card_fin] at card
  omega

/-- A single arbitrary coordinate costs only one linear column: in a nonzero
dependence choose a point of its support minimal on that coordinate. -/
lemma omit_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) (i : Fin d) :
    S.card ≤ 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1) := by
  classical
  have h := corner_bound S r he {i} (by
    intro T hT
    obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun x => x.val i) hT
    refine ⟨y,hy,?_⟩
    intro j hj
    have eq := Finset.mem_singleton.mp hj
    subst j
    exact Or.inl hmin)
  simpa [Finset.sdiff_singleton_eq_erase] using h

lemma one_multilevel_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) (i : Fin d)
    (ht : ∀ j ≠ i, (S.image (fun x => x j)).card ≤ 3) : S.card ≤ 2*d := by
  have h := omit_bound S r he i
  have m : (∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)) ≤
      ∑ _j ∈ Finset.univ.erase i, 2 := Finset.sum_le_sum fun j hj => by
    have := ht j (Finset.ne_of_mem_erase hj)
    omega
  simp [Finset.card_erase_of_mem] at m
  have := i.isLt
  omega

lemma split_dist {n : ℕ} (i : Fin (n+1)) (x y : Fin (n+1) → ℝ) :
    l1dist x y = |x i - y i| + l1dist (i.removeNth x) (i.removeNth y) := by
  exact Fin.sum_univ_succAbove _ i

lemma axis_step {n : ℕ} (S : Finset (Fin (n+1) → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (a b : Fin (n+1) → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (i : Fin (n+1)) (haxis : ∀ j, j ≠ i → a j = b j)
    (ih : ∀ T : Finset (Fin n → ℝ),
      (∃ s : ℝ, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = s) → T.card ≤ 2*n) :
    S.card ≤ 2*(n+1) := by
  classical
  have hi : a i ≠ b i := fun h => hne (funext fun j =>
    if hj : j = i then hj ▸ h else haxis j hj)
  have hp : i.removeNth a = i.removeNth b :=
    funext fun j => haxis _ (Fin.succAbove_ne i j)
  let T := (S.erase a).erase b
  have mid (x) (hx : x ∈ T) : 2 * x i = a i + b i := by
    obtain ⟨hxb, hxa, hxS⟩ := Finset.mem_erase.mp hx |>.imp_right Finset.mem_erase.mp
    have A := he x hxS a ha hxa
    have B := he x hxS b hb hxb
    rw [split_dist i x a, hp] at A
    rw [split_dist i x b] at B
    have e : |x i - a i| = |x i - b i| := by linarith
    rcases abs_eq_abs.mp e with h | h
    · exact (hi (by linarith)).elim
    · linarith
  have inj : Set.InjOn (fun x : Fin (n+1) → ℝ => i.removeNth x) (T : Set (Fin (n+1) → ℝ)) := by
    intro x hx y hy h
    funext j
    by_cases hj : j = i
    · subst j
      linarith [mid x hx, mid y hy]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun h k
  have bound := ih (T.image (fun x : Fin (n+1) → ℝ => i.removeNth x)) (by
    refine ⟨r, ?_⟩
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have incl : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have h := he x (incl hx) y (incl hy) (fun h => huv (congrArg _ h))
    have eqi : x i = y i := by linarith [mid x hx, mid y hy]
    simpa [split_dist i x y, eqi] using h)
  rw [Finset.card_image_of_injOn inj] at bound
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  dsimp [T] at bound
  rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha] at bound
  omega

/-- In two coordinates with consistent order (possibly after reversing one),
the sum of their distances is the absolute difference of a single coordinate.
Dropping the redundant coordinate gives an isometric copy in dimension n. -/
lemma contract_image {n : ℕ} (S : Finset (Fin (n+1) → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (i j : Fin (n+1)) (hij : i ≠ j) (v : (Fin (n+1) → ℝ) → ℝ)
    (hv : ∀ x ∈ S, ∀ y ∈ S, |v x - v y| = |x i-y i| + |x j-y j|)
    : ∃ U : Finset (Fin n → ℝ), U.card = S.card ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → l1dist x y = r) ∧
      ((∀ x ∈ S, ∀ k, ∃ z : ℤ, x k = z) → (∀ x ∈ S, ∃ z : ℤ, v x = z) →
        ∀ x ∈ U, ∀ k, ∃ z : ℤ, x k = z) := by
  classical
  let lift (x : Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
    if k = i then 0 else if k = j then v x else x k
  let f (x : Fin (n+1) → ℝ) := i.removeNth (lift x)
  have iso (x) (hx : x ∈ S) (y) (hy : y ∈ S) : l1dist (f x) (f y) = l1dist x y := by
    have h := split_dist i (lift x) (lift y)
    have lift_eq : l1dist (lift x) (lift y) = l1dist x y := by
      let U := (Finset.univ.erase i).erase j
      have sum_eq : ∑ k ∈ U, |lift x k - lift y k| = ∑ k ∈ U, |x k-y k| := by
        apply Finset.sum_congr rfl
        intro k hk
        have ha := Finset.mem_erase.mp hk
        have hb := Finset.mem_erase.mp ha.2
        simp [lift, ha.1, hb.1]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      unfold l1dist
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ (fun k => |x k-y k|) (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ hj,
          ← Finset.sum_erase_add _ (fun k => |x k-y k|) hj]
      change (∑ k ∈ U, _) + _ + _ = (∑ k ∈ U, _) + _ + _
      rw [sum_eq]
      simp [lift,hij.symm,hv x hx y hy]
      ring
    simpa [f, lift] using h.symm.trans lift_eq
  have inj : Set.InjOn f (S : Set _) := by
    intro x hx y hy eq
    by_contra ne
    have pos := OMA.R_wp_kusner_conjecture_R1.l1dist_pos ne
    have hz := iso x hx y hy
    rw [eq] at hz
    simp [l1dist] at hz
    change 0 < ∑ i, |x i - y i| at pos
    linarith
  refine ⟨S.image f, Finset.card_image_of_injOn inj, ?_, ?_⟩
  · intro u hu w hw huw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact (iso x hx y hy).trans (he x hx y hy (fun h => huw (congrArg f h)))
  · intro lat latv u hu k
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    change ∃ z : ℤ, lift x (i.succAbove k) = z
    by_cases h : i.succAbove k = j
    · simpa [lift,Fin.succAbove_ne i k,h,hij.symm] using latv x hx
    · simpa [lift,Fin.succAbove_ne i k,h] using lat x hx (i.succAbove k)

lemma contract_step {n : ℕ} (S : Finset (Fin (n+1) → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (i j : Fin (n+1)) (hij : i ≠ j) (v : (Fin (n+1) → ℝ) → ℝ)
    (hv : ∀ x ∈ S, ∀ y ∈ S, |v x - v y| = |x i-y i| + |x j-y j|)
    (ih : ∀ T : Finset (Fin n → ℝ),
      (∃ s : ℝ, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = s) → T.card ≤ 2*n) :
    S.card ≤ 2*n := by
  obtain ⟨U,size,eqU,_⟩ := contract_image S r he i j hij v hv
  exact size ▸ ih U ⟨r,eqU⟩

lemma oriented_dist (a b x y : ℝ) :
    |(if a ≤ b then x-a else a-x) - (if a ≤ b then y-a else a-y)| = |x-y| := by
  split
  · rw [sub_sub_sub_cancel_right]
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]

lemma oriented_start (a b : ℝ) : (if a ≤ b then a-a else a-a) = 0 := by simp
lemma oriented_end (a b : ℝ) : (if a ≤ b then b-a else a-b) = |a-b| := by
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]

/-- When the horizontal side A is longer than the vertical side B, every
point on the bisector lies strictly between the horizontal endpoints. -/
lemma bisect_inside {A B x t : ℝ} (hB : 0 ≤ B) (hAB : B < A)
    (e : |x| + |t| = |x-A| + |t-B|) : 0 < x ∧ x < A := by
  have h1 : |t| ≤ |t-B| + B := by
    simpa [abs_of_nonneg hB] using abs_sub_le t B 0
  have h2 : |t-B| ≤ |t| + B := by
    simpa [abs_of_nonneg hB] using abs_sub_le t 0 B
  constructor
  · by_contra! h
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith : x-A ≤ 0)] at e
    linarith
  · by_contra! h
    rw [abs_of_nonneg (by linarith : 0 ≤ x),abs_of_nonneg (by linarith : 0 ≤ x-A)] at e
    linarith

lemma bisect_mono {B t u : ℝ} (hB : 0 ≤ B) (htu : t ≤ u) :
    |t| - |t-B| ≤ |u| - |u-B| := by
  rcases abs_cases t with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases abs_cases u with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases abs_cases (t-B) with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases abs_cases (u-B) with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

lemma bisect_distance {A B x t y u : ℝ} (hB : 0 ≤ B) (hAB : B < A)
    (ex : |x| + |t| = |x-A| + |t-B|) (ey : |y| + |u| = |y-A| + |u-B|) :
    |(x-t)-(y-u)| = |x-y| + |t-u| := by
  obtain ⟨hx,hx'⟩ := bisect_inside hB hAB ex
  obtain ⟨hy,hy'⟩ := bisect_inside hB hAB ey
  rw [abs_of_pos hx,abs_of_neg (sub_neg.mpr hx')] at ex
  rw [abs_of_pos hy,abs_of_neg (sub_neg.mpr hy')] at ey
  rcases le_total t u with h | h
  · have h' := bisect_mono hB h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (show 0 ≤ x-y by linarith),
      abs_of_nonneg (show 0 ≤ (x-t)-(y-u) by linarith)]
    ring
  · have h' := bisect_mono hB h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (show x-y ≤ 0 by linarith),
      abs_of_nonpos (show (x-t)-(y-u) ≤ 0 by linarith)]
    ring

/-- Remove the endpoints of a two-coordinate edge with unequal side lengths,
and embed the remaining equilateral set isometrically in dimension n. -/
lemma unequal_edge_lattice {n : ℕ} (S : Finset (Fin (n+1) → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (a b : Fin (n+1) → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (i j : Fin (n+1)) (hij : i ≠ j) (long : |a j-b j| < |a i-b i|)
    (rest : ∀ k, k ≠ i → k ≠ j → a k = b k)
    (lat : ∀ x ∈ S, ∀ k, ∃ z : ℤ, x k = z) :
    ∃ U : Finset (Fin n → ℝ), U.card = S.card-2 ∧
      (∀ x ∈ U, ∀ k, ∃ z : ℤ, x k = z) ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → l1dist x y = r := by
  classical
  let T := (S.erase a).erase b
  let X (x : Fin (n+1) → ℝ) := if a i ≤ b i then x i-a i else a i-x i
  let Y (x : Fin (n+1) → ℝ) := if a j ≤ b j then x j-a j else a j-x j
  have bis (x) (hx : x ∈ T) :
      |X x| + |Y x| = |X x - (|a i-b i|)| + |Y x - (|a j-b j|)| := by
    obtain ⟨hxb,hxa,hxs⟩ := Finset.mem_erase.mp hx |>.imp_right Finset.mem_erase.mp
    have eq := (he x hxs a ha hxa).trans (he x hxs b hb hxb).symm
    let U := (Finset.univ.erase i).erase j
    have sumEq : ∑ k ∈ U, |x k-a k| = ∑ k ∈ U, |x k-b k| := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_erase.mp hk
      rw [rest k (Finset.mem_erase.mp h.2).1 h.1]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
    unfold l1dist at eq
    rw [← Finset.sum_erase_add _ (fun k => |x k-a k|) (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun k => |x k-b k|) (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun k => |x k-a k|) hj,
        ← Finset.sum_erase_add _ (fun k => |x k-b k|) hj] at eq
    change (∑ k ∈ U, _) + _ + _ = (∑ k ∈ U, _) + _ + _ at eq
    rw [sumEq] at eq
    have xa := oriented_dist (a i) (b i) (x i) (a i)
    have xb := oriented_dist (a i) (b i) (x i) (b i)
    have ya := oriented_dist (a j) (b j) (x j) (a j)
    have yb := oriented_dist (a j) (b j) (x j) (b j)
    rw [oriented_start,sub_zero] at xa ya
    rw [oriented_end] at xb yb
    dsimp [X,Y]
    linarith
  have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨U,sz,ed,ilat⟩ := contract_image T r (fun x hx y hy => he x (sub hx) y (sub hy)) i j hij
    (fun x => X x-Y x) (by
      intro x hx y hy
      exact (bisect_distance (abs_nonneg _) long (bis x hx) (bis y hy)).trans
        (congrArg₂ (· + ·) (oriented_dist _ _ _ _) (oriented_dist _ _ _ _)))
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  refine ⟨U,?_,ilat (fun x hx => lat x (sub hx)) ?_,ed⟩
  · dsimp [T] at sz
    rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha] at sz
    omega
  · intro x hx
    obtain ⟨u,hu⟩ := lat x (sub hx) i
    obtain ⟨v,hv⟩ := lat x (sub hx) j
    obtain ⟨p,hp⟩ := lat a ha i
    obtain ⟨q,hq⟩ := lat a ha j
    unfold X Y
    split_ifs <;> rw [hu,hv,hp,hq]
    all_goals simp only [← Int.cast_sub]; exact ⟨_,rfl⟩

lemma four_lattice_bound {d : ℕ} (hd : 1 ≤ d) :
    ∀ S : Finset (Fin d → ℝ), (∀ x ∈ S, ∀ i, ∃ z : ℤ, x i = z) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = 4) → S.card ≤ 2*d := by
  classical
  induction d, hd using Nat.le_induction with
  | base =>
    intro S _ he
    exact OMA.R_wp_kusner_conjecture_R1.kusner_one S ⟨4,he⟩
  | succ n hn ih =>
    intro S lat he
    by_cases wide : ∃ a ∈ S, ∃ b ∈ S, ∃ i, 3 ≤ |a i-b i|
    · obtain ⟨a,ha,b,hb,i,hi⟩ := wide
      have ne : a ≠ b := by rintro rfl; norm_num at hi
      let D (k : Fin (n+1)) := |a k-b k|
      let J := Finset.univ.erase i
      have hJ : J.Nonempty := by
        apply Finset.card_pos.mp
        simp [J,Finset.card_erase_of_mem]; omega
      obtain ⟨j,hj,hmax⟩ := J.exists_max_image D hJ
      have sum : (∑ k ∈ J, D k) + D i = 4 := by
        exact (Finset.sum_erase_add _ D (Finset.mem_univ i)).trans (he a ha b hb ne)
      have hDj : D j ≤ ∑ k ∈ J, D k := Finset.single_le_sum (f := D) (fun _ _ => abs_nonneg _) hj
      change 3 ≤ D i at hi
      have long : D j < D i := by linarith
      have rest (k : Fin (n+1)) (hki : k ≠ i) (hkj : k ≠ j) : a k = b k := by
        by_contra hne
        obtain ⟨u,hu⟩ := lat a ha k
        obtain ⟨v,hv⟩ := lat b hb k
        have diff : u ≠ v := by intro h; apply hne; rw [hu,hv,h]
        have hone : 1 ≤ D k := by
          change 1 ≤ |a k-b k|
          rw [hu,hv]
          exact_mod_cast (show (1:ℤ) ≤ |u-v| by rcases abs_cases (u-v) with h|h <;> omega)
        have hk : k ∈ J := Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩
        have hk' : k ∈ J.erase j := Finset.mem_erase.mpr ⟨hkj,hk⟩
        have hle := Finset.single_le_sum (f := D) (fun _ _ => abs_nonneg _) hk'
        have hsplit := Finset.sum_erase_add J D hj
        have hm := hmax k hk
        linarith
      obtain ⟨T,sz,latT,eqT⟩ := unequal_edge_lattice S 4 he a b ha hb ne i j
        (Finset.ne_of_mem_erase hj).symm long rest lat
      have := ih T latT eqT
      omega
    · push Not at wide
      apply ternary_bound (by omega) S 4 he
      intro i
      obtain empty | nonempty := S.eq_empty_or_nonempty
      · simp [empty]
      obtain ⟨a,ha,low⟩ := S.exists_min_image (fun x => x i) nonempty
      obtain ⟨u,hu⟩ := lat a ha i
      let candidates := Finset.univ.image (fun z : Fin 3 => (u : ℝ) + z.val)
      have sub : S.image (fun x => x i) ⊆ candidates := by
        intro t ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨v,hv⟩ := lat x hx i
        have hl := low x hx
        have w := wide x hx a ha i
        rw [abs_of_nonneg (sub_nonneg.mpr hl),hv,hu] at w
        rw [hu,hv] at hl
        have h0 : u ≤ v := by exact_mod_cast hl
        have h3 : v-u < 3 := by exact_mod_cast w
        refine Finset.mem_image.mpr ⟨⟨(v-u).toNat,by omega⟩,Finset.mem_univ _,?_⟩
        rw [hv]
        change (u : ℝ) + ((v-u).toNat : ℝ) = (v : ℝ)
        exact_mod_cast (show u + ((v-u).toNat : ℤ) = v by omega)
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

/-- A rational-valued additive map can be positive on any prescribed finite set
of positive reals. In Hamel coordinates the constraints are strict and open. -/
lemma rational_positive (P : Finset ℝ) (hp : ∀ x ∈ P, 0 < x) :
    ∃ F : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ P, 0 < F x := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let K := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let eval (v : K → ℝ) (x : ℝ) := B.constr ℚ v x
  have cont (x : ℝ) : Continuous (fun v => eval v x) := by
    simp only [eval, Module.Basis.constr_apply, Finsupp.sum]
    fun_prop
  let U : Set (K → ℝ) := ⋂ x ∈ P, {v | 0 < eval v x}
  have ho : IsOpen U := isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (cont x)
  have id : B.constr ℚ (fun i => B i) = LinearMap.id := by
    apply B.ext
    simp
  have hn : U.Nonempty := by
    refine ⟨fun i => B i, ?_⟩
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro x hx
    change 0 < B.constr ℚ (fun i => B i) x
    rw [id]
    exact hp x hx
  have hd : DenseRange (Pi.map (fun _ : K => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w,hw⟩ := hd.exists_mem_open ho hn
  refine ⟨B.constr ℚ w, ?_⟩
  simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hw
  intro x hx
  have h := hw x hx
  change 0 < B.constr ℚ (fun i => (w i : ℝ)) x at h
  rw [Module.Basis.constr_apply, Finsupp.sum] at h ⊢
  simp only [Rat.smul_def, smul_eq_mul] at h ⊢
  exact_mod_cast h
/-- For a finite equilateral family, preserve the signs of all coordinate
differences under a rational-valued additive map and clear the denominators.
All transformed distances agree and distinct points remain distinct. -/
lemma lattice_copy {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ) (hr : 0 < r)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) :
    ∃ T : Finset (Fin d → ℝ), T.card = S.card ∧
      (∀ x ∈ T, ∀ i, ∃ z : ℤ, x i = z) ∧
      ∃ s : ℝ, 0 < s ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = s := by
  classical
  let gap (p : S × S × Fin d) := |p.1.val p.2.2 - p.2.1.val p.2.2|
  let P := insert r ((Finset.univ.image gap).filter (0 < ·))
  obtain ⟨F,hF⟩ := rational_positive P (by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | hm
    · simpa [eq] using hr
    · exact (Finset.mem_filter.mp hm).2)
  have Fr := hF r (Finset.mem_insert_self _ _)
  have keep (x y : S) (i : Fin d) : F |x.val i - y.val i| = |F (x.val i) - F (y.val i)| := by
    have good (u v : S) (h : v.val i < u.val i) : 0 < F (u.val i - v.val i) := by
      have eq : gap (u,v,i) = u.val i - v.val i := abs_of_pos (sub_pos.mpr h)
      apply hF
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_,sub_pos.mpr h⟩)
      exact Finset.mem_image.mpr ⟨(u,v,i),Finset.mem_univ _,eq⟩
    rcases lt_trichotomy (x.val i) (y.val i) with h | h | h
    · have hp := good y x h
      rw [map_sub] at hp
      rw [abs_of_neg (sub_neg.mpr h),map_neg,map_sub,abs_of_neg (by linarith)]
    · simp [h]
    · have hp := good x y h
      rw [map_sub] at hp
      rw [abs_of_pos (sub_pos.mpr h),map_sub,abs_of_pos hp]
  let D := ∏ p : S × Fin d, (F (p.1.val p.2)).den
  have pos : 0 < D := Finset.prod_pos fun p _ => Rat.den_pos _
  let f (x : Fin d → ℝ) (i : Fin d) : ℝ := (D : ℝ) * (F (x i) : ℝ)
  have lattice (x : S) (i : Fin d) : ∃ z : ℤ, f x.val i = z := by
    let q := F (x.val i)
    have hd : q.den ∣ D := Finset.dvd_prod_of_mem (fun p : S × Fin d => (F (p.1.val p.2)).den)
      (Finset.mem_univ (x,i))
    obtain ⟨k,hk⟩ := hd
    have eq : (D : ℚ)*q = (k : ℚ)*(q.num : ℚ) := by
      rw [hk, Nat.cast_mul]
      calc (q.den : ℚ) * (k : ℚ) * q = (k : ℚ) * ((q.den : ℚ)*q) := by ring
           _ = _ := by rw [Rat.den_mul_eq_num]
    refine ⟨(k : ℤ)*q.num, ?_⟩
    change (D : ℝ)*(q : ℝ) = _
    push_cast
    exact_mod_cast eq
  have distEq (x y : S) : l1dist (f x.val) (f y.val) = (D : ℝ) * (F (l1dist x.val y.val) : ℝ) := by
    unfold l1dist
    rw [map_sum, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [keep, Rat.cast_abs, Rat.cast_sub]
    change |(D : ℝ)*_-(D : ℝ)*_| = _
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg D)]
  have spos : 0 < (D : ℝ)*(F r : ℝ) := mul_pos (by exact_mod_cast pos) (by exact_mod_cast Fr)
  have inj : Set.InjOn f (S : Set _) := by
    intro x hx y hy eq
    by_contra ne
    have hd := distEq ⟨x,hx⟩ ⟨y,hy⟩
    change l1dist (f x) (f y) = (D : ℝ)*(F (l1dist x y) : ℝ) at hd
    rw [eq,he x hx y hy ne] at hd
    simp [l1dist] at hd
    exact hd.elim (Nat.ne_of_gt pos) (ne_of_gt Fr)
  refine ⟨S.image f,Finset.card_image_of_injOn inj,?_,(D : ℝ)*(F r : ℝ),spos,?_⟩
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact lattice ⟨y,hy⟩ i
  · intro u hu v hv hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have eq := distEq ⟨x,hx⟩ ⟨y,hy⟩
    change l1dist (f x) (f y) = (D : ℝ)*(F (l1dist x y) : ℝ) at eq
    rwa [he x hx y hy (fun en => hne (congrArg f en))] at eq

/-- The triangle excess on an integer line is an even integer. -/
lemma integer_excess (a b c : ℤ) : ∃ k : ℤ, |a-b| + |b-c| - |a-c| = 2*k := by
  refine ⟨(|a-b| + |b-c| - |a-c|)/2, ?_⟩
  rcases abs_cases (a-b) with ⟨h,_⟩ | ⟨h,_⟩ <;>
    rcases abs_cases (b-c) with ⟨h',_⟩ | ⟨h',_⟩ <;>
    rcases abs_cases (a-c) with ⟨h'',_⟩ | ⟨h'',_⟩ <;> omega

/-- Translate coordinate minima to zero. Three equilateral lattice points
force the common distance to be even by summing their coordinate excesses. -/
lemma grid_copy {d : ℕ} (S : Finset (Fin d → ℝ)) (hsize : 2 < S.card)
    (lat : ∀ x ∈ S, ∀ i, ∃ z : ℤ, x i = z)
    (r : ℝ) (hr : 0 < r) (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) :
    ∃ (k : ℕ) (T : Finset (Fin d → ℝ)), 0 < k ∧ T.card = S.card ∧
      (∀ x ∈ T, ∀ i, ∃ z : Fin (2*k+1), x i = z.val) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = 2*(k:ℝ) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hsize
  choose va hva using lat a ha
  choose vb hvb using lat b hb
  choose vc hvc using lat c hc
  choose w hw using fun i : Fin d => integer_excess (va i) (vb i) (vc i)
  have step (i : Fin d) : |a i-b i| + |b i-c i| - |a i-c i| = 2*(w i : ℝ) := by
    rw [hva,hvb,hvc]
    exact_mod_cast hw i
  have eq : r = 2 * ((∑ i, w i : ℤ) : ℝ) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
    change l1dist a b + l1dist b c - l1dist a c = _ at h
    rw [he _ ha _ hb hab,he _ hb _ hc hbc,he _ ha _ hc hac] at h
    push_cast
    linarith
  let k := (∑ i, w i).toNat
  have hpos : 0 < (∑ i, w i : ℤ) := by exact_mod_cast (show 0 < ((∑ i, w i : ℤ) : ℝ) by linarith)
  have hk : (k : ℤ) = ∑ i, w i := Int.toNat_of_nonneg hpos.le
  have hkR : (k : ℝ) = ((∑ i, w i : ℤ) : ℝ) := by exact_mod_cast hk
  have hkdist : r = 2*(k:ℝ) := eq.trans (by rw [hkR])
  choose low hlow hmin using fun i : Fin d => S.exists_min_image (fun x => x i) ⟨a,ha⟩
  let f (x : Fin d → ℝ) (i : Fin d) := x i - low i i
  have inj : Function.Injective f := by
    intro x y e
    funext i
    exact sub_left_inj.mp (congrFun e i)
  refine ⟨k,S.image f,(by omega),Finset.card_image_of_injective _ inj,?_,?_⟩
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv⟩ := lat y hy i
    obtain ⟨u,hu⟩ := lat _ (hlow i) i
    have le := hmin i y hy
    have dist_le : l1dist y (low i) ≤ r := by
      by_cases e : y = low i
      · simpa [e,l1dist] using hr.le
      · exact (he y hy _ (hlow i) e).le
    have single : |y i - low i i| ≤ l1dist y (low i) := Finset.single_le_sum
      (f := fun j => |y j-low i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have upper := single.trans dist_le
    rw [abs_of_nonneg (sub_nonneg.mpr le),hv,hu,hkdist] at upper
    rw [hv,hu] at le
    have h0 : u ≤ v := by exact_mod_cast le
    have h2 : v-u ≤ 2*(k:ℤ) := by exact_mod_cast upper
    refine ⟨⟨(v-u).toNat,by omega⟩,?_⟩
    change y i - low i i = _
    rw [hv,hu]
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr h0)).symm
  · intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have e := he x hx y hy (fun h => ne (congrArg f h))
    simpa [l1dist,f,sub_sub_sub_cancel_right] using e.trans hkdist

/-- It is enough to exclude lattice witnesses of exactly N+1 points. -/
lemma lattice_test {d N : ℕ} (hd : 1 ≤ d) (hN : 2*d ≤ N)
    (test : ∀ S : Finset (Fin d → ℝ), S.card = N+1 →
      ∀ k : ℕ, 3 ≤ k →
      (∀ x ∈ S, ∀ i, ∃ z : Fin (2*k+1), x i = z.val) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = 2*(k:ℝ)) → S.card ≤ N) :
    ∀ S : Finset (Fin d → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
      S.card ≤ N := by
  classical
  rintro S ⟨r,he⟩
  by_contra! large
  obtain ⟨T,sub,hT⟩ := Finset.exists_subset_card_eq (show N+1 ≤ S.card by omega)
  have eqT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = r := fun x hx y hy => he x (sub hx) y (sub hy)
  have pos : 0 < r := by
    by_contra hr
    have := OMA.R_wp_kusner_conjecture_R1.card_le_one_of_nonpos T r (le_of_not_gt hr) eqT
    omega
  obtain ⟨U,hcard,lat,s,hpos,hs⟩ := lattice_copy T r pos eqT
  obtain ⟨k,V,hk,hV,grid,eqV⟩ := grid_copy U (by omega) lat s hpos hs
  by_cases k3 : 3 ≤ k
  · have := test V (hV.trans (hcard.trans hT)) k k3 grid eqV
    omega
  · by_cases k2 : k = 2
    · subst k
      have latV (x) (hx : x ∈ V) (i : Fin d) : ∃ z : ℤ, x i = z := by
        obtain ⟨z,hz⟩ := grid x hx i
        exact ⟨(z.val : ℤ),by simpa using hz⟩
      have h4 := four_lattice_bound hd V latV (by norm_num at eqV; exact eqV)
      omega
    have k1 : k = 1 := by omega
    subst k
    have hthree (i : Fin d) : (V.image (fun x => x i)).card ≤ 3 := by
      let vals := Finset.univ.image (fun z : Fin 3 => (z.val : ℝ))
      have sub : V.image (fun x => x i) ⊆ vals := by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨z,hz⟩ := grid x hx i
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _,hz.symm⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
    have := ternary_bound hd V _ eqV hthree
    omega

theorem main : H1 → H2 → OMA.R_wp_kusner_conjecture_R1.H3 := by
  classical
  intro base generic d hd
  induction d, hd using Nat.le_induction with
  | base =>
    apply lattice_test (by decide) (by decide)
    intro S size k hk grid he
    have hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r := ⟨_,he⟩
    by_cases high : ∀ i : Fin 5, 10 < 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)
    · exact (base S size k hk grid he high).elim
    · obtain ⟨r, he⟩ := hS
      push Not at high
      obtain ⟨i,hi⟩ := high
      exact (omit_bound S r he i).trans hi
  | succ n hn ih =>
    apply lattice_test (by omega) (by omega)
    intro S size k hk grid he
    have hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r := ⟨_,he⟩
    by_cases hg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin (n+1), ∃ j ≠ i, a j ≠ b j
    · by_cases hcut : ∀ i : Fin (n+1), 2*(n+1) < 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)
      · by_cases hpair : ∀ i j : Fin (n+1), i ≠ j → ∀ v : (Fin (n+1) → ℝ) → ℝ,
          ∃ x ∈ S, ∃ y ∈ S, |v x - v y| ≠ |x i-y i| + |x j-y j|
        · exact (generic _ (by omega) S size k hk grid he hg hcut hpair).elim
        · push Not at hpair
          obtain ⟨i,j,hij,v,hv⟩ := hpair
          obtain ⟨r,he⟩ := hS
          have := contract_step S r he i j hij v hv ih
          omega
      · obtain ⟨r, he⟩ := hS
        push Not at hcut
        obtain ⟨i,hi⟩ := hcut
        exact (omit_bound S r he i).trans hi
    · push Not at hg
      obtain ⟨a, ha, b, hb, hne, i, haxis⟩ := hg
      obtain ⟨r, he⟩ := hS
      exact axis_step S r he a b ha hb hne i haxis ih

end OMA.R_wp_kusner_conjecture_R1_H3_R2
