import OMAReductions.R_mo_506044_R2

/-!
# McKay's problem on the smaller of two complementary slices

The incidence vector of the k-sets avoiding a given pair is itself a
pair-score vector. Superposition transports every competing signed weighting
to the complementary slice. A single exceptional pair (or fewer vertices at
the boundary) supplies an explicit normalized two-class optimizer there.

The first step asks for a quartic inequality in the single-edge region.
The second isolates finite cases with a distinguished triple. The last two
steps require a bound only at normalized stationary scores on the smaller
slice. The variational reduction below handles arbitrary real weights,
including a possible kernel of the score map.
-/

open Finset
open OMA.S_mo_506044
namespace OMA.R_mo_506044_R2_H1_R1

lemma avoid_score {v k : ℕ} {A T : Finset (Fin v)} (ha : A.card ≤ 2) (ht : T.card = k)
    (hk : 2 ≤ k) :
    (∑ f ∈ T.powersetCard 2, twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f) =
      if A ⊆ Tᶜ then (k.choose 2:ℝ) else 0 := by
  classical
  have count (X : Finset (Fin v)) :
      (∑ f ∈ X.powersetCard 2, if f ⊆ A then (1:ℝ) else 0) =
        ((A ∩ X).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((X.powersetCard 2).filter (· ⊆ A)) = (A ∩ X).powersetCard 2 by
      ext f; simp [subset_inter_iff]; tauto, card_powersetCard]
  have inc (f : Finset (Fin v)) :
      (∑ i ∈ A, if ({i} : Finset _) ⊆ f then (1:ℝ) else 0) = ((A ∩ f).card:ℝ) := by
    simp
  have lin : (∑ f ∈ T.powersetCard 2, ((A ∩ f).card:ℝ)) =
      ((A ∩ T).card:ℝ) * (k-1:ℝ) := by
    simp_rw [← inc]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : ({i} : Finset _) ⊆ T
    · rw [sum_boole, card_filter_powersetCard_subset _ _ _ hi (by simp), ht, if_pos hi]
      simp [Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [if_neg hi, zero_mul]
      exact sum_eq_zero fun f hf => if_neg (fun h => hi (h.trans (mem_powersetCard.mp hf).1))
  have one (f : Finset (Fin v)) (hf : f ∈ T.powersetCard 2) :
      twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f =
      1 - (k:ℝ)/2 * ((A ∩ f).card:ℝ) + (k.choose 2:ℝ) * (if f ⊆ A then 1 else 0) := by
    have fc := (mem_powersetCard.mp hf).2
    have df : Disjoint f Aᶜ ↔ f ⊆ A := by rw [← subset_compl_iff_disjoint_right, compl_compl]
    have zf : f ⊆ Aᶜ ↔ (A ∩ f).card = 0 := by
      rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty, card_eq_zero]
    unfold twoClass
    simp only [zf, df]
    by_cases h : f ⊆ A
    · rw [inter_eq_right.mpr h, fc]; simp only [if_pos h]
      norm_num
    · have hl := card_le_card (inter_subset_right : A ∩ f ⊆ f)
      have ne : (A ∩ f).card ≠ 2 := fun he => h (by
        have eq := eq_of_subset_of_card_le (inter_subset_right : A ∩ f ⊆ f) (by omega)
        rw [← eq]; exact inter_subset_left)
      simp only [if_neg h]
      have : (A ∩ f).card = 0 ∨ (A ∩ f).card = 1 := by omega
      rcases this with h0|h1 <;> simp [*]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, lin, ← mul_sum, count,
    sum_const, card_powersetCard, ht, nsmul_eq_mul, mul_one]
  have hl := (card_le_card (inter_subset_left : A ∩ T ⊆ A)).trans ha
  simp only [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  interval_cases h : (A ∩ T).card <;> norm_num [Nat.cast_choose_two] <;> ring

lemma complement_bound {v k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hv : k ≤ v)
    (small : c ∈ admissible v k) : c ∈ admissible v (v-k) := by
  classical
  intro w
  let M : ℝ := k.choose 2
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos hk
  let E := (univ : Finset (Fin v)).powersetCard 2
  let u := fun f => ∑ e ∈ E, w e * twoClass eᶜ (1-(k:ℝ)/2) (1-k+M) f
  have lift (j : ℕ) : moment k j u = M^j * moment (v-k) j w := by
    unfold moment
    rw [mul_sum]
    refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp) ?_
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2]
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2, Nat.sub_sub_self hv]
    intro t ht
    rw [← mul_pow]
    congr 1
    dsimp [u]
    rw [sum_comm]
    have sub : (E.filter (· ⊆ tᶜ)) = tᶜ.powersetCard 2 := by
      ext e; simp [E, and_comm]
    calc
      _ = ∑ e ∈ E, if e ⊆ tᶜ then M * w e else 0 := by
        refine sum_congr rfl fun e he => ?_
        rw [← mul_sum, avoid_score (mem_powersetCard.mp he).2.le (mem_powersetCard.mp ht).2 hk]
        split <;> simp [M,mul_comm]
      _ = _ := by rw [← sum_filter, sub, mul_sum]
  have bound := small u
  rw [lift 2, lift 4] at bound
  apply le_of_mul_le_mul_left _ (show 0 < M^4 by positivity)
  exact bound.trans_eq (by ring)

lemma avoided_moment {v k : ℕ} (A : Finset (Fin v)) (ha : A.card ≤ 2)
    (hk : 2 ≤ k) (j : ℕ) (hj : j ≠ 0) :
    moment k j (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) =
    ((v-A.card).choose k : ℝ) * (k.choose 2:ℝ)^j := by
  classical
  have eq : ((univ : Finset (Fin v)).powersetCard k).filter (fun t => A ⊆ tᶜ) =
      Aᶜ.powersetCard k := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
      subset_compl_iff_disjoint_right, disjoint_comm (a := A), and_comm]
  unfold moment
  calc
    _ = ∑ t ∈ (univ : Finset (Fin v)).powersetCard k,
        if A ⊆ tᶜ then (k.choose 2:ℝ)^j else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [avoid_score ha (mem_powersetCard.mp ht).2 hk]
      split <;> simp [hj]
    _ = _ := by rw [← sum_filter, eq, sum_const, card_powersetCard, card_compl,
                      Fintype.card_fin, nsmul_eq_mul]

lemma unit_bound (v k : ℕ) : (1:ℝ) ∈ admissible v k := by
  intro w
  unfold moment
  rw [one_mul]
  simp_rw [show ∀ x : ℝ, x^4 = (x^2)^2 by intro x; ring]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

lemma achieve {v k : ℕ} {c : ℝ} (hc : c ∈ admissible v k)
    {w : Finset (Fin v) → ℝ} (hp : 0 < moment k 2 w)
    (he : c * moment k 2 w ^ 2 ≤ moment k 4 w) :
    IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2) := by
  have hp' := sq_pos_of_pos hp
  have eq := (div_eq_iff hp'.ne').mpr (le_antisymm (hc w) he)
  refine ⟨eq.symm ▸ hc, fun d hd => ?_⟩
  exact (div_le_iff₀ hp').mpr (hd w)

lemma avoid_optimum {v k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ 2) (hv : k+t ≤ v)
    (bound : (1/((v-t).choose k : ℝ)) ∈ admissible v k) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := t)
    (by simpa using show t ≤ v by omega)
  have sp : 0 < ((v-t).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ v-t)
  have mp : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have pos : 0 < moment k 2 (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) := by
    rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),ha]; positivity
  refine ⟨_,_,_,pos,achieve bound pos ?_⟩
  rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),avoided_moment A (ha.le.trans ht) hk 4 (by decide),ha]
  apply le_of_eq
  field_simp

/-- A homogeneous quartic bound on a linear score space only needs to be
checked on its unit stationary vectors. Compactness is taken in score space,
so no injectivity assumption on the original weights is required. -/
lemma stationary_bound {ι : Type} [Fintype ι] (S : Submodule ℝ (ι → ℝ)) (c : ℝ)
    (test : ∀ y ∈ S, (∑ i, y i ^ 2) = 1 →
      (∀ z ∈ S, (∑ i, y i ^ 3 * z i) = (∑ i, y i ^ 4) * ∑ i, y i * z i) →
      (∑ i, y i ^ 4) ≤ c) :
    ∀ y ∈ S, (∑ i, y i ^ 4) ≤ c * (∑ i, y i ^ 2) ^ 2 := by
  classical
  let A := fun y : ι → ℝ => ∑ i, y i ^ 2
  let B := fun y : ι → ℝ => ∑ i, y i ^ 4
  let K := Set.Icc (fun _ : ι => (-1:ℝ)) (fun _ => (1:ℝ)) ∩
    ((S : Set (ι → ℝ)) ∩ {y | A y = 1})
  have comp : IsCompact K :=
    isCompact_Icc.inter_right (S.closed_of_finiteDimensional.inter
      (isClosed_eq (by unfold A; fun_prop) continuous_const))
  have zero (y : ι → ℝ) (h : A y = 0) : B y = 0 := by
    have hi := (sum_eq_zero_iff_of_nonneg (f := fun i => y i ^ 2)
      (fun _ _ => sq_nonneg _)).mp h
    exact sum_eq_zero fun i hmem => by rw [show 4 = 2 * 2 by decide, pow_mul, hi i hmem]; norm_num
  have scale (y : ι → ℝ) (hy : y ∈ S) (ha : 0 < A y) :
      ∃ z ∈ K, B y = B z * A y ^ 2 := by
    let a := (Real.sqrt (A y))⁻¹
    let z := a • y
    have az : a ^ 2 * A y = 1 := by
      unfold a
      rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
    have hz : A z = 1 := by
      change (∑ i, (a * y i) ^ 2) = 1
      simp_rw [mul_pow, ← mul_sum]
      exact az
    have bd (i : ι) : z i ^ 2 ≤ 1 := by
      rw [← hz]
      exact single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    refine ⟨z, ⟨⟨fun i => ?_, fun i => ?_⟩, S.smul_mem a hy, hz⟩, ?_⟩
    · change -1 ≤ z i
      nlinarith [bd i]
    · change z i ≤ 1
      nlinarith [bd i]
    · have hb : B z = a ^ 4 * B y := by
        change (∑ i, (a * y i) ^ 4) = _
        simp_rw [mul_pow, ← mul_sum]
        rfl
      rw [hb]
      calc
        B y = B y * (a ^ 2 * A y) ^ 2 := by rw [az]; ring
        _ = _ := by ring
  intro w hw
  change B w ≤ c * A w ^ 2
  have pos (u : ι → ℝ) : 0 ≤ A u := sum_nonneg fun _ _ => sq_nonneg _
  rcases (pos w).eq_or_lt with hw0|hwp
  · rw [zero w hw0.symm, ← hw0]; simp
  obtain ⟨z, hz, hzw⟩ := scale w hw hwp
  obtain ⟨y, hy, top⟩ := comp.exists_isMaxOn ⟨z,hz⟩
    (show ContinuousOn B K from (show Continuous B by unfold B; fun_prop).continuousOn)
  have unit : A y = 1 := hy.2.2
  have upper (u : ι → ℝ) (hu : u ∈ S) : B u ≤ B y * A u ^ 2 := by
    rcases (pos u).eq_or_lt with hu0|hup
    · rw [zero u hu0.symm, ← hu0]; simp
    obtain ⟨v,hv,he⟩ := scale u hu hup
    rw [he]
    exact mul_le_mul_of_nonneg_right (top hv) (sq_nonneg _)
  have critical (u : ι → ℝ) (hu : u ∈ S) :
      (∑ i, y i ^ 3 * u i) = B y * ∑ i, y i * u i := by
    let f := fun t : ℝ => y + t • u
    have hmax : IsLocalMax (fun t => B (f t) - B y * A (f t) ^ 2) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      have hf : f 0 = y := by simp [f]
      change B (f t) - B y * A (f t) ^ 2 ≤ B (f 0) - B y * A (f 0) ^ 2
      rw [hf,unit,one_pow,mul_one,sub_self]
      exact sub_nonpos.mpr (upper _ (S.add_mem hy.2.1 (S.smul_mem t hu)))
    have dl (i : ι) : HasDerivAt (fun t => f t i) (u i) 0 := by
      simpa [f] using (((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (y i))
    have da : HasDerivAt (fun t => A (f t)) (2 * ∑ i, y i * u i) 0 := by
      simpa [A, f, mul_sum, mul_assoc] using
        (HasDerivAt.fun_sum (u := univ) (fun i _ => (dl i).fun_pow 2))
    have db : HasDerivAt (fun t => B (f t)) (4 * ∑ i, y i ^ 3 * u i) 0 := by
      simpa [B, f, mul_sum, mul_assoc] using
        (HasDerivAt.fun_sum (u := univ) (fun i _ => (dl i).fun_pow 4))
    have eq := hmax.hasDerivAt_eq_zero (db.sub ((da.fun_pow 2).const_mul (B y)))
    have hf : f 0 = y := by simp [f]
    rw [hf,unit] at eq
    norm_num at eq
    linarith
  exact (upper w hw).trans (mul_le_mul_of_nonneg_right
    (test y hy.2.1 unit critical) (sq_nonneg _))

/-- Specialization of the stationary test to the image of the pair-score map. -/
lemma admissible_of_stationary {v r : ℕ} {c : ℝ}
    (test : ∀ w : Finset (Fin v) → ℝ, moment r 2 w = 1 →
      (∀ u : Finset (Fin v) → ℝ,
        (∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e)^3 * ∑ e ∈ t.powersetCard 2, u e) =
        moment r 4 w * ∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e) * ∑ e ∈ t.powersetCard 2, u e) →
      moment r 4 w ≤ c) : c ∈ admissible v r := by
  classical
  let blocks := (univ : Finset (Fin v)).powersetCard r
  let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥blocks → ℝ) :=
    { toFun := fun w t => ∑ e ∈ t.val.powersetCard 2, w e
      map_add' := by intro x y; ext t; simp [sum_add_distrib]
      map_smul' := by intro a x; ext t; simp [mul_sum] }
  have mom (p : ℕ) (w : Finset (Fin v) → ℝ) :
      (∑ i, L w i ^ p) = moment r p w :=
    sum_coe_sort blocks (fun t => (∑ e ∈ t.powersetCard 2, w e) ^ p)
  have bound := stationary_bound L.range c
  have check : ∀ y ∈ L.range, (∑ i, y i ^ 2) = 1 →
      (∀ z ∈ L.range, (∑ i, y i ^ 3 * z i) = (∑ i, y i ^ 4) * ∑ i, y i * z i) →
      (∑ i, y i ^ 4) ≤ c := by
    intro y hy unit eq
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hy
    rw [mom] at unit ⊢
    apply test w unit
    intro u
    have huv := eq (L u) (LinearMap.mem_range.mpr ⟨u,rfl⟩)
    rw [mom] at huv
    rw [← sum_coe_sort blocks (fun t => (∑ e ∈ t.powersetCard 2, w e)^3 *
      ∑ e ∈ t.powersetCard 2, u e), ← sum_coe_sort blocks (fun t =>
      (∑ e ∈ t.powersetCard 2, w e) * ∑ e ∈ t.powersetCard 2, u e)]
    exact huv
  intro w
  simpa only [mom] using bound check (L w) (LinearMap.mem_range.mpr ⟨w,rfl⟩)

/-- The uniform single-edge inequality. The cutoff is quadratic in the slice size. -/
def H1 : Prop := ∀ v r : ℕ, 3 ≤ r → 2*r ≤ v →
    ((r = 3 ∧ 13 ≤ v) ∨ (4 ≤ r ∧ 2*r^2+1 ≤ v+3*r)) →
    ∀ w : Finset (Fin v) → ℝ,
      ((v-2).choose (r-2) : ℝ) * moment r 4 w ≤ moment r 2 w ^ 2

/-- Finite orbit certificates. The split has a distinguished triple.
Only the small slice needs an upper bound. -/
def H2 : Prop := ∀ v r : ℕ, 3 ≤ r → 2*r ≤ v →
    ((r = 3 ∧ v ≤ 12) ∨ (r = 4 ∧ 13 ≤ v ∧ v ≤ 20) ∨ (r = 5 ∧ 19 ≤ v ∧ v ≤ 20)) →
    ∃ c : ℝ, c ∈ admissible v r ∧
    ∀ j ∈ ({r,v-r} : Finset ℕ), ∃ (A : Finset (Fin v)) (a b : ℝ),
      (A.card = 3 ∨ A.card = v-3) ∧ 0 < moment j 2 (twoClass A a b) ∧
      c * moment j 2 (twoClass A a b)^2 ≤ moment j 4 (twoClass A a b)

/-- Stationary cases covered by the accompanying mathematical arguments. -/
def H3 : Prop := ∀ v r : ℕ, 4 ≤ r → 2*r ≤ v → v+3*r < 2*r^2+1 →
    (r = 4 → v ≤ 12) → (r = 5 → v < 19 ∨ 20 < v) →
    (r ≤ 10 ∨ 25*v ≥ 94*(r-2) ∨ v ≤ 2*r+1) →
    ∃ c : ℝ, (∀ w : Finset (Fin v) → ℝ, moment r 2 w = 1 →
      (∀ u : Finset (Fin v) → ℝ,
        (∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e)^3 * ∑ e ∈ t.powersetCard 2, u e) =
        moment r 4 w * ∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e) * ∑ e ∈ t.powersetCard 2, u e) →
      moment r 4 w ≤ c) ∧
    ∀ j ∈ ({r,v-r} : Finset ℕ), ∃ (A : Finset (Fin v)) (a b : ℝ),
      0 < moment j 2 (twoClass A a b) ∧
      c * moment j 2 (twoClass A a b)^2 ≤ moment j 4 (twoClass A a b)

/-- The remaining intermediate range, excluding the two middle slices. -/
def H4 : Prop := ∀ v r : ℕ, 11 ≤ r → 2*r+2 ≤ v →
    25*v < 94*(r-2) →
    ∃ c : ℝ, (∀ w : Finset (Fin v) → ℝ, moment r 2 w = 1 →
      (∀ u : Finset (Fin v) → ℝ,
        (∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e)^3 * ∑ e ∈ t.powersetCard 2, u e) =
        moment r 4 w * ∑ t ∈ (univ : Finset (Fin v)).powersetCard r,
          (∑ e ∈ t.powersetCard 2, w e) * ∑ e ∈ t.powersetCard 2, u e) →
      moment r 4 w ≤ c) ∧
    ∀ j ∈ ({r,v-r} : Finset ℕ), ∃ (A : Finset (Fin v)) (a b : ℝ),
      0 < moment j 2 (twoClass A a b) ∧
      c * moment j 2 (twoClass A a b)^2 ≤ moment j 4 (twoClass A a b)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_506044_R2.H1 := by
  intro tail finite certified middle v k hk hv _
  by_cases edge : v-k ≤ 2
  · apply avoid_optimum hk edge (by omega)
    rw [Nat.sub_sub_self hv, Nat.choose_self, Nat.cast_one, div_one]
    exact unit_bound v k
  let r := min k (v-k)
  have hr : 2 ≤ r := by dsimp [r]; omega
  have half : 2*r ≤ v := by dsimp [r]; omega
  have side : k = r ∨ k = v-r := by dsimp [r]; omega
  have transfer (c : ℝ) (hc : c ∈ admissible v r) : c ∈ admissible v k := by
    rcases side with h|h
    · rw [h]; exact hc
    · rw [h]; exact complement_bound hr (by omega) hc
  by_cases large : r = 2 ∨ (r = 3 ∧ 13 ≤ v) ∨ (4 ≤ r ∧ 2*r^2+1 ≤ v+3*r)
  · have sp : 0 < ((v-2).choose (r-2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r-2 ≤ v-2)
    have bound : (1/((v-2).choose (r-2) : ℝ)) ∈ admissible v r := by
      rcases large with h|h
      · rw [h, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
        exact unit_bound v 2
      intro w
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ sp, mul_comm]
      exact tail v r (by omega) half h w
    have final := transfer _ bound
    rcases side with eq|eq
    · obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
        (by simpa using hk.trans hv)
      have moments (j : ℕ) (hj : j ≠ 0) : moment k j (twoClass A 0 0) =
          ((v-2).choose (r-2) : ℝ) := by
        rw [OMA.R_mo_506044_R2.single_moment A ha hk j hj,eq]
      have pos : 0 < moment k 2 (twoClass A 0 0) := by rw [moments 2 (by decide)]; exact sp
      refine ⟨A,0,0,pos,achieve final pos ?_⟩
      rw [moments 2 (by decide),moments 4 (by decide)]
      apply le_of_eq
      field_simp
    · apply avoid_optimum hk (le_refl 2) (by omega)
      rw [← Nat.choose_symm (by omega : k ≤ v-2),show v-2-k = r-2 by omega]
      exact final
  have hr3 : 3 ≤ r := by omega
  have kk : k ∈ ({r,v-r} : Finset ℕ) := by simpa using side
  by_cases small : (r = 3 ∧ v ≤ 12) ∨ (r = 4 ∧ 13 ≤ v ∧ v ≤ 20) ∨
      (r = 5 ∧ 19 ≤ v ∧ v ≤ 20)
  · obtain ⟨c,hc,witness⟩ := finite v r hr3 half small
    obtain ⟨A,a,b,_,hp,he⟩ := witness k kk
    exact ⟨A,a,b,hp,achieve (transfer c hc) hp he⟩
  have r4 : r = 4 → v ≤ 12 := by
    intro h
    have : 2*r^2+1 = 33 := by rw [h]; decide
    omega
  by_cases done : r ≤ 10 ∨ 25*v ≥ 94*(r-2) ∨ v ≤ 2*r+1
  · obtain ⟨c,hs,witness⟩ := certified v r (by omega) half (by omega) r4 (by omega) done
    obtain ⟨A,a,b,hp,he⟩ := witness k kk
    exact ⟨A,a,b,hp,achieve (transfer c (admissible_of_stationary hs)) hp he⟩
  obtain ⟨c,hs,witness⟩ := middle v r (by omega) (by omega) (by omega)
  obtain ⟨A,a,b,hp,he⟩ := witness k kk
  exact ⟨A,a,b,hp,achieve (transfer c (admissible_of_stationary hs)) hp he⟩

end OMA.R_mo_506044_R2_H1_R1
