import OMAReductions.R_mo_75585_R2

open Finset
open OMA.S_mo_75585 (gen)

namespace OMA.Mo75585H2

/-- The union of all generators that avoid the chosen coordinates. -/
def avoid (F : Finset (Finset ℕ)) (T : Finset ℕ) : Finset ℕ :=
  (F.filter (fun A => Disjoint A T)).sup id

theorem mem_gen_iff {F : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = X := by
  simp [gen, and_assoc]

theorem avoid_disjoint (F : Finset (Finset ℕ)) (T : Finset ℕ) :
    Disjoint (avoid F T) T := by
  rw [Finset.disjoint_left]
  intro x hx hxT
  obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hA).2 hxA hxT

theorem disjoint_iff_subset_avoid {F : Finset (Finset ℕ)} {A T : Finset ℕ} (hA : A ∈ F) :
    Disjoint A T ↔ A ⊆ avoid F T := by
  constructor
  · intro h x hx
    exact Finset.mem_sup.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h⟩, hx⟩
  · intro h
    exact (avoid_disjoint F T).mono_left h

theorem avoid_union_congr {F : Finset (Finset ℕ)} {T T' : Finset ℕ}
    (h : avoid F T = avoid F T') (W : Finset ℕ) :
    avoid F (T ∪ W) = avoid F (T' ∪ W) := by
  unfold avoid
  congr 1
  ext A
  by_cases hA : A ∈ F
  · have he : Disjoint A T ↔ Disjoint A T' := by
      rw [disjoint_iff_subset_avoid hA, disjoint_iff_subset_avoid hA, h]
    simp [hA, Finset.disjoint_union_right, he]
  · simp [hA]

theorem avoid_compl_of_generated {F : Finset (Finset ℕ)} {X : Finset ℕ}
    (hX : X ∈ gen F) : avoid F (F.sup id \ X) = X := by
  obtain ⟨G, hG, _, rfl⟩ := mem_gen_iff.mp hX
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    obtain ⟨hAF, hAd⟩ := Finset.mem_filter.mp hA
    by_contra h
    exact Finset.disjoint_left.mp hAd hxA (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sup.mpr ⟨A, hAF, hxA⟩, h⟩)
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    apply Finset.mem_sup.mpr
    refine ⟨A, Finset.mem_filter.mpr ⟨hG hA, Finset.disjoint_left.mpr ?_⟩, hxA⟩
    intro y hy hy'
    exact (Finset.mem_sdiff.mp hy').2 (Finset.mem_sup.mpr ⟨A, hA, hy⟩)

private theorem colex_union_lt {T T' W : Finset ℕ} (h : toColex T' < toColex T)
    (hd : Disjoint T W) : toColex (T' ∪ W) < toColex (T ∪ W) := by
  rw [← Finset.Colex.toColex_sdiff_lt_toColex_sdiff
    (u := W) Finset.subset_union_right Finset.subset_union_right]
  rw [Finset.union_sdiff_right, Finset.union_sdiff_right,
    Finset.sdiff_eq_self_of_disjoint hd]
  exact (Finset.Colex.toColex_le_toColex_of_subset Finset.sdiff_subset).trans_lt h

/-- For each nonempty avoided union keep one representative, minimal in colex order. -/
noncomputable def reps (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (F.sup id).powerset.filter (fun T => (avoid F T).Nonempty ∧
    ∀ T' ⊆ F.sup id, avoid F T' = avoid F T → toColex T ≤ toColex T')

theorem mem_reps_iff {F : Finset (Finset ℕ)} {T : Finset ℕ} :
    T ∈ reps F ↔ T ⊆ F.sup id ∧ (avoid F T).Nonempty ∧
      ∀ T' ⊆ F.sup id, avoid F T' = avoid F T → toColex T ≤ toColex T' := by
  classical
  simp [reps]

theorem reps_down {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hT : T ∈ reps F) (hST : S ⊆ T) : S ∈ reps F := by
  obtain ⟨hTF, hne, hmin⟩ := mem_reps_iff.mp hT
  have hm : avoid F T ⊆ avoid F S := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    obtain ⟨hAF, hAd⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_sup.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hAd.mono_right hST⟩, hxA⟩
  refine mem_reps_iff.mpr ⟨hST.trans hTF, hne.mono hm, ?_⟩
  intro S' hS' he
  by_contra! hh
  let W := T \ S
  have hW : W ⊆ F.sup id := Finset.sdiff_subset.trans hTF
  have he' : S ∪ W = T := Finset.union_sdiff_of_subset hST
  have hlt := colex_union_lt (W := W) hh
    (Finset.disjoint_sdiff : Disjoint S (T \ S))
  rw [he'] at hlt
  exact (not_lt_of_ge (hmin (S' ∪ W)
    (Finset.union_subset hS' hW) ((avoid_union_congr he W).trans (congrArg _ he')))) hlt

theorem avoid_injOn_reps (F : Finset (Finset ℕ)) : Set.InjOn (avoid F) (reps F : Set (Finset ℕ)) := by
  intro S hS T hT he
  obtain ⟨hSF, _, hSm⟩ := mem_reps_iff.mp hS
  obtain ⟨hTF, _, hTm⟩ := mem_reps_iff.mp hT
  exact toColex.injective (le_antisymm (hSm _ hTF he.symm) (hTm _ hSF he))

theorem reps_card_eq {F : Finset (Finset ℕ)}
    (hF : ∀ A ∈ F, A.Nonempty) : (reps F).card = (gen F).card := by
  classical
  have himage : (reps F).image (avoid F) = gen F := by
    ext X
    constructor
    · intro h
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
      refine mem_gen_iff.mpr ⟨F.filter (fun A => Disjoint A T), filter_subset _ _, ?_, rfl⟩
      obtain ⟨x, hx⟩ := (mem_reps_iff.mp hT).2.1
      obtain ⟨A, hA, _⟩ := Finset.mem_sup.mp hx
      exact ⟨A, hA⟩
    · intro hX
      let Q := (F.sup id).powerset.filter (fun T => avoid F T = X)
      have hQ : Q.Nonempty := ⟨F.sup id \ X, by
        simp [Q, Finset.sdiff_subset, avoid_compl_of_generated hX]⟩
      obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image Q toColex hQ
      obtain ⟨hTF, he⟩ := Finset.mem_filter.mp hT
      apply Finset.mem_image.mpr
      refine ⟨T, mem_reps_iff.mpr ⟨Finset.mem_powerset.mp hTF, ?_, ?_⟩, he⟩
      · rw [he]
        obtain ⟨G, hGF, ⟨A, hA⟩, rfl⟩ := mem_gen_iff.mp hX
        obtain ⟨x, hxA⟩ := hF A (hGF hA)
        exact ⟨x, Finset.mem_sup.mpr ⟨A, hA, hxA⟩⟩
      · intro T' hT' he'
        exact hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT', he'.trans he⟩)
  rw [← himage, Finset.card_image_of_injOn (avoid_injOn_reps F)]

theorem subset_gen (F : Finset (Finset ℕ)) : F ⊆ gen F := by
  intro A hA
  exact mem_gen_iff.mpr ⟨{A}, Finset.singleton_subset_iff.mpr hA, by simp, by simp⟩

/-- Every nonempty generated union has a colex-minimal representative. -/
theorem exists_rep {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hne : A.Nonempty) (hA : A ∈ gen F) : ∃ T ∈ reps F, avoid F T = A := by
  classical
  let Q := (F.sup id).powerset.filter (fun T => avoid F T = A)
  have hQ : Q.Nonempty := ⟨F.sup id \ A, by
    simp [Q, Finset.sdiff_subset, avoid_compl_of_generated hA]⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image Q toColex hQ
  obtain ⟨hTF, he⟩ := Finset.mem_filter.mp hT
  refine ⟨T, mem_reps_iff.mpr ⟨Finset.mem_powerset.mp hTF, he.symm ▸ hne, ?_⟩, he⟩
  intro T' hT' he'
  exact hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT', he'.trans he⟩)


private def pairWeight (k r : ℕ) : ℚ := ((k + r).choose k : ℚ)⁻¹

private theorem choose_denom_pos (k r : ℕ) : (0 : ℚ) < ((k + r).choose k : ℚ) :=
  by exact_mod_cast Nat.choose_pos (Nat.le_add_right k r)

private theorem pairWeight_pos (k r : ℕ) : 0 < pairWeight k r :=
  inv_pos.mpr (choose_denom_pos k r)

private theorem pairWeight_le_one (k r : ℕ) : pairWeight k r ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast (show 1 ≤ (k + r).choose k from Nat.choose_pos (Nat.le_add_right k r))

private theorem pairWeight_step (k r : ℕ) :
    ((r : ℚ) + 1) * pairWeight k r =
      ((k : ℚ) + r + 1) * pairWeight k (r + 1) := by
  have h := Nat.choose_mul_succ_eq (k + r) k
  rw [show k + r + 1 - k = r + 1 by omega] at h
  have hh := congrArg (fun t : ℕ => (t : ℚ)) h
  push_cast at hh
  unfold pairWeight
  field_simp [(choose_denom_pos k r).ne', (choose_denom_pos k (r + 1)).ne']
  rw [mul_comm ((r : ℚ) + 1) (((k + (r + 1)).choose k : ℚ))]
  simpa only [Nat.add_assoc] using hh.symm

private theorem erase_weight_sum {U A B : Finset ℕ} {k : ℕ}
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (hk : A.card = k) (hb : B.Nonempty) :
    (∑ x ∈ U, if x ∉ A then pairWeight k (B.erase x).card else 0) =
      (U.card : ℚ) * pairWeight k B.card := by
  classical
  have hBU : B ⊆ U \ A := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hB hx, fun h => Finset.disjoint_left.mp hAB h hx⟩
  let D := (U \ A) \ B
  have he : D ∪ B = U \ A := Finset.sdiff_union_of_subset hBU
  have hDB : Disjoint D B := Finset.sdiff_disjoint
  have hfilter : U.filter (· ∉ A) = U \ A := by ext; simp
  have hD : D.card + B.card + k = U.card := by
    rw [Finset.card_sdiff_add_card_eq_card hBU, ← hk, Finset.card_sdiff_add_card_eq_card hA]
  have hDq := congrArg (fun t : ℕ => (t : ℚ)) hD
  push_cast at hDq
  obtain ⟨r, hr⟩ : ∃ r, B.card = r + 1 := ⟨B.card - 1, by have := Finset.card_pos.mpr hb; omega⟩
  rw [← Finset.sum_filter, hfilter, ← he, Finset.sum_union hDB]
  have h₁ : (∑ x ∈ D, pairWeight k (B.erase x).card) =
      (D.card : ℚ) * pairWeight k B.card := by
    calc
      _ = ∑ _x ∈ D, pairWeight k B.card := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
      _ = _ := by simp
  have h₂ : (∑ x ∈ B, pairWeight k (B.erase x).card) =
      (B.card : ℚ) * pairWeight k r := by
    calc
      _ = ∑ _x ∈ B, pairWeight k r := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.card_erase_of_mem hx, hr, Nat.add_sub_cancel]
      _ = _ := by simp
  rw [h₁, h₂, hr]
  push_cast
  rw [pairWeight_step, ← add_mul]
  congr 1
  rw [hr] at hDq
  push_cast at hDq
  linarith only [hDq]

/-- The fixed-left-size Bollobás set pairs inequality. The proof averages over
the final point of an ordering by deleting it from the pairs that remain. -/
theorem bollobas_weight {ι : Type*} {k : ℕ} (U : Finset ℕ) (I : Finset ι)
    (A B : ι → Finset ℕ) (ha : ∀ i ∈ I, (A i).card = k)
    (hA : ∀ i ∈ I, A i ⊆ U) (hB : ∀ i ∈ I, B i ⊆ U)
    (hd : ∀ i ∈ I, Disjoint (A i) (B i))
    (hx : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    (∑ i ∈ I, pairWeight k (B i).card) ≤ 1 := by
  classical
  induction U using Finset.strongInduction generalizing I B with
  | H U ih =>
    by_cases h₀ : ∃ i ∈ I, B i = ∅
    · obtain ⟨i, hi, hBi⟩ := h₀
      have hI : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
        by_contra hji
        exact hx j hj i hi hji (by simp [hBi])⟩
      simp [hI, pairWeight_le_one]
    · have hb : ∀ i ∈ I, (B i).Nonempty := fun i hi =>
        Finset.nonempty_iff_ne_empty.mpr (fun h => h₀ ⟨i, hi, h⟩)
      by_cases hI : I.Nonempty
      · obtain ⟨i, hi⟩ := hI
        have hU : U.Nonempty := (hb i hi).mono (hB i hi)
        let J := fun x => I.filter (fun i => x ∉ A i)
        have hs (x : ℕ) (hxU : x ∈ U) :
            (∑ j ∈ J x, pairWeight k ((B j).erase x).card) ≤ 1 := by
          have hf {j : ι} (hj : j ∈ J x) : j ∈ I ∧ x ∉ A j := Finset.mem_filter.mp hj
          apply ih (U.erase x) (Finset.erase_ssubset hxU) (J x) (fun j => (B j).erase x)
          · exact fun j hj => ha j (hf hj).1
          · intro j hj y hy
            exact Finset.mem_erase.mpr ⟨fun e => (hf hj).2 (e ▸ hy), hA j (hf hj).1 hy⟩
          · intro j hj y hy
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
              hB j (hf hj).1 (Finset.mem_erase.mp hy).2⟩
          · exact fun j hj => (hd j (hf hj).1).mono_right (Finset.erase_subset ..)
          · intro j hj l hl hne hdis
            apply hx j (hf hj).1 l (hf hl).1 hne
            exact Finset.disjoint_left.mpr fun y hy hz => Finset.disjoint_left.mp hdis hy
              (Finset.mem_erase.mpr ⟨fun e => (hf hj).2 (e ▸ hy), hz⟩)
        have hsum : (∑ x ∈ U, ∑ j ∈ J x, pairWeight k ((B j).erase x).card) ≤ (U.card : ℚ) := by
          calc
            _ ≤ ∑ _x ∈ U, (1 : ℚ) := Finset.sum_le_sum hs
            _ = _ := by simp
        simp only [J, Finset.sum_filter] at hsum
        rw [Finset.sum_comm, Finset.sum_congr rfl (fun j hj =>
          erase_weight_sum (hA j hj) (hB j hj) (hd j hj) (ha j hj) (hb j hj)),
          ← Finset.mul_sum] at hsum
        have hu : (0 : ℚ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
        exact (mul_le_mul_iff_of_pos_left hu).mp (by simpa only [mul_one] using hsum)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

private theorem pairWeight_diff {k : ℕ} (r : ℕ) :
    pairWeight k r - pairWeight k (r + 1) =
      (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) := by
  apply (eq_div_iff (by positivity : (r : ℚ) + 1 ≠ 0)).mpr
  linarith only [pairWeight_step k r]

private theorem pairWeight_next_lt {k : ℕ} (hk : 0 < k) (r : ℕ) :
    pairWeight k (r + 1) < pairWeight k r := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hpos : 0 < (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) := by
    positivity [pairWeight_pos k (r + 1)]
  linarith only [pairWeight_diff (k := k) r, hpos]

private theorem pairWeight_slope_strict {k : ℕ} (hk : 0 < k) :
    StrictMono fun r => pairWeight k (r + 1) - pairWeight k r := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have h₁ : (r : ℚ) + 1 ≤ ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; linarith
  have h₂ : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  have hlt :
      (k : ℚ) * pairWeight k (r + 1 + 1) / ((↑(r + 1) : ℚ) + 1) <
        (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) :=
    (div_le_div_of_nonneg_left (by positivity [pairWeight_pos k (r + 1 + 1)]) h₂ h₁).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pairWeight_next_lt hk (r + 1)) hkq) h₂)
  linarith only [pairWeight_diff (k := k) r, pairWeight_diff (k := k) (r + 1), hlt]

private def chooseTransform (f : ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range (r + 1), (r.choose j : ℚ) * f j

private theorem chooseTransform_step (f : ℕ → ℚ) (r : ℕ) :
    chooseTransform f (r + 1) = chooseTransform f r + chooseTransform (fun j => f (j + 1)) r := by
  have hshift : (∑ j ∈ range (r + 1), (r.choose (j + 1) : ℚ) * f (j + 1)) + f 0 =
      chooseTransform f r := by
    unfold chooseTransform
    rw [show (∑ j ∈ range (r + 1), (r.choose (j + 1) : ℚ) * f (j + 1)) + f 0 =
      ∑ j ∈ range (r + 1 + 1), (r.choose j : ℚ) * f j by
      rw [Finset.sum_range_succ' (fun j => (r.choose j : ℚ) * f j) (r + 1)]; simp]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r + 1)]
    simp
  unfold chooseTransform at hshift ⊢
  rw [Finset.sum_range_succ' (fun j => ((r + 1).choose j : ℚ) * f j) (r + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ', Nat.cast_add,
    add_mul, Finset.sum_add_distrib]
  linarith only [hshift]

private theorem chooseTransform_mono {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    Monotone (chooseTransform f) := by
  intro a b hab
  unfold chooseTransform
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab))
    (fun i _ _ => mul_nonneg (by positivity) (hf i))).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_choose i hab) (hf i))

private def pairMass (k r : ℕ) : ℚ := chooseTransform (pairWeight k) r

private theorem pairMass_slope_pos (k r : ℕ) :
    0 < pairMass k (r + 1) - pairMass k r := by
  rw [pairMass, pairMass, chooseTransform_step, add_sub_cancel_left]
  unfold chooseTransform
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (by positivity) (pairWeight_pos k (j + 1)).le
  · refine ⟨0, by simp, ?_⟩
    simpa using pairWeight_pos k 1

private theorem pairMass_slope_mono (k : ℕ) :
    Monotone fun r => pairMass k (r + 1) - pairMass k r := by
  have he (r : ℕ) : pairMass k (r + 1) - pairMass k r = chooseTransform (fun j => pairWeight k (j + 1)) r := by
    simp only [pairMass, chooseTransform_step (pairWeight k) r, add_sub_cancel_left]
  simp only [he]
  exact chooseTransform_mono fun j => (pairWeight_pos k (j + 1)).le

private theorem interval_slope (f : ℕ → ℚ) (s : ℚ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → s ≤ f (j + 1) - f j) :
    f a + ((b : ℚ) - a) * s ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h₁ := ih (fun j hja hjb => h j hja (Nat.lt_succ_of_lt hjb))
    have h₂ := h b hb (Nat.lt_succ_self b)
    push_cast
    linarith only [h₁, h₂]

private theorem supporting_slope (f : ℕ → ℚ) (h : Monotone fun j => f (j + 1) - f j)
    (a b : ℕ) : f a + ((b : ℚ) - a) * (f (a + 1) - f a) ≤ f b := by
  by_cases hab : a ≤ b
  · exact interval_slope f _ hab (fun _ haj _ => h haj)
  · have hh := interval_slope (fun j => -f j) (-(f (a + 1) - f a)) (Nat.le_of_lt (Nat.lt_of_not_ge hab))
        (fun j _ hj => by have := h hj.le; linarith)
    linarith only [hh]

private theorem supporting_slope_left_strict (f : ℕ → ℚ)
    (h : StrictMono fun j => f (j + 1) - f j) {a b : ℕ} (hb : b < a) :
    f a + ((b : ℚ) - a) * (f (a + 1) - f a) < f b := by
  have h₁ := supporting_slope f h.monotone a (b + 1)
  have h₂ := h hb
  push_cast at h₁
  linarith only [h₁, h₂]

private theorem pairMass_at (k t : ℕ) :
    ((k + t).choose k : ℚ) * pairMass k t =
      ((∑ j ∈ Icc k (k + t), (k + t).choose j : ℕ) : ℚ) := by
  rw [pairMass, chooseTransform, Finset.mul_sum]
  push_cast
  calc
    (∑ j ∈ range (t + 1), ((k + t).choose k : ℚ) * ((t.choose j : ℚ) * pairWeight k j)) =
        ∑ j ∈ range (t + 1), ((k + t).choose (k + j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hq : (((k + t).choose (k + j) : ℚ) * ((k + j).choose k : ℚ)) =
          ((k + t).choose k : ℚ) * (t.choose j : ℚ) := by
        exact_mod_cast (by simpa using
          (Nat.choose_mul (n := k + t) (k := k + j) (s := k) (Nat.le_add_right k j)))
      rw [← mul_assoc, ← hq, pairWeight, mul_assoc, mul_inv_cancel₀ (choose_denom_pos k j).ne', mul_one]
    _ = _ := by
      apply Finset.sum_bij (fun j _ => k + j)
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro a ha
        have ha' := Finset.mem_Icc.mp ha
        exact ⟨a - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intros; rfl

private theorem pairMass_balance {ι : Type*} (I : Finset ι) {k t : ℕ}
    (hk : 0 < k) (hI : I.card = (k + t).choose k) (r : ι → ℕ)
    (hw : (∑ i ∈ I, pairWeight k (r i)) ≤ 1)
    (hm : (∑ i ∈ I, pairMass k (r i)) ≤ (I.card : ℚ) * pairMass k t) :
    (∀ i ∈ I, r i = t) ∧
      (∑ i ∈ I, pairMass k (r i)) = (I.card : ℚ) * pairMass k t := by
  let S := ∑ i ∈ I, ((r i : ℚ) - t)
  let a := pairWeight k (t + 1) - pairWeight k t
  let b := pairMass k (t + 1) - pairMass k t
  have ha : a < 0 := sub_neg.mpr (pairWeight_next_lt hk t)
  have hb : 0 < b := pairMass_slope_pos k t
  have hbase : (I.card : ℚ) * pairWeight k t = 1 := by
    rw [hI, pairWeight, mul_inv_cancel₀ (choose_denom_pos k t).ne']
  have sw : ∑ i ∈ I, (pairWeight k t + ((r i : ℚ) - t) * a) = 1 + S * a := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, nsmul_eq_mul, hbase, S]
  have sm : ∑ i ∈ I, (pairMass k t + ((r i : ℚ) - t) * b) =
      (I.card : ℚ) * pairMass k t + S * b := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, nsmul_eq_mul, S]
  have hwp (i : ι) : pairWeight k t + ((r i : ℚ) - t) * a ≤ pairWeight k (r i) :=
    supporting_slope _ (pairWeight_slope_strict hk).monotone _ _
  have hmp (i : ι) : pairMass k t + ((r i : ℚ) - t) * b ≤ pairMass k (r i) :=
    supporting_slope _ (pairMass_slope_mono k) _ _
  have hsw : 1 + S * a ≤ ∑ i ∈ I, pairWeight k (r i) := sw ▸ Finset.sum_le_sum fun i _ => hwp i
  have hsm : (I.card : ℚ) * pairMass k t + S * b ≤ ∑ i ∈ I, pairMass k (r i) :=
    sm ▸ Finset.sum_le_sum (fun i _ => hmp i)
  have hs₁ : 0 ≤ S := by
    by_contra! hS
    have hp := mul_pos_of_neg_of_neg hS ha
    linarith only [hw, hsw, hp]
  have hs₂ : S ≤ 0 := by
    by_contra! hS
    have hp := mul_pos hS hb
    linarith only [hm, hsm, hp]
  have he := le_antisymm hs₂ hs₁
  have hge : ∀ i ∈ I, t ≤ r i := by
    intro i hi
    by_contra! hil
    have hlt := supporting_slope_left_strict _ (pairWeight_slope_strict hk) hil
    have hl : (∑ j ∈ I, (pairWeight k t + ((r j : ℚ) - t) * a)) <
        ∑ j ∈ I, pairWeight k (r j) :=
      Finset.sum_lt_sum (fun j _ => hwp j) ⟨i, hi, hlt⟩
    rw [sw, he, zero_mul, add_zero] at hl
    exact (not_lt_of_ge hw) hl
  refine ⟨?_, by rw [he, zero_mul, add_zero] at hsm; exact le_antisymm hm hsm⟩
  intro i hi
  by_contra hne
  have hit : t < r i := lt_of_le_of_ne (hge i hi) (Ne.symm hne)
  have hl : (∑ _j ∈ I, (0 : ℚ)) < ∑ j ∈ I, ((r j : ℚ) - t) :=
    Finset.sum_lt_sum (fun j hj => sub_nonneg.mpr (by exact_mod_cast hge j hj))
      ⟨i, hi, sub_pos.mpr (by exact_mod_cast hit)⟩
  have hS : 0 < S := by simpa only [Finset.sum_const_zero, S] using hl
  exact (not_lt_of_ge he.le) hS

private theorem mass_sdiff (k : ℕ) (T : Finset ℕ) :
    (∑ R ∈ T.powerset, pairWeight k (T \ R).card) = pairMass k T.card := by
  classical
  have hs {R : Finset ℕ} (hR : R ∈ T.powerset) : T \ (T \ R) = R := by
    have hsub := Finset.mem_powerset.mp hR
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  have he : (∑ R ∈ T.powerset, pairWeight k (T \ R).card) =
      ∑ R ∈ T.powerset, pairWeight k R.card := by
    apply Finset.sum_bij (fun R _ => T \ R)
    · exact fun R _ => Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro R hR S hS hh
      rw [← hs hR, ← hs hS, hh]
    · intro R hR
      exact ⟨T \ R, Finset.mem_powerset.mpr Finset.sdiff_subset, hs hR⟩
    · intros; rfl
  rw [he, Finset.sum_powerset T (fun R => pairWeight k R.card)]
  unfold pairMass chooseTransform
  simp_rw [Finset.sum_powersetCard, nsmul_eq_mul]

private def faceWeight (F : Finset (Finset ℕ)) (T : Finset ℕ → Finset ℕ)
    (k : ℕ) (R : Finset ℕ) : ℚ :=
  ∑ A ∈ F.filter (fun A => R ⊆ T A), pairWeight k (T A \ R).card

private theorem faceWeight_le {F : Finset (Finset ℕ)} {T : Finset ℕ → Finset ℕ}
    {k : ℕ} {U : Finset ℕ} (hu : ∀ A ∈ F, A.card = k)
    (hA : ∀ A ∈ F, A ⊆ U) (hT : ∀ A ∈ F, T A ⊆ U)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    (R : Finset ℕ) : faceWeight F T k R ≤ 1 := by
  classical
  apply bollobas_weight U _ id (fun A => T A \ R)
  · exact fun A h => hu A (Finset.mem_filter.mp h).1
  · exact fun A h => hA A (Finset.mem_filter.mp h).1
  · exact fun A h => Finset.sdiff_subset.trans (hT A (Finset.mem_filter.mp h).1)
  · exact fun A h => (hd A (Finset.mem_filter.mp h).1).mono_right Finset.sdiff_subset
  · intro A h₁ B h₂ hne hdis
    have hAR := (hd A (Finset.mem_filter.mp h₁).1).mono_right (Finset.mem_filter.mp h₁).2
    apply hx A (Finset.mem_filter.mp h₁).1 B (Finset.mem_filter.mp h₂).1 hne
    exact Finset.disjoint_left.mpr fun x hxA hxB => Finset.disjoint_left.mp hdis hxA
      (Finset.mem_sdiff.mpr ⟨hxB, fun hxR => Finset.disjoint_left.mp hAR hxA hxR⟩)

private theorem sum_faceWeight {F D : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) (k : ℕ)
    (hD : ∀ A ∈ F, ∀ R ⊆ T A, R ∈ D) :
    (∑ R ∈ D, faceWeight F T k R) = ∑ A ∈ F, pairMass k (T A).card := by
  classical
  simp only [faceWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [← Finset.sum_filter]
  have he : D.filter (fun R => R ⊆ T A) = (T A).powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨hD A hA R h, h⟩⟩
  rw [he, mass_sdiff]

private theorem local_swap {F : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) {k t : ℕ}
    (hu : ∀ A ∈ F, A.card = k) (ht : ∀ A ∈ F, (T A).card = t)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    {A : Finset ℕ} (hA : A ∈ F) {x y : ℕ} (hxt : x ∈ T A) (hyA : y ∈ A)
    (hwt : faceWeight F T k ((T A).erase x) = 1) :
    ∃ B ∈ F, T B = insert y ((T A).erase x) ∧ B ∪ T B = A ∪ T A := by
  classical
  let R := (T A).erase x
  let S := F.filter (fun B => R ⊆ T B)
  have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hA, Finset.erase_subset ..⟩
  have hSf : ∀ B ∈ S, B ∈ F ∧ R ⊆ T B := fun _ h => Finset.mem_filter.mp h
  have hsize (B : Finset ℕ) (hB : B ∈ S) : (T B \ R).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hSf B hB).2, ht B (hSf B hB).1]
    have hr : R.card = t - 1 := by rw [Finset.card_erase_of_mem hxt, ht A hA]
    have hpos := Finset.card_pos.mpr (show (T A).Nonempty from ⟨x, hxt⟩)
    rw [ht A hA] at hpos
    omega
  have hs : ∀ B : Finset ℕ, ∃ p : ℕ, B ∈ S → T B \ R = {p} := by
    intro B
    by_cases hB : B ∈ S
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hsize B hB)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => (hB h).elim⟩
  choose p hp using hs
  have hTR (B : Finset ℕ) (hB : B ∈ S) : T B = insert (p B) R := by
    have h := Finset.sdiff_union_of_subset (hSf B hB).2
    rw [hp B hB, Finset.singleton_union] at h
    exact h.symm
  have hpinj : Set.InjOn p (S : Set (Finset ℕ)) := by
    intro B hB C hC h
    by_contra hne
    have he : T B = T C := by rw [hTR B hB, hTR C hC, h]
    exact hx B (hSf B hB).1 C (hSf C hC).1 hne (he ▸ hd B (hSf B hB).1)
  have hchoose : (k + 1).choose k = k + 1 := Nat.choose_succ_self_right k
  have hweight : (S.card : ℚ) * pairWeight k 1 = 1 := by
    change (∑ B ∈ S, pairWeight k (T B \ R).card) = 1 at hwt
    rw [Finset.sum_congr rfl (fun B hB => by rw [hsize B hB])] at hwt
    simpa only [Finset.sum_const, nsmul_eq_mul] using hwt
  have hcardS : S.card = k + 1 := by
    unfold pairWeight at hweight
    rw [← div_eq_mul_inv, div_eq_iff (choose_denom_pos k 1).ne', one_mul, hchoose] at hweight
    exact_mod_cast hweight
  let E := S.image p
  have hE (B : Finset ℕ) (hB : B ∈ S) : E = insert (p B) B := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hz
      by_cases hCB : C = B
      · simp [hCB]
      apply Finset.mem_insert_of_mem
      have hh := hx B (hSf B hB).1 C (hSf C hC).1 (fun e => hCB e.symm)
      have hBR := (hd B (hSf B hB).1).mono_right (hSf B hB).2
      rw [hTR C hC] at hh
      by_contra hn
      apply hh
      exact Finset.disjoint_left.mpr fun w hw hw' => by
        rcases Finset.mem_insert.mp hw' with h | h
        · exact hn (h ▸ hw)
        · exact Finset.disjoint_left.mp hBR hw h
    · have hn : p B ∉ B := fun hb =>
         Finset.disjoint_left.mp (hd B (hSf B hB).1) hb (by rw [hTR B hB]; simp)
      rw [Finset.card_insert_of_notMem hn, hu B (hSf B hB).1,
        Finset.card_image_of_injOn hpinj, hcardS]
  have hyE : y ∈ E := by rw [hE A hAS]; exact Finset.mem_insert_of_mem hyA
  obtain ⟨B, hB, hy⟩ := Finset.mem_image.mp hyE
  have hunion (C : Finset ℕ) (hC : C ∈ S) : C ∪ T C = E ∪ R := by
    rw [hTR C hC, hE C hC]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  exact ⟨B, (hSf B hB).1, (hTR B hB).trans (by rw [hy]), (hunion B hB).trans (hunion A hAS).symm⟩

private theorem support_of_full_faces {F D : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) {k t : ℕ}
    (hf : F.card = (k + t).choose k)
    (hu : ∀ A ∈ F, A.card = k) (ht : ∀ A ∈ F, (T A).card = t)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    (hD : ∀ A ∈ F, ∀ R ⊆ T A, R ∈ D)
    (hfull : ∀ R ∈ D, faceWeight F T k R = 1) :
    (F.sup id).card ≤ k + t := by
  classical
  have hne : F.Nonempty := Finset.card_pos.mp (hf ▸ Nat.choose_pos (Nat.le_add_right k t))
  obtain ⟨A₀, hA₀⟩ := hne
  let U := A₀ ∪ T A₀
  have hU : U.card = k + t := by
    rw [Finset.card_union_of_disjoint (hd A₀ hA₀), hu A₀ hA₀, ht A₀ hA₀]
  let S := F.filter (fun A => A ∪ T A = U)
  have hAS : A₀ ∈ S := Finset.mem_filter.mpr ⟨hA₀, rfl⟩
  have hS {A : Finset ℕ} (hA : A ∈ S) : A ∈ F ∧ A ∪ T A = U := Finset.mem_filter.mp hA
  have hsurj : Set.SurjOn T (S : Set (Finset ℕ)) (U.powersetCard t : Set (Finset ℕ)) := by
    intro Q hQ
    obtain ⟨hQU, hQt⟩ := Finset.mem_powersetCard.mp (show Q ∈ U.powersetCard t from hQ)
    obtain ⟨A, hAS', hmin⟩ := S.exists_min_image (fun A => (T A \ Q).card) ⟨A₀, hAS⟩
    refine ⟨A, hAS', ?_⟩
    by_contra hne
    have h₁ : ¬ T A ⊆ Q := fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [ht A (hS hAS').1, hQt]))
    have h₂ : ¬ Q ⊆ T A := fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [ht A (hS hAS').1, hQt])).symm
    simp only [Finset.subset_iff, not_forall] at h₁ h₂
    obtain ⟨x, hxT, hxQ⟩ := h₁
    obtain ⟨y, hyQ, hyT⟩ := h₂
    have hyA : y ∈ A := (Finset.mem_union.mp ((hS hAS').2 ▸ hQU hyQ)).resolve_right hyT
    have hR := hD A (hS hAS').1 ((T A).erase x) (Finset.erase_subset x (T A))
    obtain ⟨B, hBF, e₁, e₂⟩ := local_swap T hu ht hd hx (hS hAS').1 hxT hyA (hfull _ hR)
    have hBS : B ∈ S := Finset.mem_filter.mpr ⟨hBF, e₂.trans (hS hAS').2⟩
    have hsm : T B \ Q = (T A \ Q).erase x := by
      rw [e₁]
      ext z
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hz : z = y
      · subst z; simp [hyQ]
      · simp [hz, and_assoc]
    have hlt := Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxQ⟩)
    exact (not_lt_of_ge (hmin B hBS)) (hsm.symm ▸ hlt)
  have hcard := Finset.card_le_card_of_surjOn T hsurj
  rw [Finset.card_powersetCard, hU, ← Nat.choose_symm_add, ← hf] at hcard
  have heS : S = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) hcard
  rw [← hU]
  apply Finset.card_le_card
  apply Finset.sup_le
  intro A hA
  have hh := (hS (show A ∈ S from heS.symm ▸ hA)).2
  exact hh ▸ Finset.subset_union_left

/-- Strict binomial bound whenever the support is larger than the clique support. -/
theorem uniform_strict {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {F : Finset (Finset ℕ)} (hf : F.card = n.choose k)
    (hu : ∀ A ∈ F, A.card = k) (hl : n < (F.sup id).card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  classical
  let t := n - k
  have hkt : k + t = n := Nat.add_sub_of_le hkn
  have hf' : F.card = (k + t).choose k := by rwa [hkt]
  have hne (A : Finset ℕ) (hA : A ∈ F) : A.Nonempty := Finset.card_pos.mp (by rwa [hu A hA])
  have hrep (A : Finset ℕ) : ∃ T : Finset ℕ, A ∈ F → T ∈ reps F ∧ avoid F T = A := by
    by_cases hA : A ∈ F
    · obtain ⟨T, hT, he⟩ := exists_rep (hne A hA) (subset_gen F hA)
      exact ⟨T, fun _ => ⟨hT, he⟩⟩
    · exact ⟨∅, fun h => (hA h).elim⟩
  choose T hT using hrep
  let D := reps F
  have hDcard : D.card = (gen F).card := reps_card_eq hne
  have hD (A : Finset ℕ) (hA : A ∈ F) (R : Finset ℕ) (hR : R ⊆ T A) : R ∈ D :=
    reps_down (hT A hA).1 hR
  have hd (A : Finset ℕ) (hA : A ∈ F) : Disjoint A (T A) := by
    have h := avoid_disjoint F (T A)
    rwa [(hT A hA).2] at h
  have hx (A : Finset ℕ) (hA : A ∈ F) (B : Finset ℕ) (hB : B ∈ F) (hAB : A ≠ B) :
      ¬ Disjoint A (T B) := by
    intro hh
    have h := (disjoint_iff_subset_avoid hA).mp hh
    rw [(hT B hB).2] at h
    exact hAB (Finset.eq_of_subset_of_card_le h (by rw [hu A hA, hu B hB]))
  have hwt (R : Finset ℕ) : faceWeight F T k R ≤ 1 :=
    faceWeight_le hu (fun _ h => Finset.le_sup (f := id) h)
      (fun A hA => (mem_reps_iff.mp (hT A hA).1).1) hd hx R
  have hW : (∑ A ∈ F, pairWeight k (T A).card) ≤ 1 := by
    simpa [faceWeight] using hwt ∅
  have hsum := sum_faceWeight T k hD
  have hcardDq : (∑ R ∈ D, faceWeight F T k R) ≤ (D.card : ℚ) := by
    simpa using (Finset.sum_le_sum (s := D) (g := fun _ => (1 : ℚ)) (fun R _ => hwt R))
  have hbase : (F.card : ℚ) * pairMass k t = ((∑ j ∈ Icc k n, n.choose j : ℕ) : ℚ) := by
    rw [hf', pairMass_at, hkt]
  by_contra! hbad
  have hbadq : (D.card : ℚ) ≤ ((∑ j ∈ Icc k n, n.choose j : ℕ) : ℚ) := by
    exact_mod_cast (hDcard ▸ hbad)
  have hle : (∑ A ∈ F, pairMass k (T A).card) ≤ (F.card : ℚ) * pairMass k t :=
    hsum ▸ (hcardDq.trans (hbadq.trans_eq hbase.symm))
  obtain ⟨hr, heq⟩ := pairMass_balance F hk hf' (fun A => (T A).card) hW hle
  have htot : (∑ R ∈ D, faceWeight F T k R) = (D.card : ℚ) :=
    le_antisymm hcardDq (hbadq.trans_eq (hsum.trans (heq.trans hbase)).symm)
  have hfull (R : Finset ℕ) (hR : R ∈ D) : faceWeight F T k R = 1 := by
    by_contra he
    have hlt := Finset.sum_lt_sum (s := D) (g := fun _ => (1 : ℚ))
      (fun R _ => hwt R) ⟨R, hR, lt_of_le_of_ne (hwt R) he⟩
    simp [htot] at hlt
  have hsmall := support_of_full_faces T hf' hu hr hd hx hD hfull
  omega

end OMA.Mo75585H2

theorem OMA.solution : OMA.R_mo_75585_R2.H2 := by
  intro n k hk hkn F hF hu hs _ _
  exact OMA.Mo75585H2.uniform_strict (by omega) (by omega) hF hu (by omega)
