import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

-- Group consecutive ranks rather than splitting repeated coordinates.
private lemma bins (U : Finset ℝ) (k m : ℕ) (hm : 0 < m) (hs : U.card < m*k) :
    ∃ f : ℝ → Fin k, Monotone f ∧ ∀ j, (U.filter fun x => f x = j).card ≤ m := by
  classical
  let r (x : ℝ) := (U.filter fun y => y ≤ x).card
  have hr (x : ℝ) : r x / m < k := by
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm]
    exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) hs
  let f (x : ℝ) : Fin k := ⟨r x / m,hr x⟩
  have strict {x y : ℝ} (hy : y ∈ U) (h : x < y) : r x < r y := by
    apply card_lt_card
    refine ⟨fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h.le⟩,?_⟩
    exact fun h' => h.not_ge (mem_filter.mp (h' (mem_filter.mpr ⟨hy,le_rfl⟩))).2
  refine ⟨f,?_,?_⟩
  · intro x y h
    apply Nat.div_le_div_right
    exact card_le_card (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩)
  intro j
  rw [← card_range m]
  apply card_le_card_of_injOn (fun x => r x % m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  change r x % m = r y % m at he
  have eq : r x / m = r y / m := congrArg Fin.val (hx'.trans hy'.symm)
  have same : r x = r y := by
    calc
      r x = r x % m + m * (r x / m) := (Nat.mod_add_div _ _).symm
      _ = r y := by rw [he,eq,Nat.mod_add_div]
  exact le_antisymm (le_of_not_gt (fun h => (strict hx h).ne same.symm))
    (le_of_not_gt (fun h => (strict hy h).ne same))

private lemma cap (S : Finset ℝ²) (i : Fin 2) (t : ℝ)
    (h5 : NonCollinearFor 5 (S : Set ℝ²)) :
    (S.filter fun p => p i = t).card ≤ 4 := by
  by_contra! h
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply h5 ↑D (show D ⊆ S from hd.trans (filter_subset _ _))
    (finite_toSet D) (by rw [Set.ncard_coe_finset,hc])
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < D.card by omega)
  rw [collinear_iff_of_mem (show p ∈ (D : Set ℝ²) from hp)]
  have he (q : ℝ²) (hq : q ∈ D) : q i = p i :=
    (mem_filter.mp (hd hq)).2.trans (mem_filter.mp (hd hp)).2.symm
  fin_cases i
  · refine ⟨!₂[0,1],?_⟩
    intro q hq
    have e : q 0 = p 0 := he q hq
    refine ⟨q 1 - p 1,?_⟩
    ext j
    fin_cases j <;> simp [e]
  refine ⟨!₂[1,0],?_⟩
  intro q hq
  have e : q 1 = p 1 := he q hq
  refine ⟨q 0 - p 0,?_⟩
  ext j
  fin_cases j <;> simp [e]

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1.H1 := by
  classical
  intro η hη
  obtain ⟨k,hk⟩ := exists_nat_gt (8 / η)
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  refine ⟨k,k,?_⟩
  intro S A i hn h5 lines
  let m := S.card / k + 1
  let U := S.image fun p => p i
  have hs : U.card < m*k := by
    apply lt_of_le_of_lt card_image_le
    exact (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
  obtain ⟨f,mono,size⟩ := bins U k m (Nat.succ_pos _) hs
  let b (p : ℝ²) := f (p i)
  let C := A.filter fun L : AffineSubspace ℝ ℝ² => Set.InjOn b ((S : Set ℝ²) ∩ L)
  refine ⟨f,C,mono,filter_subset _ _,?_,fun L hl => (mem_filter.mp hl).2⟩
  have mass (q : ℝ²) : (S.filter fun p => b p = b q).card ≤ 4 * m := by
    have hm (p : ℝ²) (hp : p ∈ S.filter fun p => b p = b q) :
        p i ∈ U.filter fun x => f x = b q :=
      mem_filter.mpr ⟨mem_image_of_mem (fun p : ℝ² => p i) (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    refine le_trans (card_le_mul_card_image_of_maps_to (f := fun p : ℝ² => p i) hm 4 ?_)
      (Nat.mul_le_mul_left 4 (size _))
    intro t _
    refine (card_le_card ?_).trans (cap S i t h5)
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  let V (q : ℝ²) := (S.filter fun p => b p = b q).image fun p => line[ℝ,p,q]
  have loss : (A \ C).card ≤ S.card * (4 * m) := by
    have h : A \ C ⊆ S.biUnion V := by
      intro L hl
      obtain ⟨ha,hc⟩ := mem_sdiff.mp hl
      have fail : ¬ Set.InjOn b ((S : Set ℝ²) ∩ L) := fun h => hc (mem_filter.mpr ⟨ha,h⟩)
      unfold Set.InjOn at fail
      push Not at fail
      obtain ⟨p,⟨hp,hpL⟩,q,⟨hq,hqL⟩,he,hne⟩ := fail
      obtain ⟨a,_,d,_,_,eq⟩ := (lines L ha).1
      rw [← eq] at hpL hqL
      exact mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩,
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne).trans eq⟩⟩
    calc
      _ ≤ (S.biUnion V).card := card_le_card h
      _ ≤ ∑ q ∈ S, (V q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ S, 4 * m := sum_le_sum fun q _ => card_image_le.trans (mass q)
      _ = _ := by simp
  have small : 4 * (m : ℝ) ≤ η * S.card := by
    have hc : (m : ℝ) * k ≤ 2 * (S.card : ℝ) := by
      exact_mod_cast (show m * k ≤ 2 * S.card by
        unfold m
        rw [Nat.add_mul,one_mul]
        have := Nat.div_mul_le_self S.card k
        omega)
    have h := (div_lt_iff₀ hη).mp hk
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk0)
    nlinarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) S.card)]
  have he : (A \ C).card + C.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h := Nat.cast_le (α := ℝ) |>.mpr loss
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at h he'
  nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) S.card)]
