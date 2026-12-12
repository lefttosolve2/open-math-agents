import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1

-- Credit: @NathanNT
open Finset SimpleGraph.TripartiteFromTriangles

-- Count ordered rectangles by their left-hand pair of vertices.
private lemma rectangles {α : Type} [Fintype α] (W : α → α → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hn : 0 < (Fintype.card α : ℝ))
    (h : δ * (Fintype.card α : ℝ) ^ 2 ≤ ∑ x, ∑ z, W x z) :
    δ ^ 4 * (Fintype.card α : ℝ) ^ 4 ≤
      ∑ x, ∑ z, W x z * (∑ b, ∑ y, W b y * (W b z * W x y)) := by
  let n : ℝ := Fintype.card α
  let q (x b : α) := ∑ z, W x z * W b z
  have hc : (∑ x, ∑ b, q x b) = ∑ z, (∑ x, W x z) ^ 2 := by
    unfold q
    simp_rw [sq, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  have hq : δ ^ 2 * n ^ 3 ≤ ∑ x, ∑ b, q x b := by
    rw [hc]
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = (δ * n ^ 2) ^ 2 := by change n * _ = _; ring
      _ ≤ (∑ z, ∑ x, W x z) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [sum_comm]
        exact h
      _ ≤ _ := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun z => ∑ x, W x z))
  have hr : δ ^ 4 * n ^ 4 ≤ ∑ x, ∑ b, q x b ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    calc
      _ = (δ ^ 2 * n ^ 3) ^ 2 := by change n ^ 2 * _ = _; ring
      _ ≤ (∑ x, ∑ b, q x b) ^ 2 := pow_le_pow_left₀ (by positivity) hq _
      _ ≤ _ := by
        simpa [Fintype.sum_prod_type, sq] using
          (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p : α × α => q p.1 p.2))
  refine hr.trans_eq ?_
  apply sum_congr rfl
  intro x _
  simp_rw [q, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1.H2 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 4, pow_pos hδ _, ?_⟩
  intro α inst U hn hd hU
  let π : α × α × α → α × α := fun e => (e.1,e.2.2)
  let E := U.image π
  have inj : Set.InjOn π U := by
    rintro ⟨a,b,c⟩ h₁ ⟨x,y,z⟩ h₂ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [hd.inj₁ h₁ h₂]
  let W (a z : α) : ℝ := if (a,z) ∈ E then 1 else 0
  have transport (F : α → α → ℝ) :
      ∑ a, ∑ z, W a z * F a z = ∑ d ∈ U, F d.1 d.2.2 := by
    calc
      _ = ∑ p : α × α, if p ∈ E then F p.1 p.2 else 0 := by
        rw [Fintype.sum_prod_type]
        simp [W, ite_mul]
      _ = ∑ p ∈ E, F p.1 p.2 := by rw [← sum_filter]; simp
      _ = _ := sum_image inj
  have hn' : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hn
  have hmass : (∑ a, ∑ z, W a z) = (U.card : ℝ) := by
    simpa using transport (fun _ _ => 1)
  have hc : (U.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    have e : U.card ≤ Fintype.card α ^ 2 := by
      rw [← card_image_of_injOn inj, sq, ← Fintype.card_prod]
      exact card_le_univ _
    exact_mod_cast e
  let T (a z : α) := U.filter fun e => (e.1,z) ∈ E ∧ (a,e.2.2) ∈ E
  have he (a z : α) :
      (∑ b, ∑ y, W b y * (W b z * W a y)) = ((T a z).card : ℝ) := by
    rw [transport (fun b y => W b z * W a y)]
    simp only [T, W, ← sum_boole, ite_mul, one_mul, zero_mul, ite_and]
  have big := rectangles W δ hδ hn' (hU.trans_eq hmass.symm)
  simp_rw [he] at big
  rw [transport (fun a z => ((T a z).card : ℝ))] at big
  have exists_corner : ∃ d ∈ U, δ ^ 4 * (Fintype.card α : ℝ) ^ 2 ≤ ((T d.1 d.2.2).card : ℝ) := by
    by_contra! h
    have hp : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hU
    have hu : U.Nonempty := card_pos.mp (by exact_mod_cast hp)
    apply (not_lt_of_ge big)
    calc
      _ < ∑ _d ∈ U, δ ^ 4 * (Fintype.card α : ℝ) ^ 2 := sum_lt_sum_of_nonempty hu h
      _ = (U.card : ℝ) * (δ ^ 4 * (Fintype.card α : ℝ) ^ 2) := by simp
      _ ≤ (Fintype.card α : ℝ) ^ 2 * (δ ^ 4 * (Fintype.card α : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  obtain ⟨d,hD,hT⟩ := exists_corner
  -- Pick a single representative of each occupied pair for both stars.
  have hchoose (a z : α) : ∃ b, (a,z) ∈ E → (a,b,z) ∈ U := by
    by_cases h : (a,z) ∈ E
    · obtain ⟨⟨x,b,y⟩,hb,heq⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact ⟨b,fun _ => hb⟩
    exact ⟨a,fun e => (h e).elim⟩
  choose pick hP using hchoose
  refine ⟨d,hD,T d.1 d.2.2,filter_subset _ _,hT,
    fun x => (x,pick x d.2.2,d.2.2),fun y => (d.1,pick d.1 y,y),?_⟩
  intro e h
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
  exact ⟨hP _ _ h₁,hP _ _ h₂,rfl,rfl,rfl,rfl⟩
