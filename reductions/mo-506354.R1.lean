import OMAStatements.S_mo_506354

-- Credit: @para1lel

/-!
# Reduction of mo-506354: nonexpansive bijections of ℵ₁-dense planar sets

A dense relation of allowable pairs gives the finite strict matching poset. The forward
extension uses an intersection of finitely many open balls; the reverse extension uses the
unboundedness of the plane. Martin's axiom then gives a single total bijection.
-/

namespace OMA.R_mo_506354_R1

open OMA.S_mo_506354
open scoped Cardinal BigOperators

/-- The ccc thinning must retain partners in every nonempty open set, in both directions. -/
def H1 : Prop :=
  ∀ A B : Set Plane, IsAlephOneDense A → IsAlephOneDense B →
    ∃ (R : Plane → Plane → Prop) (S : Set (Finset (Plane × Plane))ᵒᵈ),
      (∀ a ∈ A, Dense {b | b ∈ B ∧ R a b}) ∧
      (∀ b ∈ B, Dense {a | a ∈ A ∧ R a b}) ∧
      (∀ s : (Finset (Plane × Plane))ᵒᵈ, s ∈ S ↔
        (∀ p ∈ OrderDual.ofDual s, p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2) ∧
        (∀ p ∈ OrderDual.ofDual s, ∀ q ∈ OrderDual.ofDual s, p ≠ q →
          p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dist p.2 q.2 < dist p.1 q.1)) ∧
      HasCountableChainCondition S

/-- The open-ball form of the finite, strict one-point extension problem in the plane. -/
def H2 : Prop :=
  ∀ (s : Finset (Plane × Plane)) (a : Plane),
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dist p.2 q.2 < dist p.1 q.1) →
    (∀ p ∈ s, a ≠ p.1) →
    ∃ b : Plane, ∀ p ∈ s, b ≠ p.2 ∧ dist b p.2 < dist a p.1

theorem reverse_patch (s : Finset (Plane × Plane)) (b : Plane) :
    ∃ a : Plane, ∀ p ∈ s, dist b p.2 < dist a p.1 := by
  let M : ℝ := ∑ p ∈ s, (‖p.1‖ + dist b p.2)
  obtain ⟨a, ha⟩ := NormedSpace.exists_lt_norm ℝ Plane M
  refine ⟨a, fun p hp => ?_⟩
  have hM : ‖p.1‖ + dist b p.2 ≤ M :=
    Finset.single_le_sum (fun q _ => add_nonneg (norm_nonneg q.1) dist_nonneg) hp
  have htri := dist_triangle a p.1 (0 : Plane)
  rw [dist_zero_right, dist_zero_right] at htri
  linarith

theorem dense_card {A : Set Plane} (hA : IsAlephOneDense A) : Cardinal.mk A = ℵ₁ := by
  simpa only [Set.inter_univ] using hA Set.univ isOpen_univ Set.univ_nonempty

theorem main : H1 → H2 → type_of% @OMA.S_mo_506354.main := by
  classical
  intro hccc hballs hMA A B hA hB
  obtain ⟨R, S, hforward, hreverse, hgraph, hchain⟩ := hccc A B hA hB
  letI : Nonempty S := ⟨⟨OrderDual.toDual ∅, (hgraph _).2 ⟨by simp, by simp⟩⟩⟩
  have adjoin (s : S) {a b : Plane} (ha : a ∈ A) (hb : b ∈ B) (hab : R a b)
      (hnew : ∀ (p : Plane × Plane), p ∈ OrderDual.ofDual s.val →
        a ≠ p.1 ∧ b ≠ p.2 ∧ dist b p.2 < dist a p.1) :
      ∃ t : S, t ≤ s ∧ (a, b) ∈ OrderDual.ofDual t.val := by
    obtain ⟨hallowed, hstrict⟩ := (hgraph s.val).1 s.property
    have ht : OrderDual.toDual (insert (a, b) (OrderDual.ofDual s.val)) ∈ S := by
      apply (hgraph _).2
      constructor
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨ha, hb, hab⟩
        · exact hallowed p hp
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp <;>
          rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (hpq rfl).elim
        · exact hnew q hq
        · obtain ⟨h₁, h₂, h₃⟩ := hnew p hp
          exact ⟨Ne.symm h₁, Ne.symm h₂, by simpa only [dist_comm] using h₃⟩
        · exact hstrict p hp q hq hpq
    exact ⟨⟨_, ht⟩, Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩
  have forward_dense (a : A) (s : S) :
      ∃ t : S, t ≤ s ∧ ∃ b, (a.val, b) ∈ OrderDual.ofDual t.val := by
    by_cases hm : ∃ b, (a.val, b) ∈ OrderDual.ofDual s.val
    · exact ⟨s, le_rfl, hm⟩
    have hnew (p : Plane × Plane) (hp : p ∈ OrderDual.ofDual s.val) : a.val ≠ p.1 := by
      intro he
      exact hm ⟨p.2, by rw [he]; exact hp⟩
    let U : Set Plane :=
      ⋂ p ∈ OrderDual.ofDual s.val, Metric.ball p.2 (dist a.val p.1) ∩ {p.2}ᶜ
    have hU : IsOpen U := isOpen_biInter_finset fun _ _ =>
      Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl
    obtain ⟨b₀, hb₀⟩ := hballs (OrderDual.ofDual s.val) a.val
      ((hgraph s.val).1 s.property).2 hnew
    have hU₀ : U.Nonempty := ⟨b₀, by simpa [U, and_comm] using hb₀⟩
    obtain ⟨b, hbU, hbR⟩ := (hforward a.val a.property).inter_open_nonempty U hU hU₀
    have hbp : ∀ p ∈ OrderDual.ofDual s.val, dist b p.2 < dist a.val p.1 ∧ b ≠ p.2 := by
      simpa [U] using hbU
    obtain ⟨t, hts, ht⟩ := adjoin s a.property hbR.1 hbR.2 fun p hp =>
      ⟨hnew p hp, (hbp p hp).2, (hbp p hp).1⟩
    exact ⟨t, hts, b, ht⟩
  have reverse_dense (b : B) (s : S) :
      ∃ t : S, t ≤ s ∧ ∃ a, (a, b.val) ∈ OrderDual.ofDual t.val := by
    by_cases hm : ∃ a, (a, b.val) ∈ OrderDual.ofDual s.val
    · exact ⟨s, le_rfl, hm⟩
    have hnew (p : Plane × Plane) (hp : p ∈ OrderDual.ofDual s.val) : b.val ≠ p.2 := by
      intro he
      exact hm ⟨p.1, by rw [he]; exact hp⟩
    let U : Set Plane := ⋂ p ∈ OrderDual.ofDual s.val, (Metric.closedBall p.1 (dist b.val p.2))ᶜ
    have hU : IsOpen U := isOpen_biInter_finset fun _ _ => Metric.isClosed_closedBall.isOpen_compl
    obtain ⟨a₀, ha₀⟩ := reverse_patch (OrderDual.ofDual s.val) b.val
    have hU₀ : U.Nonempty := ⟨a₀, by simpa [U, not_le] using ha₀⟩
    obtain ⟨a, haU, haR⟩ := (hreverse b.val b.property).inter_open_nonempty U hU hU₀
    have hap : ∀ p ∈ OrderDual.ofDual s.val, dist b.val p.2 < dist a p.1 := by
      simpa [U, not_le] using haU
    obtain ⟨t, hts, ht⟩ := adjoin s haR.1 b.property haR.2 fun p hp =>
      ⟨dist_pos.mp (dist_nonneg.trans_lt (hap p hp)), hnew p hp, hap p hp⟩
    exact ⟨t, hts, a, ht⟩
  let D : A ⊕ B → Set S
    | Sum.inl a => {s | ∃ b, (a.val, b) ∈ OrderDual.ofDual s.val}
    | Sum.inr b => {s | ∃ a, (a, b.val) ∈ OrderDual.ofDual s.val}
  have hsize : Cardinal.mk (A ⊕ B) ≤ ℵ₁ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, dense_card hA, dense_card hB,
      Cardinal.add_eq_max Cardinal.aleph0_lt_aleph_one.le, max_self]
  have hD (i : A ⊕ B) (s : S) : ∃ t ∈ D i, t ≤ s := by
    cases i with
    | inl a =>
      obtain ⟨t, hts, ht⟩ := forward_dense a s
      exact ⟨t, ht, hts⟩
    | inr b =>
      obtain ⟨t, hts, ht⟩ := reverse_dense b s
      exact ⟨t, ht, hts⟩
  obtain ⟨G, _, _, hdirected, hmeet⟩ := hMA S hchain (A ⊕ B) hsize D hD
  let GPair (a b : Plane) := ∃ s ∈ G, (a, b) ∈ OrderDual.ofDual s.val
  have hcommon {a b a' b' : Plane} (h₁ : GPair a b) (h₂ : GPair a' b')
      (hne : (a, b) ≠ (a', b')) :
      a ≠ a' ∧ b ≠ b' ∧ dist b b' < dist a a' := by
    obtain ⟨s, hs, hp⟩ := h₁
    obtain ⟨t, ht, hq⟩ := h₂
    obtain ⟨u, _, hus, hut⟩ := hdirected s hs t ht
    exact ((hgraph u.val).1 u.property).2 _ (hus hp) _ (hut hq) hne
  have htotal (a : A) : ∃ b : B, GPair a.val b.val := by
    obtain ⟨s, hs, b, hb⟩ := hmeet (.inl a)
    exact ⟨⟨b, (((hgraph s.val).1 s.property).1 _ hb).2.1⟩, s, hs, hb⟩
  have honto (b : B) : ∃ a : A, GPair a.val b.val := by
    obtain ⟨s, hs, a, ha⟩ := hmeet (.inr b)
    exact ⟨⟨a, (((hgraph s.val).1 s.property).1 _ ha).1⟩, s, hs, ha⟩
  choose f hf using htotal
  have hinj : Function.Injective f := by
    intro a a' he
    by_contra hne
    have hp : (a.val, (f a).val) ≠ (a'.val, (f a').val) :=
      fun h => hne (Subtype.ext (congrArg Prod.fst h))
    exact (hcommon (hf a) (hf a') hp).2.1 (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := honto b
    refine ⟨a, ?_⟩
    by_contra hne
    have hp : (a.val, (f a).val) ≠ (a.val, b.val) :=
      fun h => hne (Subtype.ext (congrArg Prod.snd h))
    exact (hcommon (hf a) ha hp).1 rfl
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro a a'
  change dist (f a).val (f a').val ≤ (↑(1 : NNReal) : ℝ) * dist a.val a'.val
  simp only [NNReal.coe_one, one_mul]
  by_cases he : a = a'
  · subst a'
    simp
  · have hp : (a.val, (f a).val) ≠ (a'.val, (f a').val) :=
      fun h => he (Subtype.ext (congrArg Prod.fst h))
    exact (hcommon (hf a) (hf a') hp).2.2.le

end OMA.R_mo_506354_R1
