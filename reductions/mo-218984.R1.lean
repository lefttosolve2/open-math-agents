import OMAStatements.S_mo_218984

-- Credit: @para1lel

namespace OMA.R_mo_218984_R1

open Set Relation OMA.S_mo_218984
open scoped RealInnerProductSpace

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev CoverVertex {n : ℕ} (L : AddSubgroup (E n)) :=
  {a : ℕ × E n × ℤ // 0 < a.1 ∧ a.2.1 ∈ L ∧ q a.2.1 = 1 + (a.1 : ℝ) * (a.2.2 : ℝ)}

private abbrev coverBall {n : ℕ} {L : AddSubgroup (E n)} (a : CoverVertex L) : Set (E n) :=
  Metric.ball ((a.val.1 : ℝ)⁻¹ • a.val.2.1) (a.val.1 : ℝ)⁻¹

private abbrev Neighbor {n : ℕ} {L : AddSubgroup (E n)} (a d : CoverVertex L) : Prop :=
  (d.val.1 : ℝ) * (a.val.2.2 : ℝ) + (a.val.1 : ℝ) * (d.val.2.2 : ℝ) -
    b a.val.2.1 d.val.2.1 < 2

private noncomputable abbrev root {n : ℕ} (L : AddSubgroup (E n)) : CoverVertex L :=
  ⟨(1, 0, -1), Nat.one_pos, L.zero_mem, by norm_num [q]⟩

private theorem ball_overlap {n : ℕ} {x y : E n} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (Metric.ball x r ∩ Metric.ball y s).Nonempty ↔ dist x y < r + s := by
  refine ⟨Metric.dist_lt_add_of_nonempty_ball_inter_ball, fun hd ↦ ?_⟩
  let t := r / (r + s)
  have hrs : 0 < r + s := add_pos hr hs
  have ht : 0 < t := div_pos hr hrs
  have ht' : 1 - t = s / (r + s) := by
    dsimp [t]
    field_simp
    ring
  have hn : 0 ≤ 1 - t := ht' ▸ (div_nonneg hs.le hrs.le)
  refine ⟨AffineMap.lineMap x y t, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t * dist x y < t * (r + s) := mul_lt_mul_of_pos_left hd ht
      _ = r := div_mul_cancel₀ _ hrs.ne'
  · rw [Metric.mem_ball, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg hn, ht']
    calc
      s / (r + s) * dist x y < s / (r + s) * (r + s) :=
        mul_lt_mul_of_pos_left hd (div_pos hs hrs)
      _ = s := div_mul_cancel₀ _ hrs.ne'

private theorem pairing_eq {n : ℕ} (x y : E n) : b x y = 2 * ⟪x, y⟫ := by
  unfold b q
  rw [norm_add_sq_real]
  ring

private theorem neighbor_iff {n : ℕ} {L : AddSubgroup (E n)} (a d : CoverVertex L) :
    Neighbor a d ↔ (coverBall a ∩ coverBall d).Nonempty := by
  rcases a with ⟨⟨s, x, k⟩, hs, _, hx⟩
  rcases d with ⟨⟨t, y, l⟩, ht, _, hy⟩
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsi := inv_pos.mpr hs'
  have hti := inv_pos.mpr ht'
  change (t : ℝ) * (k : ℝ) + (s : ℝ) * (l : ℝ) - b x y < 2 ↔
    (Metric.ball ((s : ℝ)⁻¹ • x) (s : ℝ)⁻¹ ∩
      Metric.ball ((t : ℝ)⁻¹ • y) (t : ℝ)⁻¹).Nonempty
  rw [ball_overlap hsi hti, ← sq_lt_sq₀ dist_nonneg (add_nonneg hsi.le hti.le)]
  have he : (s : ℝ) * (t : ℝ) * (((s : ℝ)⁻¹ + (t : ℝ)⁻¹) ^ 2 -
      dist ((s : ℝ)⁻¹ • x) ((t : ℝ)⁻¹ • y) ^ 2) =
      2 - ((t : ℝ) * (k : ℝ) + (s : ℝ) * (l : ℝ) - b x y) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hsi.le, Real.norm_of_nonneg hti.le,
      real_inner_smul_left, real_inner_smul_right, pairing_eq, mul_pow, mul_pow]
    rw [show ‖x‖ ^ 2 = 1 + (s : ℝ) * (k : ℝ) from hx,
      show ‖y‖ ^ 2 = 1 + (t : ℝ) * (l : ℝ) from hy]
    field_simp [hs'.ne', ht'.ne']
    ring
  have hst : 0 < (s : ℝ) * (t : ℝ) := mul_pos hs' ht'
  calc
    _ ↔ 0 < 2 - ((t : ℝ) * (k : ℝ) + (s : ℝ) * (l : ℝ) - b x y) := sub_pos.symm
    _ ↔ _ := by rw [← he, mul_pos_iff_of_pos_left hst, sub_pos]

private theorem X_eq_union {n : ℕ} (L : AddSubgroup (E n)) :
    X L = ⋃ a : CoverVertex L, coverBall a := by
  ext z
  simp only [X, mem_iUnion]
  constructor
  · rintro ⟨s, hs, x, hx, ⟨k, hk, hmod⟩, hball⟩
    obtain ⟨k', hk'⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    have hq : q x = 1 + (s : ℝ) * (k' : ℝ) := by
      rw [hk, hk']
      push_cast
      rfl
    exact ⟨⟨(s, x, k'), hs, hx, hq⟩, hball⟩
  · rintro ⟨⟨⟨s, x, k⟩, hs, hx, hq⟩, hball⟩
    let j : ℤ := 1 + (s : ℤ) * k
    have hj : q x = (j : ℝ) := by
      dsimp [j]
      push_cast
      exact hq
    have hmod : j ≡ 1 [ZMOD (s : ℤ)] :=
      (Int.modEq_iff_add_fac.mpr ⟨k, rfl⟩).symm
    exact ⟨s, hs, x, hx, ⟨j, hj, hmod⟩, hball⟩

private theorem coverBall_subset {n : ℕ} {L : AddSubgroup (E n)} (a : CoverVertex L) :
    coverBall a ⊆ X L := by
  rw [X_eq_union]
  exact subset_iUnion coverBall a

private theorem center_mem {n : ℕ} {L : AddSubgroup (E n)} (a : CoverVertex L) :
    (a.val.1 : ℝ)⁻¹ • a.val.2.1 ∈ coverBall a := by
  have ha : 0 < (a.val.1 : ℝ) := by exact_mod_cast a.property.1
  exact Metric.mem_ball_self (inv_pos.mpr ha)

private theorem zero_mem_root_ball {n : ℕ} (L : AddSubgroup (E n)) : (0 : E n) ∈ coverBall (root L) := by
  simpa only [root, smul_zero] using center_mem (root L)

private theorem connected_iff_reachable {n : ℕ} (L : AddSubgroup (E n)) :
    IsConnected (X L) ↔ ∀ a : CoverVertex L, ReflTransGen Neighbor (root L) a := by
  classical
  let c : Set (E n) := connectedComponentIn (X L) 0
  have hz := coverBall_subset (root L) (zero_mem_root_ball L)
  have hb (a : CoverVertex L) : IsPreconnected (coverBall a) := (convex_ball _ _).isPreconnected
  constructor
  · intro hX a
    by_contra hna
    let U : Set (E n) := ⋃ v : {v : CoverVertex L // ReflTransGen Neighbor (root L) v}, coverBall v.val
    let V : Set (E n) := ⋃ v : {v : CoverVertex L // ¬ ReflTransGen Neighbor (root L) v}, coverBall v.val
    have hu : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hv : IsOpen V := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hUV : X L ⊆ U ∪ V := by
      intro z hz
      rw [X_eq_union, mem_iUnion] at hz
      obtain ⟨v, hv⟩ := hz
      by_cases h : ReflTransGen Neighbor (root L) v
      · exact Or.inl (mem_iUnion_of_mem ⟨v, h⟩ hv)
      · exact Or.inr (mem_iUnion_of_mem ⟨v, h⟩ hv)
    have hU : (X L ∩ U).Nonempty :=
      ⟨0, hz, mem_iUnion_of_mem ⟨root L, .refl⟩ (zero_mem_root_ball L)⟩
    have hV : (X L ∩ V).Nonempty :=
      ⟨_, coverBall_subset a (center_mem a), mem_iUnion_of_mem ⟨a, hna⟩ (center_mem a)⟩
    obtain ⟨z, _, hzU, hzV⟩ := hX.isPreconnected U V hu hv hUV hU hV
    obtain ⟨u, hzu⟩ := mem_iUnion.mp hzU
    obtain ⟨v, hzv⟩ := mem_iUnion.mp hzV
    exact v.property (u.property.tail ((neighbor_iff u.val v.val).mpr ⟨z, hzu, hzv⟩))
  · intro hall
    have hbc (a : CoverVertex L) (ha : ReflTransGen Neighbor (root L) a) : coverBall a ⊆ c := by
      induction ha with
      | refl => exact (hb _).subset_connectedComponentIn (zero_mem_root_ball L) (coverBall_subset _)
      | tail _ hstep ih =>
        obtain ⟨z, hzu, hzv⟩ := (neighbor_iff _ _).mp hstep
        have hSubset := (hb _).subset_connectedComponentIn hzv (coverBall_subset _)
        exact hSubset.trans (by
          change connectedComponentIn (X L) z ⊆ connectedComponentIn (X L) 0
          rw [connectedComponentIn_eq (ih hzu)])
    have hXc : X L ⊆ c := by
      rw [X_eq_union L]
      exact iUnion_subset fun a ↦ hbc a (hall a)
    have hEq : X L = c := hXc.antisymm (connectedComponentIn_subset _ _)
    rw [hEq]
    exact isConnected_connectedComponentIn_iff.mpr hz

/-- The zero numerator at denominator one can reach every other vertex at denominator one. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ L : AddSubgroup (E (8 * m)), IsMaximalIntegral L →
    ∀ a : CoverVertex L, a.val.1 = 1 → ReflTransGen Neighbor (root L) a

/-- Every lattice vertex is reachable from some vertex at denominator one. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ L : AddSubgroup (E (8 * m)), IsMaximalIntegral L →
    ∀ a : CoverVertex L, ∃ d : CoverVertex L, d.val.1 = 1 ∧ ReflTransGen Neighbor d a

theorem main : H1 → H2 → type_of% @OMA.S_mo_218984.main := by
  intro hBase hDesc m hm L hL
  apply (connected_iff_reachable L).mpr
  intro a
  obtain ⟨d, hd, hda⟩ := hDesc m hm L hL a
  exact (hBase m hm L hL d hd).trans hda

end OMA.R_mo_218984_R1