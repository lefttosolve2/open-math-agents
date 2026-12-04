import OMAStatements.S_mo_262185
import Mathlib

-- Proof of pending statement mo-262185 (pull request 141469), verified faithful against
-- MathOverflow 262185: surjective Lie group homomorphism from a Lie group with countable
-- component group onto a connected Lie group maps the identity component onto the target.

open scoped Manifold ContDiff Pointwise
open TopologicalSpace Topology Set

namespace Mo262185Proof

lemma isClopen_subgroup_of_open_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) {W : Set G} (hW : IsOpen W)
    (hW_ne : W.Nonempty) (hWH : W ⊆ (H : Set G)) : IsClopen (H : Set G) := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hw₀H : w₀ ∈ H := hWH hw₀
  have hopen : IsOpen (H : Set G) := by
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have hmul : IsOpen ((fun x : G => (h * w₀⁻¹) * x) '' W) :=
      (Homeomorph.mulLeft (h * w₀⁻¹)).isOpenMap W hW
    refine Filter.mem_of_superset (hmul.mem_nhds ⟨w₀, hw₀, by simp⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact H.mul_mem (H.mul_mem hh (H.inv_mem hw₀H)) (hWH hw)
  have hclosed : IsClosed (H : Set G) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    have hmul : IsOpen ((fun x : G => (c * w₀⁻¹) * x) '' W) :=
      (Homeomorph.mulLeft (c * w₀⁻¹)).isOpenMap W hW
    refine Filter.mem_of_superset (hmul.mem_nhds ⟨w₀, hw₀, by simp⟩) ?_
    rintro _ ⟨w, hw, rfl⟩ hmem
    apply hc
    have hwH : w ∈ H := hWH hw
    have : c = (c * w₀⁻¹ * w) * w⁻¹ * w₀ := by group
    rw [this]
    exact H.mul_mem (H.mul_mem hmem (H.inv_mem hwH)) hw₀H
  exact ⟨hclosed, hopen⟩

lemma exists_compact_symm_nbhd_sub_cc {d : ℕ} {B : Type*} [Group B] [TopologicalSpace B]
    [T2Space B] [IsTopologicalGroup B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] :
    ∃ K : Set B, IsCompact K ∧ (1 : B) ∈ K ∧ (∀ x ∈ K, x⁻¹ ∈ K) ∧
      K ⊆ connectedComponent (1 : B) ∧ ∃ U : Set B, IsOpen U ∧ (1 : B) ∈ U ∧ U ⊆ K := by
  let φ := chartAt (EuclideanSpace ℝ (Fin d)) (1 : B)
  have h1s : (1 : B) ∈ φ.source := mem_chart_source _ 1
  have h1t : φ 1 ∈ φ.target := φ.map_source h1s
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ 1) h1t
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcball_sub : Metric.closedBall (φ 1) r ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  let K₀ : Set B := φ.symm '' Metric.closedBall (φ 1) r
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (φ 1) r).image_of_continuousOn (φ.continuousOn_symm.mono hcball_sub)
  have hK₀_conn : IsConnected K₀ :=
    ((convex_closedBall (φ 1) r).isConnected (Metric.nonempty_closedBall.mpr hr.le)).image _
      (φ.continuousOn_symm.mono hcball_sub)
  have h1_K₀ : (1 : B) ∈ K₀ := ⟨φ 1, Metric.mem_closedBall_self hr.le, φ.left_inv h1s⟩
  have hK₀_sub : K₀ ⊆ connectedComponent (1 : B) :=
    hK₀_conn.isPreconnected.subset_connectedComponent h1_K₀
  let K : Set B := K₀ ∪ K₀⁻¹
  have hK_comp : IsCompact K := hK₀_comp.union hK₀_comp.inv
  have h1_K : (1 : B) ∈ K := Or.inl h1_K₀
  have hK_symm : ∀ x ∈ K, x⁻¹ ∈ K := by
    rintro x (hx | hx)
    · exact Or.inr (by simpa using hx)
    · exact Or.inl (by simpa using hx)
  have hK_sub : K ⊆ connectedComponent (1 : B) := by
    rintro x (hx | hx)
    · exact hK₀_sub hx
    · have hx' : x⁻¹ ∈ connectedComponent (1 : B) := hK₀_sub (by simpa using hx)
      have hmem : (x⁻¹)⁻¹ ∈ Subgroup.connectedComponentOfOne B :=
        (Subgroup.connectedComponentOfOne B).inv_mem hx'
      rw [inv_inv] at hmem
      exact hmem
  let U : Set B := φ.source ∩ φ ⁻¹' Metric.ball (φ 1) r
  have hU_open : IsOpen U :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have h1_U : (1 : B) ∈ U := ⟨h1s, Metric.mem_ball_self hr⟩
  have hU_sub : U ⊆ K := by
    intro x hx
    refine Or.inl ⟨φ x, Metric.ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  exact ⟨K, hK_comp, h1_K, hK_symm, hK_sub, U, hU_open, h1_U, hU_sub⟩

def kpow {B : Type*} [Monoid B] (K : Set B) : ℕ → Set B
  | 0 => {1}
  | n + 1 => kpow K n * K

lemma kpow_compact {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {K : Set B} (hK : IsCompact K) : ∀ n, IsCompact (kpow K n)
  | 0 => isCompact_singleton
  | n + 1 => (kpow_compact hK n).mul hK

lemma kpow_sub_cc {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {K : Set B} (hK : K ⊆ connectedComponent (1 : B)) :
    ∀ n, kpow K n ⊆ connectedComponent (1 : B)
  | 0 => by
    rintro x rfl
    exact mem_connectedComponent
  | n + 1 => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (Subgroup.connectedComponentOfOne B).mul_mem (kpow_sub_cc hK n ha) (hK hb)

lemma kpow_mul_subset {B : Type*} [Monoid B] (K : Set B) (n : ℕ) :
    ∀ m, kpow K n * kpow K m ⊆ kpow K (n + m)
  | 0 => by
    rintro _ ⟨a, ha, b, rfl, rfl⟩
    simpa [kpow] using ha
  | m + 1 => by
    rintro _ ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    have hab : a * b ∈ kpow K (n + m) := kpow_mul_subset K n m ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [← mul_assoc]
    exact ⟨a * b, hab, c, hc, rfl⟩

lemma mul_kpow_eq {B : Type*} [Monoid B] (K : Set B) :
    ∀ n, K * kpow K n = kpow K (n + 1)
  | 0 => by
    ext x
    simp [kpow]
  | n + 1 => by
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      have hab : a * b ∈ kpow K (n + 1) := by
        rw [← mul_kpow_eq K n]
        exact ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [← mul_assoc]
      exact ⟨a * b, hab, c, hc, rfl⟩
    · rintro ⟨y, hy, c, hc, rfl⟩
      rw [← mul_kpow_eq K n] at hy
      rcases hy with ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [mul_assoc]
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, rfl⟩

lemma kpow_inv_mem {B : Type*} [Group B] {K : Set B} (hK : ∀ x ∈ K, x⁻¹ ∈ K) :
    ∀ n x, x ∈ kpow K n → x⁻¹ ∈ kpow K n
  | 0, x, hx => by
    rcases Set.mem_singleton_iff.mp hx with rfl
    simp [kpow]
  | n + 1, x, hx => by
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [mul_inv_rev]
    rw [← mul_kpow_eq K n]
    exact ⟨b⁻¹, hK b hb, a⁻¹, kpow_inv_mem hK n a ha, rfl⟩

end Mo262185Proof

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  classical
  have hψ_cont : Continuous ψ := hψ.continuous
  obtain ⟨K, hK_comp, h1_K, hK_symm, hK_sub, U, hU_open, h1_U, hU_sub⟩ :=
    Mo262185Proof.exists_compact_symm_nbhd_sub_cc (d := d) (B := B)
  let H₀ : Subgroup B :=
    { carrier := ⋃ n : ℕ, Mo262185Proof.kpow K n
      mul_mem' := by
        rintro a b ha hb
        rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
        rcases Set.mem_iUnion.mp hb with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨n + m, Mo262185Proof.kpow_mul_subset K n m ⟨a, hn, b, hm, rfl⟩⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 1⟩
      inv_mem' := by
        rintro a ha
        rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, Mo262185Proof.kpow_inv_mem hK_symm n a hn⟩ }
  have hU_H₀ : U ⊆ (H₀ : Set B) := fun x hx =>
    Set.mem_iUnion.mpr ⟨1, ⟨1, Set.mem_singleton 1, x, hU_sub hx, one_mul x⟩⟩
  have hH₀_clopen : IsClopen (H₀ : Set B) :=
    Mo262185Proof.isClopen_subgroup_of_open_subset H₀ hU_open ⟨1, h1_U⟩ hU_H₀
  have hcc_eq : connectedComponent (1 : B) = ⋃ n : ℕ, Mo262185Proof.kpow K n := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hxH
      obtain ⟨y, _, hy1, hy2⟩ := isPreconnected_connectedComponent (H₀ : Set B) (H₀ : Set B)ᶜ
        hH₀_clopen.2 hH₀_clopen.1.isOpen_compl (fun z _ => em _)
        ⟨1, mem_connectedComponent, H₀.one_mem⟩ ⟨x, hx, hxH⟩
      exact hy2 hy1
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact Mo262185Proof.kpow_sub_cc hK_sub n hn
  let B0 : Subgroup B := Subgroup.connectedComponentOfOne B
  let F : (B ⧸ B0) × ℕ → Set C :=
    fun p => ψ '' ((fun x : B => p.1.out * x) '' Mo262185Proof.kpow K p.2)
  have hF_closed : ∀ p, IsClosed (F p) := fun p =>
    (((Mo262185Proof.kpow_compact hK_comp p.2).image (continuous_mul_left p.1.out)).image
      hψ_cont).isClosed
  have hF_cover : (⋃ p : (B ⧸ B0) × ℕ, F p) = Set.univ := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨b, rfl⟩ := hsurj c
    let q : B ⧸ B0 := QuotientGroup.mk b
    have hmem : q.out⁻¹ * b ∈ connectedComponent (1 : B) := by
      change q.out⁻¹ * b ∈ B0
      rw [← QuotientGroup.eq]
      exact QuotientGroup.out_eq' q
    rw [hcc_eq] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
    refine ⟨(q, n), b, ⟨q.out⁻¹ * b, hn, by simp⟩, rfl⟩
  let φ := chartAt (EuclideanSpace ℝ (Fin e)) (1 : C)
  have h1s : (1 : C) ∈ φ.source := mem_chart_source _ 1
  have h1t : φ 1 ∈ φ.target := φ.map_source h1s
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ 1) h1t
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcball_sub : Metric.closedBall (φ 1) r ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  have : Nonempty ((B ⧸ B0) × ℕ) := ⟨(QuotientGroup.mk 1, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((B ⧸ B0) × ℕ)
  let E : ℕ → Set (EuclideanSpace ℝ (Fin e)) := fun n =>
    match n with
    | 0 => (Metric.ball (φ 1) r)ᶜ
    | k + 1 => Metric.closedBall (φ 1) r ∩ φ.symm ⁻¹' F (enum k)
  have hE_closed : ∀ n, IsClosed (E n) := by
    intro n
    cases n with
    | zero => exact Metric.isOpen_ball.isClosed_compl
    | succ k =>
      exact (φ.continuousOn_symm.mono hcball_sub).preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall (hF_closed (enum k))
  have hE_cover : (⋃ n : ℕ, E n) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hz : z ∈ Metric.ball (φ 1) r
    · have hmem : φ.symm z ∈ ⋃ p, F p := by rw [hF_cover]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨p, hp⟩
      obtain ⟨k, rfl⟩ := henum p
      exact ⟨k + 1, Metric.ball_subset_closedBall hz, hp⟩
    · exact ⟨0, hz⟩
  have hdense : Dense (⋃ n : ℕ, interior (E n)) :=
    dense_iUnion_interior_of_closed hE_closed hE_cover
  obtain ⟨z, hz_ball, hz_union⟩ :=
    hdense.inter_open_nonempty (Metric.ball (φ 1) r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  rcases Set.mem_iUnion.mp hz_union with ⟨n, hzn⟩
  cases n with
  | zero =>
    exact absurd hz_ball (interior_subset hzn)
  | succ k =>
    let V : Set (EuclideanSpace ℝ (Fin e)) := interior (E (k + 1)) ∩ Metric.ball (φ 1) r
    have hV_open : IsOpen V := isOpen_interior.inter Metric.isOpen_ball
    have hz_V : z ∈ V := ⟨hzn, hz_ball⟩
    have hV_sub_t : V ⊆ φ.target := (Set.inter_subset_right.trans Metric.ball_subset_closedBall).trans hcball_sub
    have hV_sub_pre : V ⊆ φ.symm ⁻¹' F (enum k) :=
      Set.inter_subset_left.trans (interior_subset.trans Set.inter_subset_right)
    let W₀ : Set C := φ.source ∩ φ ⁻¹' V
    have hW₀_open : IsOpen W₀ :=
      φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hV_open
    have hW₀_ne : W₀.Nonempty :=
      ⟨φ.symm z, φ.map_target (hV_sub_t hz_V), by
        change φ (φ.symm z) ∈ V
        rw [φ.right_inv (hV_sub_t hz_V)]
        exact hz_V⟩
    have hW₀_sub : W₀ ⊆ F (enum k) := by
      intro c hc
      have h1 : φ.symm (φ c) ∈ F (enum k) := hV_sub_pre hc.2
      rwa [φ.left_inv hc.1] at h1
    let H : Subgroup C := B0.map ψ
    let g : C := ψ (enum k).1.out
    let W : Set C := (fun x : C => g⁻¹ * x) '' W₀
    have hW_open : IsOpen W := (Homeomorph.mulLeft g⁻¹).isOpenMap W₀ hW₀_open
    have hW_ne : W.Nonempty := hW₀_ne.image _
    have hW_sub : W ⊆ (H : Set C) := by
      rintro _ ⟨c, hc, rfl⟩
      rcases hW₀_sub hc with ⟨b, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, Mo262185Proof.kpow_sub_cc hK_sub (enum k).2 hx, ?_⟩
      simp [g]
    have hH_clopen : IsClopen (H : Set C) :=
      Mo262185Proof.isClopen_subgroup_of_open_subset H hW_open hW_ne hW_sub
    have hH_univ : (H : Set C) = Set.univ := hH_clopen.eq_univ ⟨1, H.one_mem⟩
    have hH_eq : (H : Set C) = ψ '' connectedComponent (1 : B) := by
      rw [Subgroup.coe_map]
      rfl
    rwa [hH_eq] at hH_univ
