import OMAStatements.S_mo_234778
import Mathlib

-- Disproof. The smoothness index in the statement is the top element of `WithTop ℕ∞`, i.e. analytic.
-- Counterexample: M = (a universe lift of) EuclideanSpace ℝ (Fin 1), vertices = ℤ, faces = finsets
-- of integers with pairwise distances at most 1, affine simplex maps. A blurring would give an
-- analytic map which is constant near the vertex 0, hence constant, but which fixes the vertex 1.

open Set
open scoped Manifold

namespace OMA.D234778

open OMA.S_mo_234778

universe u v

abbrev E1 := EuclideanSpace ℝ (Fin 1)

abbrev M := ULift.{u} E1

abbrev V := ULift.{v} ℤ

noncomputable def ch : OpenPartialHomeomorph M.{u} E1 :=
  (Homeomorph.ulift : ULift.{u} E1 ≃ₜ E1).toOpenPartialHomeomorph

noncomputable instance instCS : ChartedSpace E1 M.{u} := ch.singletonChartedSpace rfl

instance instMan : IsManifold 𝓘(ℝ, E1) ⊤ M.{u} := ch.isManifold_singleton rfl

lemma cm_down : ContMDiff 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤ (ULift.down : M.{u} → E1) := by
  have h := contMDiffOn_chart (I := 𝓘(ℝ, E1)) (n := ⊤) (x := (ULift.up 0 : M.{u}))
  exact contMDiffOn_univ.1 h

lemma cm_up : ContMDiff 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤ (ULift.up : E1 → M.{u}) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, E1)) (n := ⊤) (x := (ULift.up 0 : M.{u}))
  exact contMDiffOn_univ.1 h

lemma mfd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] E1) (x v : W)
    (hd : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E1) (fun y => (ULift.up (L y) : M.{u})) x v = 0) : L v = 0 := by
  have hf : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E1) (fun y => (ULift.up (L y) : M.{u})) x :=
    ((cm_up.comp L.contMDiff).mdifferentiable (by simp)) x
  have hg : MDifferentiableAt 𝓘(ℝ, E1) 𝓘(ℝ, E1) (ULift.down : M.{u} → E1) (ULift.up (L x)) :=
    (cm_down.mdifferentiable (by simp)) _
  have hc := mfderiv_comp x hg hf
  have h1 : ((ULift.down : M.{u} → E1) ∘ fun y => (ULift.up (L y) : M.{u})) = ⇑L := rfl
  rw [h1, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  have h2 := DFunLike.congr_fun hc v
  refine h2.trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, E1) (ULift.down : M.{u} → E1) (ULift.up (L x))) hd).trans
    ?_
  exact map_zero _

def face (s : Finset V.{v}) : Prop := ∀ a ∈ s, ∀ b ∈ s, a.down ≤ b.down + 1

def faces : Set (Finset V.{v}) := {s | face s}

noncomputable def ext0 (s : Finset V.{v}) (x : ↥s → ℝ) (j : V.{v}) : ℝ :=
  if h : j ∈ s then x ⟨j, h⟩ else 0

lemma sum_ext0 {s t : Finset V.{v}} (hst : s ⊆ t) (x : ↥s → ℝ) (w : V.{v} → ℝ) :
    ∑ j ∈ t, ext0 s x j * w j = ∑ i : ↥s, x i * w i := by
  rw [← Finset.sum_subset hst (fun j _ hj => by simp [ext0, hj])]
  rw [← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro i _
  simp [ext0, i.2]

lemma key {s : Finset V.{v}} (hs : face s) (x : ↥s → ℝ) (i0 : ↥s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∑ i : ↥s, x i * ((i.1.down : ℝ) - (i0.1.down : ℝ)) = ε * (∑ i : ↥s, x i - x i0) := by
  by_cases hA : (ULift.up (i0.1.down + 1) : V.{v}) ∈ s
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h1 : ∀ i : ↥s, x i * ((i.1.down : ℝ) - (i0.1.down : ℝ))
        = x i - (if i = i0 then x i0 else 0) := by
      intro i
      have h2 : i0.1.down + 1 ≤ i.1.down + 1 := hs _ hA _ i.2
      have h3 := hs _ i.2 _ i0.2
      by_cases hi : i = i0
      · subst hi; simp
      · have h4 : i.1.down ≠ i0.1.down := fun h => hi (Subtype.ext (ULift.down_injective h))
        have h5 : i.1.down = i0.1.down + 1 := by omega
        rw [if_neg hi, h5]; push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]
    simp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 : ∀ i : ↥s, x i * ((i.1.down : ℝ) - (i0.1.down : ℝ))
        = (if i = i0 then x i0 else 0) - x i := by
      intro i
      have h2 := hs _ i0.2 _ i.2
      have h3 := hs _ i.2 _ i0.2
      by_cases hi : i = i0
      · subst hi; simp
      · have h4 : i.1.down ≠ i0.1.down := fun h => hi (Subtype.ext (ULift.down_injective h))
        have h5 : i.1.down ≠ i0.1.down + 1 := fun h => hA (by
          have h7 : (i : V.{v}) = ULift.up (i0.1.down + 1) := ULift.down_injective h
          rw [← h7]; exact i.2)
        have h6 : i.1.down = i0.1.down - 1 := by omega
        rw [if_neg hi, h6]; push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]
    simp

lemma ker_zero {s : Finset V.{v}} (hs : face s) (x : ↥s → ℝ) (h0 : ∑ i : ↥s, x i = 0)
    (h1 : ∑ i : ↥s, x i * (i.1.down : ℝ) = 0) (i0 : ↥s) : x i0 = 0 := by
  obtain ⟨ε, hε, hk⟩ := key hs x i0
  have h2 : ∑ i : ↥s, x i * ((i.1.down : ℝ) - (i0.1.down : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, h1]; simp
  rw [h2, h0] at hk
  rcases hε with rfl | rfl <;> linarith

lemma coord_eq {s : Finset V.{v}} (hs : face s) (x : ↥s → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i : ↥s, x i = 1) (i0 : ↥s) :
    x i0 = 1 - |∑ i : ↥s, x i * (i.1.down : ℝ) - (i0.1.down : ℝ)| := by
  obtain ⟨ε, hε, hk⟩ := key hs x i0
  have h2 : ∑ i : ↥s, x i * ((i.1.down : ℝ) - (i0.1.down : ℝ))
      = ∑ i : ↥s, x i * (i.1.down : ℝ) - (i0.1.down : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx1]; simp
  have h3 : x i0 ≤ 1 := by
    rw [← hx1]; exact Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_univ i0)
  rw [← h2, hk, hx1]
  rcases hε with rfl | rfl
  · rw [one_mul, abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

lemma far {t : Finset V.{v}} (ht : face t) (y : ↥t → ℝ) (hy0 : ∀ i, 0 ≤ y i)
    (hy1 : ∑ i : ↥t, y i = 1) (j : V.{v}) (hj : j ∉ t) :
    1 ≤ |∑ i : ↥t, y i * (i.1.down : ℝ) - (j.down : ℝ)| := by
  have h2 : ∑ i : ↥t, y i * (i.1.down : ℝ) - (j.down : ℝ)
      = ∑ i : ↥t, y i * ((i.1.down : ℝ) - (j.down : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy1]; simp
  rw [h2]
  by_cases hA : ∀ i ∈ t, j.down + 1 ≤ i.down
  · have h3 : (1 : ℝ) ≤ ∑ i : ↥t, y i * ((i.1.down : ℝ) - (j.down : ℝ)) := by
      rw [← hy1]
      apply Finset.sum_le_sum
      intro i _
      have h4 : (j.down : ℝ) + 1 ≤ (i.1.down : ℝ) := by exact_mod_cast hA i i.2
      nlinarith [hy0 i]
    exact h3.trans (le_abs_self _)
  · have hB : ∀ i ∈ t, i.down + 1 ≤ j.down := by
      obtain ⟨i1, hi1, h1⟩ : ∃ i1 ∈ t, ¬ (j.down + 1 ≤ i1.down) := by
        by_contra hcon
        exact hA (fun i hi => by
          by_contra h
          exact hcon ⟨i, hi, h⟩)
      intro i hi
      have h5 := ht i hi i1 hi1
      have h6 : i.down ≠ j.down := fun h => hj (by rw [← ULift.down_injective h]; exact hi)
      have h7 : i1.down ≠ j.down := fun h => hj (by rw [← ULift.down_injective h]; exact hi1)
      omega
    have h3 : ∑ i : ↥t, y i * ((i.1.down : ℝ) - (j.down : ℝ)) ≤ -1 := by
      rw [← hy1, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h4 : (i.1.down : ℝ) + 1 ≤ (j.down : ℝ) := by exact_mod_cast hB i i.2
      nlinarith [hy0 i]
    rw [abs_of_nonpos (by linarith)]; linarith

noncomputable def G (s : Finset V.{v}) : Coordinates V.{v} s →L[ℝ] ℝ :=
  ∑ i : ↥s, ((i.1.down : ℝ)) • (EuclideanSpace.proj i : EuclideanSpace ℝ ↥s →L[ℝ] ℝ)

lemma G_apply (s : Finset V.{v}) (x : Coordinates V.{v} s) :
    G s x = ∑ i : ↥s, x i * (i.1.down : ℝ) := by
  simp [G, mul_comm]

noncomputable def Φ : ℝ →L[ℝ] E1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

lemma Φ_apply0 (r : ℝ) : (Φ r) 0 = r := by simp [Φ]

lemma Φ_eta (q : E1) : Φ (q 0) = q := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [Φ]

noncomputable def F (s : Finset V.{v}) : Coordinates V.{v} s →L[ℝ] E1 := Φ.comp (G s)

noncomputable def f (s : Finset V.{v}) : Coordinates V.{v} s → M.{u} := fun x => ULift.up (F s x)

lemma f_apply0 (s : Finset V.{v}) (x : Coordinates V.{v} s) :
    (f.{u, v} s x).down 0 = ∑ i : ↥s, x i * (i.1.down : ℝ) := by
  show (Φ (G s x)) 0 = _
  rw [Φ_apply0, G_apply]

lemma mem_img (s : Finset V.{v}) (q : M.{u}) :
    q ∈ f.{u, v} s '' simplex s ↔
      ∃ x ∈ simplex s, ∑ i : ↥s, x i * (i.1.down : ℝ) = q.down 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (f_apply0.{u, v} s x).symm⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    apply ULift.down_injective
    show Φ (G s x) = q.down
    rw [G_apply, h, Φ_eta]

lemma faceMap_apply {s t : Finset V.{v}} (x : Coordinates V.{v} s) (i : ↥t) :
    (faceMap x : Coordinates V.{v} t) i = ext0 s (fun i => x i) i := by
  simp [faceMap, ext0]

lemma sum_faceMap {s t : Finset V.{v}} (hst : s ⊆ t) (x : Coordinates V.{v} s) (w : V.{v} → ℝ) :
    ∑ i : ↥t, (faceMap x : Coordinates V.{v} t) i * w i = ∑ i : ↥s, x i * w i := by
  rw [← sum_ext0 hst (fun i => x i) w, ← Finset.sum_coe_sort t]
  apply Finset.sum_congr rfl
  intro i _
  rw [faceMap_apply]

lemma faceMap_mem {s t : Finset V.{v}} (hst : s ⊆ t) (x : Coordinates V.{v} s)
    (hx : x ∈ simplex s) : (faceMap x : Coordinates V.{v} t) ∈ simplex t := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [faceMap_apply]
    unfold ext0
    split_ifs
    · exact hx.1 _
    · exact le_rfl
  · have h1 := sum_faceMap hst x (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    exact hx.2

lemma img_single (k : ℤ) (q : M.{u}) :
    q ∈ f.{u, v} {ULift.up k} '' simplex {ULift.up k} ↔ q = ULift.up (Φ (k : ℝ)) := by
  rw [mem_img]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have h1 : ∀ i : ↥({ULift.up k} : Finset V.{v}), x i * (i.1.down : ℝ) = x i * (k : ℝ) :=
      fun i => by rw [Finset.mem_singleton.1 i.2]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, hx.2, one_mul] at hxq
    apply ULift.down_injective
    show q.down = Φ (k : ℝ)
    rw [hxq, Φ_eta]
  · rintro rfl
    refine ⟨WithLp.toLp 2 (fun _ => 1), ⟨fun i => by simp, ?_⟩, ?_⟩
    · simp
    · show _ = (Φ (k : ℝ)) 0
      rw [Φ_apply0]
      have h1 := Finset.sum_coe_sort ({ULift.up k} : Finset V.{v}) (fun j => (1 : ℝ) * (j.down : ℝ))
      simp only [Finset.sum_singleton] at h1
      simpa using h1

theorem tri : IsSmoothTriangulation (n := 1) (M := M.{u}) (V := V.{v}) faces f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t hts a ha b hb
    exact hs a (hts ha) b (hts hb)
  · intro s hs
    refine ⟨univ, isOpen_univ, subset_univ _, ?_, ?_, ?_⟩
    · exact (cm_up.comp (F s).contMDiff).contMDiffOn
    · intro x hx y hy hxy
      have h1 : ∑ i : ↥s, x i * (i.1.down : ℝ) = ∑ i : ↥s, y i * (i.1.down : ℝ) := by
        rw [← f_apply0.{u, v}, ← f_apply0.{u, v}, hxy]
      ext i
      have h2 := ker_zero hs (fun i => x i - y i)
        (by rw [Finset.sum_sub_distrib, hx.2, hy.2]; simp)
        (by simp only [sub_mul, Finset.sum_sub_distrib, h1]; simp) i
      simp only at h2
      linarith
    · intro x hx v hv hd
      have hd' : F s v = 0 := mfd (F s) x v hd
      have h1 : ∑ i : ↥s, v i * (i.1.down : ℝ) = 0 := by
        rw [← G_apply, ← Φ_apply0 (G s v)]
        show (F s v) 0 = 0
        rw [hd']; rfl
      ext i
      exact ker_zero hs (fun i => v i) hv h1 i
  · intro s hs t ht hst x hx
    apply ULift.down_injective
    show Φ (G t (faceMap x)) = Φ (G s x)
    rw [G_apply, G_apply, sum_faceMap hst x (fun j => (j.down : ℝ))]
  · intro s hs t ht
    ext q
    simp only [mem_inter_iff, mem_img]
    constructor
    · rintro ⟨⟨x, hx, hxq⟩, ⟨y, hy, hyq⟩⟩
      have hvan : ∀ i : ↥s, (i : V.{v}) ∉ t → x i = 0 := by
        intro i hi
        have h1 := coord_eq hs (fun i => x i) hx.1 hx.2 i
        have h2 := far ht (fun i => y i) hy.1 hy.2 i hi
        simp only at h1 h2
        rw [hyq] at h2
        rw [hxq] at h1
        have h3 := hx.1 i
        linarith
      let z : Coordinates V.{v} (s ∩ t) :=
        WithLp.toLp 2 (fun i => x ⟨i.1, Finset.mem_of_mem_inter_left i.2⟩)
      have hzx : ∀ w : V.{v} → ℝ, ∑ i : ↥(s ∩ t), z i * w i = ∑ i : ↥s, x i * w i := by
        intro w
        rw [← sum_ext0 Finset.inter_subset_left (fun i => z i) w,
          ← sum_ext0 (Finset.Subset.refl s) (fun i => x i) w]
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        by_cases hjt : j ∈ t
        · simp [ext0, hj, hjt, z]
        · simp only [ext0, hj, Finset.mem_inter, hjt, and_false, dite_false, dite_true]
          exact (hvan ⟨j, hj⟩ hjt).symm
      refine ⟨z, ⟨fun i => hx.1 _, ?_⟩, ?_⟩
      · have h1 := hzx (fun _ => 1)
        simp only [mul_one] at h1
        rw [h1]; exact hx.2
      · exact (hzx (fun j => (j.down : ℝ))).trans hxq
    · rintro ⟨z, hz, hzq⟩
      refine ⟨⟨faceMap z, faceMap_mem Finset.inter_subset_left z hz, ?_⟩,
        ⟨faceMap z, faceMap_mem Finset.inter_subset_right z hz, ?_⟩⟩
      · exact (sum_faceMap Finset.inter_subset_left z (fun j => (j.down : ℝ))).trans hzq
      · exact (sum_faceMap Finset.inter_subset_right z (fun j => (j.down : ℝ))).trans hzq
  · apply eq_univ_of_forall
    intro q
    rw [mem_iUnion]
    have hk1 := Int.floor_le (q.down 0)
    have hk2 := Int.lt_floor_add_one (q.down 0)
    have hne : (ULift.up ⌊q.down 0⌋ : V.{v}) ≠ ULift.up (⌊q.down 0⌋ + 1) :=
      ULift.up_injective.ne (by omega)
    have hface : face ({ULift.up ⌊q.down 0⌋, ULift.up (⌊q.down 0⌋ + 1)} : Finset V.{v}) := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp only <;> omega
    refine ⟨⟨{ULift.up ⌊q.down 0⌋, ULift.up (⌊q.down 0⌋ + 1)}, hface⟩, ?_⟩
    rw [mem_img]
    refine ⟨WithLp.toLp 2 (fun i => if i.1.down = ⌊q.down 0⌋ then 1 - (q.down 0 - ⌊q.down 0⌋)
      else q.down 0 - ⌊q.down 0⌋), ⟨?_, ?_⟩, ?_⟩
    · intro i
      simp only [PiLp.toLp_apply]
      split_ifs <;> linarith
    · simp only [PiLp.toLp_apply]
      rw [Finset.sum_coe_sort ({ULift.up ⌊q.down 0⌋, ULift.up (⌊q.down 0⌋ + 1)} : Finset V.{v})
        (fun j => if j.down = ⌊q.down 0⌋ then 1 - (q.down 0 - ⌊q.down 0⌋)
          else q.down 0 - ⌊q.down 0⌋)]
      rw [Finset.sum_pair hne]
      dsimp only
      rw [if_pos rfl, if_neg (by omega)]
      ring
    · simp only [PiLp.toLp_apply]
      rw [Finset.sum_coe_sort ({ULift.up ⌊q.down 0⌋, ULift.up (⌊q.down 0⌋ + 1)} : Finset V.{v})
        (fun j => (if j.down = ⌊q.down 0⌋ then 1 - (q.down 0 - ⌊q.down 0⌋)
          else q.down 0 - ⌊q.down 0⌋) * (j.down : ℝ))]
      rw [Finset.sum_pair hne]
      dsimp only
      rw [if_pos rfl, if_neg (by omega)]
      push_cast
      ring
  · intro q
    refine ⟨{q' : M.{u} | |q'.down 0 - q.down 0| < 1}, ?_, ?_⟩
    · have hc : Continuous (fun q' : M.{u} => |q'.down 0 - q.down 0|) := by fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
    · apply Set.Finite.subset
        (s := {s : ↥faces.{v} | s.val ∈
          ((Finset.Icc (⌊q.down 0⌋ - 2) (⌊q.down 0⌋ + 3)).image ULift.up).powerset})
      · exact Set.Finite.preimage Subtype.val_injective.injOn (Finset.finite_toSet _)
      · rintro ⟨s, hs⟩ ⟨q', hq', hq'2⟩
        rw [mem_img] at hq'
        obtain ⟨x, hx, hxq⟩ := hq'
        show s ∈ ((Finset.Icc (⌊q.down 0⌋ - 2) (⌊q.down 0⌋ + 3)).image ULift.up).powerset
        rw [Finset.mem_powerset]
        intro i hi
        have h1 := coord_eq hs (fun i => x i) hx.1 hx.2 ⟨i, hi⟩
        have h2 := hx.1 ⟨i, hi⟩
        simp only at h1
        rw [hxq] at h1
        have hk1 := Int.floor_le (q.down 0)
        have hk2 := Int.lt_floor_add_one (q.down 0)
        have h3 : |q'.down 0 - (i.down : ℝ)| ≤ 1 := by linarith
        rw [abs_le] at h3
        have hq3 : |q'.down 0 - q.down 0| < 1 := hq'2
        rw [abs_lt] at hq3
        refine Finset.mem_image.2 ⟨i.down, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
        · have h4 : ((⌊q.down 0⌋ - 2 : ℤ) : ℝ) < (i.down : ℝ) := by push_cast; linarith
          exact_mod_cast h4.le
        · have h4 : (i.down : ℝ) < ((⌊q.down 0⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h4.le

end OMA.D234778

open OMA.D234778 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234778.main) := by
  intro H
  obtain ⟨h, hsm, -, -, hnear⟩ := H 1 M V faces f tri
  have hg : ContMDiff 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤ (fun x : E1 => (h (1, ULift.up x)).down) := by
    have h1 : ContMDiff 𝓘(ℝ, E1) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1)) ⊤
        (fun x : E1 => ((1 : ℝ), (ULift.up x : M))) :=
      contMDiff_const.prodMk cm_up
    have h2 : ContMDiffOn 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤
        (h ∘ fun x : E1 => ((1 : ℝ), (ULift.up x : M))) univ :=
      hsm.comp h1.contMDiffOn (fun x _ => ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩)
    exact cm_down.comp (contMDiffOn_univ.1 h2)
  have han : AnalyticOnNhd ℝ (fun x : E1 => (h (1, ULift.up x)).down) univ :=
    (contMDiff_iff_contDiff.1 hg).analyticOnNhd
  have hf0 : face {ULift.up 0} := by
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    dsimp only
    omega
  have hf1 : face {ULift.up 1} := by
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    dsimp only
    omega
  obtain ⟨U0, hU0, hsub0, hmap0⟩ := hnear {ULift.up 0} hf0
  obtain ⟨U1, hU1, hsub1, hmap1⟩ := hnear {ULift.up 1} hf1
  have hc0 : ∀ x ∈ U0, h (1, x) = ULift.up (Φ ((0 : ℤ) : ℝ)) :=
    fun x hx => (img_single 0 _).1 (hmap0 hx)
  have hΦ0 : (ULift.up (Φ ((0 : ℤ) : ℝ)) : M) ∈ U0 := hsub0 ((img_single 0 _).2 rfl)
  have hev : (fun x : E1 => (h (1, ULift.up x)).down) =ᶠ[nhds (Φ ((0 : ℤ) : ℝ))]
      (fun _ => Φ ((0 : ℤ) : ℝ)) := by
    have hopen : IsOpen (ULift.up ⁻¹' U0 : Set E1) := hU0.preimage continuous_uliftUp
    refine Filter.eventually_of_mem (hopen.mem_nhds hΦ0) ?_
    intro x hx
    show (h (1, ULift.up x)).down = _
    rw [hc0 _ hx]
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ _) hev
  have h1 : (h (1, ULift.up (Φ ((1 : ℤ) : ℝ)))).down = Φ ((0 : ℤ) : ℝ) := heq (mem_univ _)
  have h2 : h (1, ULift.up (Φ ((1 : ℤ) : ℝ))) = ULift.up (Φ ((1 : ℤ) : ℝ)) :=
    (img_single 1 _).1 (hmap1 (hsub1 ((img_single 1 _).2 rfl)))
  rw [h2] at h1
  have h3 := congrArg (fun q : E1 => q 0) h1
  simp only [Φ_apply0] at h3
  norm_num at h3
