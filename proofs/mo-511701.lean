import OMAStatements.S_mo_511701

namespace TripodExample
open OMA.S_mo_511701 Set Filter NNReal
universe u

abbrev carrier : Set (ℝ × ℝ) := {z | ((0 ≤ z.2 ∧ z.1 = z.2) ∨ (0 ≤ z.2 ∧ z.1 = -z.2)) ∨ (z.2 ≤ 0 ∧ z.1 = 0)}
abbrev T := ULift.{u} ↥carrier

lemma closed_carrier : IsClosed carrier := by
  change IsClosed (({z : ℝ × ℝ | 0 ≤ z.2} ∩ {z | z.1 = z.2}) ∪
    ({z | 0 ≤ z.2} ∩ {z | z.1 = -z.2}) ∪ ({z | z.2 ≤ 0} ∩ {z | z.1 = 0}))
  exact ((isClosed_le continuous_const continuous_snd).inter (isClosed_eq continuous_fst continuous_snd)).union
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_eq continuous_fst continuous_snd.neg)) |>.union
    ((isClosed_le continuous_snd continuous_const).inter (isClosed_eq continuous_fst continuous_const))

noncomputable instance : MetricSpace T.{u} := MetricSpace.induced ULift.down ULift.down_injective inferInstance

lemma down_isom : Isometry (ULift.down : T.{u} → ↥carrier) := Isometry.of_dist_eq (fun _ _ => rfl)

instance : LocallyCompactSpace T.{u} := by
  let : LocallyCompactSpace ↥carrier := closed_carrier.locallyCompactSpace
  have hc : Topology.IsClosedEmbedding (ULift.down : T.{u} → ↥carrier) :=
    ⟨down_isom.isEmbedding, by rw [ULift.down_surjective.range_eq]; exact isClosed_univ⟩
  exact hc.locallyCompactSpace

noncomputable def node (i : Fin 3) (r : ℝ) : T.{u} := by
  let v := max r 0
  have hv : 0 ≤ v := le_max_right _ _
  exact ULift.up (if i = 0 then ⟨(v,v), Or.inl (Or.inl ⟨hv,rfl⟩)⟩ else if i = 1 then
    ⟨(-v,v), Or.inl (Or.inr ⟨hv,rfl⟩)⟩ else ⟨(0,-v), Or.inr ⟨neg_nonpos.mpr hv,rfl⟩⟩)

lemma repr (x : T.{u}) : ∃ (i : Fin 3) (r : ℝ), 0 ≤ r ∧ x = node i r := by
  rcases x with ⟨⟨⟨a,b⟩, hx⟩⟩
  change ((0 ≤ b ∧ a = b) ∨ (0 ≤ b ∧ a = -b)) ∨ (b ≤ 0 ∧ a = 0) at hx
  rcases hx with (⟨hb,ha⟩ | ⟨hb,ha⟩) | ⟨hb,ha⟩ <;> subst a
  · refine ⟨0,b,hb, ULift.down_injective (Subtype.ext ?_)⟩
    simp [node, max_eq_left hb]
  · refine ⟨1,b,hb, ULift.down_injective (Subtype.ext ?_)⟩
    norm_num [node, max_eq_left hb]
  · have h : 0 ≤ -b := by linarith
    refine ⟨2,-b,h, ULift.down_injective (Subtype.ext ?_)⟩
    simp [node, max_eq_left h, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

noncomputable def root : T.{u} := node 0 0

lemma node_zero (i : Fin 3) : node.{u} i 0 = root := by
  apply ULift.down_injective
  apply Subtype.ext
  simp [node, root] <;> split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
lemma node_dist (i j : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (node.{u} i r) (node j s) = if i = j then |r-s| else r+s := by
  rw [← down_isom.dist_eq, Subtype.dist_eq, Prod.dist_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [node, max_eq_left hr, max_eq_left hs, Real.dist_eq, Fin.isValue] <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide] <;>
    simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

lemma root_dist (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) : dist (node.{u} i r) root = r := by
  rw [← node_zero i, node_dist _ _ hr le_rfl, if_pos rfl, sub_zero, abs_of_nonneg hr]

noncomputable def walk (i j : Fin 3) (z : ℝ) : T.{u} :=
  if 0 ≤ z then node i z else node j (-z)

lemma walk_isom (i j : Fin 3) (hij : i ≠ j) : Isometry (walk.{u} i j) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  unfold walk
  split_ifs with hx hy hy
  · rw [node_dist _ _ hx hy, if_pos rfl]
  · rw [node_dist _ _ hx (by linarith), if_neg hij, abs_of_nonneg (by linarith)]
    ring
  · rw [node_dist _ _ (by linarith) hy, if_neg (Ne.symm hij), abs_of_nonpos (by linarith)]
    ring
  · rw [node_dist _ _ (by linarith) (by linarith), if_pos rfl, ← abs_neg (x-y)]
    congr 1
    ring

lemma length : IsLengthSpace T.{u} := by
  intro x y
  apply le_antisymm
  · apply le_iInf
    intro γ
    have h := eVariationOn.edist_le (f := γ.extend) (s := Icc (0 : ℝ) 1)
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    simpa using h
  · have hline : ∃ (f : ℝ → T.{u}) (a b : ℝ), Isometry f ∧ f a = x ∧ f b = y := by
      obtain ⟨i,r,hr,rfl⟩ := repr x
      obtain ⟨j,s,hs,rfl⟩ := repr y
      have hchoose : ∀ i : Fin 3, ∃ k : Fin 3, i ≠ k := by
        intro i
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      by_cases h : i = j
      · subst j
        obtain ⟨k,hk⟩ := hchoose i
        exact ⟨walk i k,r,s,walk_isom _ _ hk,if_pos hr,if_pos hs⟩
      · refine ⟨walk i j,r,-s,walk_isom _ _ h,if_pos hr,?_⟩
        rcases eq_or_lt_of_le hs with rfl | hs'
        · simp [walk, node_zero]
        · rw [walk, if_neg (show ¬ 0 ≤ -s by linarith), neg_neg]
    obtain ⟨f,a,b,hf,ha,hb⟩ := hline
    let F : ℝ → T.{u} := fun t => f (a + (b-a)*t)
    have hF : Continuous F := hf.continuous.comp (by fun_prop)
    let γ : Path x y := ⟨⟨fun t => F t, hF.comp continuous_subtype_val⟩,
      by simpa [F] using ha, by simpa [F, add_sub_cancel] using hb⟩
    have heq : EqOn γ.extend F (Icc 0 1) := fun _ ht => γ.extend_apply ht
    refine (iInf_le _ γ).trans ?_
    rw [eVariationOn.congr heq]
    let C : NNReal := Real.toNNReal |b-a|
    have hC : (C : ℝ) = |b-a| := Real.coe_toNNReal _ (abs_nonneg _)
    have hLip : LipschitzWith C F := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [F, hf.dist_eq, Real.dist_eq, hC]
      rw [← abs_mul]
      apply le_of_eq
      congr 1
      ring
    have hle := hLip.lipschitzOnWith.comp_eVariationOn_le (g := id)
      (s := Icc (0 : ℝ) 1) (t := univ) (mapsTo_univ _ _)
    simp only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hle
    have hxy : edist x y = (C : ENNReal) := by
      rw [← ha, ← hb, hf.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm a b,
        ← hC, ENNReal.ofReal_coe_nnreal]
    exact hxy ▸ hle

lemma side_dist {p : T.{u}} {L : ℝ} {γ : ℝ → T.{u}} (h : IsHingeSide p L γ)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : dist (γ s) (γ t) = |s-t| :=
  h.2.2.dist_eq ⟨s,hs⟩ ⟨t,ht⟩

lemma side_base {p : T.{u}} {L : ℝ} {γ : ℝ → T.{u}} (h : IsHingeSide p L γ)
    {t : ℝ} (ht : t ∈ Icc 0 L) : dist (γ t) p = t := by
  rw [← h.2.1, side_dist h ht ⟨le_rfl,h.1.le⟩, sub_zero, abs_of_nonneg ht.1]

lemma from_root {L : ℝ} {γ : ℝ → T.{u}} (h : IsHingeSide root L γ) :
    ∃ i : Fin 3, ∀ t ∈ Ioc 0 L, γ t = node i t := by
  obtain ⟨i,r,hr,hi⟩ := repr (γ L)
  have hrL : r = L := by rw [← side_base h ⟨h.1.le,le_rfl⟩, hi, root_dist _ hr]
  subst r
  refine ⟨i,?_⟩
  intro t ht
  obtain ⟨j,s,hs,hj⟩ := repr (γ t)
  have hst : s = t := by rw [← side_base h ⟨ht.1.le,ht.2⟩, hj, root_dist _ hs]
  subst s
  have he := side_dist h ⟨ht.1.le,ht.2⟩ ⟨h.1.le,le_rfl⟩
  rw [hi,hj,node_dist _ _ hs h.1.le,abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
  split_ifs at he with hh
  · simpa only [hh] using hj
  · exact False.elim (by linarith [ht.1])

lemma in_branch {k : Fin 3} {r L : ℝ} {γ : ℝ → T.{u}} (hr : 0 < r)
    (h : IsHingeSide (node k r) L γ) :
    ∃ b : Bool, ∀ t ∈ Ioc 0 L, t < r → γ t = node k (if b then r+t else r-t) := by
  have hloc : ∀ t ∈ Ioc 0 L, t < r → γ t = node k (r+t) ∨ γ t = node k (r-t) := by
    intro t ht htr
    obtain ⟨i,s,hs,hi⟩ := repr (γ t)
    have he := side_base h (t := t) ⟨ht.1.le,ht.2⟩
    rw [hi, node_dist _ _ hs hr.le] at he
    split_ifs at he with hh
    · subst i
      rcases le_total 0 (s-r) with hp | hn
      · rw [abs_of_nonneg hp] at he
        exact Or.inl (by rw [hi, show s = r+t by linarith])
      · rw [abs_of_nonpos hn] at he
        exact Or.inr (by rw [hi, show s = r-t by linarith])
    · exact False.elim (by linarith)
  have hnot : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 L, t < r →
      γ s = node k (r+s) → γ t = node k (r-t) → False := by
    intro s hs t ht htr h₁ h₂
    have hd := side_dist h (s := s) (t := t) ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩
    rw [h₁,h₂,node_dist _ _ (by linarith [hs.1]) (by linarith), if_pos rfl,
      show r+s-(r-t) = s+t by ring, abs_of_nonneg (by linarith [hs.1,ht.1])] at hd
    obtain hp | hn := le_total 0 (s-t)
    · rw [abs_of_nonneg hp] at hd
      linarith [ht.1]
    · rw [abs_of_nonpos hn] at hd
      linarith [hs.1]
  by_cases hex : ∃ s ∈ Ioc 0 L, s < r ∧ γ s = node k (r+s)
  · obtain ⟨s,hs,_,he⟩ := hex
    refine ⟨true,?_⟩
    intro t ht htr
    rcases hloc t ht htr with hp | hn
    · exact hp
    · exact (hnot s hs t ht htr he hn).elim
  · refine ⟨false,?_⟩
    intro t ht htr
    rcases hloc t ht htr with hp | hn
    · exact (hex ⟨t,ht,htr,hp⟩).elim
    · exact hn

lemma angle_same {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : comparisonAngle 0 s t |s-t| = 0 := by
  unfold comparisonAngle
  simp only [lt_irrefl, if_false, sq_abs]
  rw [show (s ^ 2 + t ^ 2 - (s-t)^2) / (2*s*t) = 1 by
    field_simp [hs.ne',ht.ne']; ring, Real.arccos_one]

lemma angle_opp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : comparisonAngle 0 s t (s+t) = Real.pi := by
  unfold comparisonAngle
  simp only [lt_irrefl, if_false]
  rw [show (s ^ 2 + t ^ 2 - (s+t)^2) / (2*s*t) = -1 by
    field_simp [hs.ne',ht.ne']; ring, Real.arccos_neg_one]

lemma const_angle {L M ε θ : ℝ} {f g : ℝ → T.{u}} (he : 0 < ε)
    (hc : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, s < ε → t < ε →
      comparisonAngle 0 s t (dist (f s) (g t)) = θ) : IsHingeAngle L M f g θ := by
  have hopen : IsOpen {st : ℝ × ℝ | st.1 < ε ∧ st.2 < ε} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  have heq : (fun st : ℝ × ℝ => comparisonAngle 0 st.1 st.2 (dist (f st.1) (g st.2)))
      =ᶠ[nhdsWithin ((0 : ℝ), (0 : ℝ)) (Ioc 0 L ×ˢ Ioc 0 M)] fun _ => θ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨he,he⟩)] with st hst hsmall
    exact hc st.1 hst.1 st.2 hst.2 hsmall.1 hsmall.2
  exact tendsto_const_nhds.congr' heq.symm

lemma of_const_angle {L M ε θ : ℝ} {f g : ℝ → T.{u}} (he : 0 < ε)
    (hc : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, s < ε → t < ε →
      comparisonAngle 0 s t (dist (f s) (g t)) = θ) : HingeComparisonAtScale 0 ε L M f g :=
  ⟨θ,const_angle he hc,fun s hs t ht hse hte _ => (hc s hs t ht hse hte).le⟩

lemma pointwise : PointwiseHingeComparison (X := T.{u}) 0 := by
  intro p L M f g hf hg
  obtain ⟨k,r,hr,rfl⟩ := repr p
  rcases eq_or_lt_of_le hr with rfl | hr'
  · rw [node_zero] at hf hg
    obtain ⟨i,hi⟩ := from_root hf
    obtain ⟨j,hj⟩ := from_root hg
    refine ⟨1, zero_lt_one, of_const_angle zero_lt_one (θ := if i = j then 0 else Real.pi) ?_⟩
    intro s hs t ht _ _
    rw [hi s hs,hj t ht,node_dist _ _ hs.1.le ht.1.le]
    split_ifs
    · exact angle_same hs.1 ht.1
    · exact angle_opp hs.1 ht.1
  · obtain ⟨b,hb⟩ := in_branch hr' hf
    obtain ⟨d,hd⟩ := in_branch hr' hg
    refine ⟨r,hr', of_const_angle hr' (θ := if b = d then 0 else Real.pi) ?_⟩
    intro s hs t ht hsr htr
    have hsp := hs.1
    have htp := ht.1
    rw [hb s hs hsr,hd t ht htr]
    cases b <;> cases d <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] <;>
      rw [node_dist _ _ (by linarith) (by linarith), if_pos rfl]
    · rw [show r-s-(r-t) = t-s by ring, abs_sub_comm t s]
      exact angle_same hsp htp
    · rw [show r-s-(r+t) = -(s+t) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact angle_opp hsp htp
    · rw [show r+s-(r-t) = s+t by ring, abs_of_nonneg (by linarith)]
      exact angle_opp hsp htp
    · rw [show r+s-(r+t) = s-t by ring]
      exact angle_same hsp htp

noncomputable def fork (j : Fin 3) (r t : ℝ) : T.{u} := walk 0 j (r-t)

lemma fork_side (j : Fin 3) (hj : j ≠ 0) {r : ℝ} (hr : 0 < r) :
    IsHingeSide (node 0 r) (2*r) (fork.{u} j r) := by
  refine ⟨by linarith, ?_, ?_⟩
  · simp [fork, walk, hr.le]
  · apply Isometry.of_dist_eq
    intro a b
    change dist (walk 0 j (r-a.val)) (walk 0 j (r-b.val)) = |a.val-b.val|
    rw [(walk_isom 0 j (Ne.symm hj)).dist_eq, Real.dist_eq,
      show r-a.val-(r-b.val) = -(a.val-b.val) by ring, abs_neg]

lemma fork_near (j : Fin 3) {r t : ℝ} (ht : t ∈ Icc 0 (2*r)) :
    dist (fork.{u} j r t) root ≤ r := by
  unfold fork walk
  split_ifs with h
  · rw [root_dist _ h]
    linarith [ht.1]
  · rw [root_dist _ (by linarith)]
    linarith [ht.2]

lemma not_locally : ¬ LocallyCBB (X := T.{u}) 0 := by
  intro h
  obtain ⟨K,_,hK,ε,hε,hall⟩ := h root
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hK
  let r := min δ ε / 4
  have hr : 0 < r := div_pos (lt_min hδ hε) (by norm_num)
  have hrδ : r < δ := by
    have := min_le_left δ ε
    dsimp [r]
    linarith
  have hrε : 2*r < ε := by
    have := min_le_right δ ε
    dsimp [r]
    linarith
  have hmaps (j : Fin 3) : MapsTo (fork.{u} j r) (Icc 0 (2*r)) K := by
    intro t ht
    exact hsub ((fork_near j ht).trans_lt hrδ)
  have hp : node.{u} 0 r ∈ K := hsub (by simpa only [Metric.mem_ball,root_dist _ hr.le] using hrδ)
  obtain ⟨θ,hθ,hcomp⟩ := hall _ hp _ _ _ _
    (fork_side 1 (by decide) hr) (fork_side 2 (by decide) hr) (hmaps 1) (hmaps 2)
  have hzero : IsHingeAngle (2*r) (2*r) (fork.{u} 1 r) (fork 2 r) 0 := by
    apply const_angle hr
    intro s hs t ht hsr htr
    simp only [fork, walk, if_pos (sub_nonneg.mpr hsr.le), if_pos (sub_nonneg.mpr htr.le)]
    rw [node_dist _ _ (sub_nonneg.mpr hsr.le) (sub_nonneg.mpr htr.le), if_pos rfl,
      show r-s-(r-t) = t-s by ring, abs_sub_comm t s]
    exact angle_same hs.1 ht.1
  have hne : (nhdsWithin ((0 : ℝ), (0 : ℝ)) (Ioc 0 (2*r) ×ˢ Ioc 0 (2*r))).NeBot := by
    rw [nhdsWithin_prod_eq, nhdsWithin_Ioc_eq_nhdsGT (show 0 < 2*r by linarith)]
    infer_instance
  have hz : θ = 0 := tendsto_nhds_unique hθ hzero
  have he : (2*r) ∈ Ioc 0 (2*r) := ⟨by linarith,le_rfl⟩
  have hb := hcomp (2*r) he (2*r) he hrε hrε (Or.inl le_rfl)
  rw [hz] at hb
  have hend (j : Fin 3) : fork.{u} j r (2*r) = node j r := by
    unfold fork walk
    rw [if_neg (show ¬ 0 ≤ r-2*r by linarith), show -(r-2*r) = r by ring]
  rw [hend, hend, node_dist _ _ hr.le hr.le, if_neg (show (1 : Fin 3) ≠ 2 by decide),
    show r+r = 2*r by ring] at hb
  unfold comparisonAngle at hb
  simp only [lt_irrefl, if_false] at hb
  rw [show ((2*r)^2+(2*r)^2-(2*r)^2)/(2*(2*r)*(2*r)) = 1/2 by
    field_simp [hr.ne']; ring] at hb
  exact (not_le_of_gt (Real.arccos_pos.mpr (by norm_num))) hb
end TripodExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511701.main) := by
  intro h
  exact TripodExample.not_locally (h TripodExample.T 0 TripodExample.length TripodExample.pointwise)
