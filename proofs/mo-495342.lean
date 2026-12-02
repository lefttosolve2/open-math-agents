import OMAStatements.S_mo_495342
import Mathlib
open OMA.S_mo_495342

private def box {K : Type} [NormedField K] [IsUltrametricDist K] (c : K) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : Submodule (O K) (V K) where
  carrier := {p | ‖p.1‖ ≤ r ∧ ‖p.2-c*p.1‖ ≤ t}
  zero_mem' := by simpa using And.intro hr ht
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy⟩ ⟨hu,hv⟩
    change ‖x+u‖ ≤ r ∧ ‖y+v-c*(x+u)‖ ≤ t
    rw [show y+v-c*(x+u) = (y-c*x)+(v-c*u) by ring]
    exact ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hu), (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy hv)⟩
  smul_mem' := by
    rintro a ⟨x,y⟩ ⟨hx,hy⟩
    change ‖(a:K)*x‖ ≤ r ∧ ‖(a:K)*y-c*((a:K)*x)‖ ≤ t
    rw [show (a:K)*y-c*((a:K)*x) = (a:K)*(y-c*x) by ring, norm_mul, norm_mul]
    have ha : ‖(a:K)‖ ≤ 1 := a.property
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ha).trans hx,(mul_le_of_le_one_left (norm_nonneg _) ha).trans hy⟩

private theorem absorb {K : Type} [NormedField K] [IsUltrametricDist K] {L : Submodule (O K) (V K)} {p : V K} (hp : p ∈ L) {a : K} (ha : ‖a‖ ≤ 1) : a • p ∈ L := L.smul_mem (⟨a,ha⟩ : O K) hp

private theorem rect {K : Type} [NormedField K] [IsUltrametricDist K] {L : Submodule (O K) (V K)} {a b c : K} (ha : (a,c*a) ∈ L) (hb : (0,b) ∈ L) : box c ‖a‖ ‖b‖ (norm_nonneg _) (norm_nonneg _) ≤ L := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change ‖x‖ ≤ ‖a‖ at hx
  change ‖y-c*x‖ ≤ ‖b‖ at hy
  have aux (u v : K) (h : ‖u‖ ≤ ‖v‖) : ∃ d : K, ‖d‖ ≤ 1 ∧ d*v=u := by
    by_cases hv : v=0
    · subst v; simp at h; exact ⟨0,by simp,by simp [h]⟩
    · exact ⟨u/v, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hv)).mpr h, div_mul_cancel₀ _ hv⟩
  obtain ⟨d,hd,hd'⟩ := aux _ _ hx
  obtain ⟨e,he,he'⟩ := aux _ _ hy
  have H := L.add_mem (absorb ha hd) (absorb hb he)
  have eqn : d • (a,c*a) + e • (0,b) = (x,y) := by
    ext <;> simp [smul_eq_mul,hd',he'] <;> linear_combination c*hd'
  rwa [eqn] at H

private theorem boxfg {K : Type} [NormedField K] [IsUltrametricDist K] (a b c : K) : (box c ‖a‖ ‖b‖ (norm_nonneg _) (norm_nonneg _)).FG := by
  let S : Set (V K) := {(a,c*a),(0,b)}
  have heq : Submodule.span (O K) S = box c ‖a‖ ‖b‖ (norm_nonneg _) (norm_nonneg _) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z (h|h)
      · subst z; change ‖a‖ ≤ _ ∧ ‖c*a-c*a‖ ≤ _; simp
      · change z = _ at h; subst z; change ‖(0:K)‖ ≤ _ ∧ ‖b-c*0‖ ≤ _; simp
    · apply rect <;> apply Submodule.subset_span <;> simp [S]
  rw [← heq]; exact Submodule.fg_span (by simp [S])

private theorem classify {K : Type} [NormedField K] [IsUltrametricDist K] {L : Submodule (O K) (V K)} (h : L.FG) : ∃ a b c : K, L = box c ‖a‖ ‖b‖ (norm_nonneg _) (norm_nonneg _) := by
  classical
  obtain ⟨s,hs⟩ := h
  let f (p : V K) := ‖p.1‖
  let u := insert (0 : V K) s
  have hu : u.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  have memL {p : V K} (hp : p ∈ u) : p ∈ L := by
    rcases Finset.mem_insert.mp hp with r|r
    · simp [r]
    · rw [← hs]; exact Submodule.subset_span r
  obtain ⟨p,hp,mp⟩ := u.exists_max_image f hu
  let c := p.2/p.1
  by_cases hz : p.1 = 0
  · obtain ⟨q,hq,mq⟩ := u.exists_max_image (fun z => ‖z.2‖) hu
    have zz (z) (hz' : z ∈ u) : z.1 = 0 := by have := mp z hz'; simpa [f,hz] using this
    refine ⟨0,q.2,0,le_antisymm ?_ ?_⟩
    · rw [← hs]; apply Submodule.span_le.mpr; intro z hz'; have hzu : z ∈ u := Finset.mem_insert_of_mem hz'; change ‖z.1‖ ≤ ‖(0:K)‖ ∧ ‖z.2-0*z.1‖ ≤ _; simp [zz z hzu,mq z hzu]
    · apply rect
      · rw [zero_mul]; exact L.zero_mem
      · simpa [← zz q hq] using memL hq
  · have hc : c*p.1 = p.2 := div_mul_cancel₀ _ hz
    obtain ⟨q,hq,mq⟩ := u.exists_max_image (fun z => ‖z.2-c*z.1‖) hu
    refine ⟨p.1,q.2-c*q.1,c,le_antisymm ?_ ?_⟩
    · rw [← hs]; apply Submodule.span_le.mpr; intro z hz'; have hzu : z ∈ u := Finset.mem_insert_of_mem hz'; exact ⟨mp z hzu,mq z hzu⟩
    · apply rect
      · simpa [hc] using memL hp
      · have hd : ‖q.1/p.1‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr (mp q hq)
        have H := L.sub_mem (memL hq) (absorb (memL hp) hd)
        have E : q - (q.1/p.1) • p = (0,q.2-c*q.1) := by ext <;> simp [smul_eq_mul,div_mul_cancel₀ _ hz,c] <;> ring
        rwa [E] at H

private theorem closeRad {K : Type} [NormedField K] (s : Set ℝ) (hne : s.Nonempty) (hb : BddAbove s) (hpos : ∀ x ∈ s, 0 ≤ x) (sur : ∀ r : ℝ, 0 < r → ∃ a : K, ‖a‖ = r) : ∃ a : K, ‖a‖ = sSup s := by
  have hn := (hpos _ hne.choose_spec).trans (le_csSup hb hne.choose_spec)
  rcases hn.eq_or_lt with hz|hz
  · exact ⟨0,by rw [norm_zero,hz]⟩
  · exact sur _ hz

private theorem ballnest {K : Type} [NormedField K] [IsUltrametricDist K] {a b : K} {r t : ℝ} (hr : r ≤ t) (h : ‖a-b‖ ≤ t) : Metric.closedBall a r ⊆ Metric.closedBall b t := by
  intro x hx; rw [Metric.mem_closedBall,dist_eq_norm] at *
  rw [show x-b = (x-a)+(a-b) by ring]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx.trans hr) h)

theorem OMA.solution : type_of% @OMA.S_mo_495342.main := by
  intro K _ _ sph sur M X hm hmx bd
  classical
  let I := {L : Submodule (O K) (V K) // Lattice K L ∧ X ≤ L}
  choose a b c hc using fun i : I => classify i.property.1.1
  obtain ⟨R,hR⟩ := bd
  let s := (fun z : V K => ‖z.1‖) '' (X : Set (V K))
  have hs : BddAbove s := ⟨R,fun _ ⟨p,hp,e⟩ => e ▸ (hR p hp).1⟩
  have ns : s.Nonempty := ⟨_,0,X.zero_mem,rfl⟩
  obtain ⟨A,hA⟩ := closeRad s ns hs (fun _ ⟨p,_,e⟩ => e ▸ norm_nonneg _) sur
  have proj (p) (hp : p ∈ X) : ‖p.1‖ ≤ ‖A‖ := hA ▸ le_csSup hs ⟨p,hp,rfl⟩
  have pos : 0 < ‖A‖ := by
    by_contra! hh
    let Z : Submodule K (V K) := LinearMap.ker (LinearMap.fst K K K)
    have hz : Submodule.span K (M : Set (V K)) ≤ Z := Submodule.span_le.mpr fun p hp => norm_le_zero_iff.mp ((proj p (hmx hp)).trans hh)
    rw [hm.2] at hz
    have bad := hz (show ((1,0) : V K) ∈ ⊤ from trivial)
    exact one_ne_zero (show (1:K)=0 from bad)
  have memb (i : I) (p) (hp : p ∈ X) : p ∈ box (c i) ‖a i‖ ‖b i‖ (norm_nonneg _) (norm_nonneg _) := hc i ▸ i.property.2 hp
  have cmp (i j : I) (h : ‖b i‖ ≤ ‖b j‖) : ‖c i-c j‖ ≤ ‖b j‖/‖A‖ := by
    apply (le_div_iff₀ pos).mpr
    by_cases eq : c i = c j
    · simp [eq]
    · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
      rw [mul_comm,← le_div_iff₀ hn,hA]; apply csSup_le ns; rintro _ ⟨p,hp,rfl⟩; apply (le_div_iff₀ hn).mpr
      rw [mul_comm,← norm_mul,show (c i-c j)*p.1 = (p.2-c j*p.1) + -(p.2-c i*p.1) by ring]; apply (IsUltrametricDist.norm_add_le_max ..).trans; rw [norm_neg]; exact max_le (memb j p hp).2 ((memb i p hp).2.trans h)
  let B (i : I) := Metric.closedBall (c i) (‖b i‖/‖A‖)
  obtain ⟨d,hd⟩ := sph (Set.range B) (fun _ ⟨i,e⟩ => ⟨_,_,div_nonneg (norm_nonneg _) pos.le,e.symm⟩) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases le_total ‖b i‖ ‖b j‖ with h|h
    · exact Or.inl (ballnest (div_le_div_of_nonneg_right h pos.le) (cmp i j h))
    · exact Or.inr (ballnest (div_le_div_of_nonneg_right h pos.le) (cmp j i h)))
  let t := (fun z : V K => ‖z.2-d*z.1‖) '' (X : Set (V K))
  have ht : BddAbove t := by
    refine ⟨max R (‖d‖*R),?_⟩; rintro _ ⟨p,hp,rfl⟩; dsimp only; rw [sub_eq_add_neg]; apply (IsUltrametricDist.norm_add_le_max ..).trans; rw [norm_neg,norm_mul]; exact max_le_max (hR p hp).2 (mul_le_mul_of_nonneg_left (hR p hp).1 (norm_nonneg _))
  have nt : t.Nonempty := ⟨_,0,X.zero_mem,rfl⟩
  obtain ⟨T,hT⟩ := closeRad t nt ht (fun _ ⟨p,_,e⟩ => e ▸ norm_nonneg _) sur
  let D := box d ‖A‖ ‖T‖ (norm_nonneg _) (norm_nonneg _)
  have xD : X ≤ D := fun p hp => ⟨proj p hp,hT ▸ le_csSup ht ⟨p,hp,rfl⟩⟩
  have fg := boxfg A T d
  have Di : Lattice K D ∧ X ≤ D := ⟨⟨fg,top_unique (hm.2 ▸ Submodule.span_mono (show (M : Set (V K)) ⊆ D from hmx.trans xD))⟩,xD⟩
  have eq : sInf {L | Lattice K L ∧ X ≤ L} = D := by
    refine le_antisymm (sInf_le (s := {L | Lattice K L ∧ X ≤ L}) Di) ?_; apply le_sInf; intro L hL
    let i : I := ⟨L,hL⟩
    change D ≤ i.val; rw [hc i]
    have del := hd (B i) ⟨i,rfl⟩
    change dist d (c i) ≤ _ at del; rw [dist_eq_norm,le_div_iff₀ pos] at del
    have err (x : K) (hx : ‖x‖ ≤ ‖A‖) : ‖(d-c i)*x‖ ≤ ‖b i‖ := by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans del
    have tb : ‖T‖ ≤ ‖b i‖ := by
      rw [hT]; apply csSup_le nt; rintro _ ⟨p,hp,rfl⟩; dsimp only; rw [show p.2-d*p.1 = (p.2-c i*p.1) + -((d-c i)*p.1) by ring]; apply (IsUltrametricDist.norm_add_le_max ..).trans; rw [norm_neg]; exact max_le (memb i p hp).2 (err _ (proj p hp))
    rintro p ⟨hx,hy⟩; refine ⟨hx.trans ?_,?_⟩
    · rw [hA]; apply csSup_le ns; rintro _ ⟨q,hq,rfl⟩; exact (memb i q hq).1
    · change ‖p.2-c i*p.1‖ ≤ _; rw [show p.2-c i*p.1 = (p.2-d*p.1)+((d-c i)*p.1) by ring]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hy.trans tb) (err _ hx))
  rw [eq]; exact fg
