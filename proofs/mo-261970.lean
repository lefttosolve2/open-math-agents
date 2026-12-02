import OMAStatements.S_mo_261970

namespace PolarRemoval261970

open Set Metric InnerProductSpace OMA.S_mo_261970

private theorem barrier {n : ℕ} {D A : Set (Space n)} {u : Space n → WithBot ℝ}
    (psh : PlurisubharmonicOn u D) (ub : ∀ w ∈ D, u w ≤ 0)
    (op : IsOpen A) {y w : Space n} (hy : y ∉ closure A) (hw : w ∈ A)
    (disk : MapsTo (line y (w-y)) (closedBall (0:ℂ) 2) D)
    (pole : ∀ p ∈ frontier A, p ∈ D → u p=⊥) : u w=⊥ := by
  let L := line y (w-y)
  have cont : Continuous L := by change Continuous (fun z : ℂ => y + z • (w-y)); fun_prop
  have l0 : L 0 = y := by simp [L,line]
  have l1 : L 1 = w := by simp [L,line]
  have vne : w-y ≠ 0 := sub_ne_zero.mpr (fun he => hy (he ▸ subset_closure hw))
  let W := ball (0:ℂ) 2 ∩ L ⁻¹' A
  have wo : IsOpen W := isOpen_ball.inter (op.preimage cont)
  have bd : closure W ⊆ closedBall (0:ℂ) 2 := closure_minimal
    (fun _ h => ball_subset_closedBall h.1) isClosed_closedBall
  have wc : IsCompact (closure W) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure bd
  have mapW : MapsTo L (closure W) D := fun _ h => disk (bd h)
  have ca : ∀ z ∈ closure W, L z ∈ closure A := fun _ h =>
    cont.closure_preimage_subset A (closure_mono (show W ⊆ L ⁻¹' A from inter_subset_right) h)
  have nonzero (z : ℂ) (hz : z ∈ closure W) : z ≠ 0 := by
    rintro rfl; exact hy (l0 ▸ ca 0 hz)
  have w1 : (1:ℂ) ∈ W := ⟨by norm_num [mem_ball],by change L 1 ∈ A; rwa [l1]⟩
  by_contra finite
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp finite
  let t := (1-a)/Real.log 2
  let H (z : ℂ) := t*(Real.log ‖z‖-Real.log 2)
  have harmonic (z : ℂ) (hz : z ∈ closure W) : HarmonicAt H z := by
    have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
      (analyticAt_id (𝕜:=ℂ) (z:=z)).harmonicAt_log_norm (nonzero z hz)
    exact (hlog.sub (harmonicAt_const (Real.log 2))).const_smul (c:=t)
  have cmp := psh.2 y (w-y) vne W wo wc mapW H
    (fun z hz => (harmonic z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => harmonic z (subset_closure hz))
  have maj (z : ℂ) (hz : z ∈ frontier W) : u (L z) ≤ (H z : WithBot ℝ) := by
    have hc := frontier_subset_closure hz
    have le : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using bd hc
    rcases le.eq_or_lt with he|hlt
    · simpa [H,he] using ub _ (mapW hc)
    · have nz : L z ∉ A := by
        intro h
        exact (show z ∉ interior W from hz.2) (wo.interior_eq.symm ▸
          (show z ∈ W from ⟨by simpa [mem_ball] using hlt,h⟩))
      have hf : L z ∈ frontier A := ⟨ca z hc,fun hin => nz (interior_subset hin)⟩
      rw [pole _ hf (mapW hc)]
      exact bot_le
  have e := cmp maj 1 w1
  change u (L 1) ≤ (H 1 : WithBot ℝ) at e
  rw [l1,← ha,WithBot.coe_le_coe] at e
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hv : H 1 = a-1 := by
    simp only [H,t,norm_one,Real.log_one,zero_sub]
    field_simp
    ring
  linarith [hv]

private theorem littleDisk {n : ℕ} {x y w : Space n} {r : ℝ}
    (hy : y ∈ ball x (r/6)) (hw : w ∈ ball x (r/6)) :
    MapsTo (line y (w-y)) (closedBall (0:ℂ) 2) (ball x r) := by
  intro z hz
  have hzn : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
  have hwy : ‖w-y‖ ≤ dist w x + dist y x := by
    rw [← dist_eq_norm,dist_comm y x]; exact dist_triangle _ _ _
  have step : dist (line y (w-y) z) y = ‖z • (w-y)‖ := by
    rw [dist_eq_norm]; simp [line]
  have hs := (norm_smul_le z (w-y)).trans (mul_le_mul hzn hwy (norm_nonneg _) (by norm_num))
  have tri := dist_triangle (line y (w-y) z) y x
  rw [step] at tri
  rw [mem_ball] at hy hw ⊢
  linarith [show 0 ≤ dist y x from dist_nonneg]

private theorem denseFinite {n : ℕ} {D : Set (Space n)} (op : IsOpen D) (conn : IsPreconnected D)
    {u : Space n → WithBot ℝ} (psh : PlurisubharmonicOn u D) (ub : ∀ w ∈ D, u w ≤ 0)
    (existsFinite : ∃ w ∈ D, u w ≠ ⊥) :
    D ⊆ closure {w | u w ≠ ⊥} := by
  let I := interior {w | u w=⊥}
  have extendI : closure I ∩ D ⊆ I := by
    rintro x ⟨hx,hD⟩
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp op x hD
    obtain ⟨y,hy,hyI⟩ := _root_.mem_closure_iff.mp hx (ball x (r/6)) isOpen_ball
      (mem_ball_self (by linarith))
    obtain ⟨s,hs,hin⟩ := Metric.isOpen_iff.mp isOpen_interior y hyI
    let K := closedBall y (s/2)
    have inside : K ⊆ {w | u w=⊥} := fun w h => interior_subset
      (hin (show dist w y < s by have e : dist w y ≤ s/2 := h; linarith))
    have yout : y ∉ closure Kᶜ := by
      rw [closure_compl,Set.notMem_compl_iff]
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (ball_mem_nhds y (by linarith : 0 < s/2)) ball_subset_closedBall
    have result : ball x (r/6) ⊆ {w | u w=⊥} := by
      intro w hw
      by_cases h : w ∈ K
      · exact inside h
      · apply barrier psh ub isClosed_closedBall.isOpen_compl yout h
          (fun _ hz => hball (littleDisk hy hw hz))
        intro p hp _
        apply inside
        have hp' : p ∈ closure K := by
          rw [← frontier_compl] at hp
          exact frontier_subset_closure (by simpa using hp)
        simpa [K,isClosed_closedBall.closure_eq] using hp'
    exact interior_maximal result isOpen_ball (mem_ball_self (by linarith))
  intro x hx
  by_contra h
  have hi : x ∈ I := by
    have hh : x ∈ (closure {w | u w ≠ ⊥})ᶜ := h
    rw [← interior_compl] at hh
    convert hh using 2
    ext; simp
  obtain ⟨z,hz,hfinite⟩ := existsFinite
  have hzi : z ∈ I := conn.subset_of_closure_inter_subset isOpen_interior ⟨x,hx,hi⟩ extendI hz
  exact hfinite (interior_subset (s:={w | u w=⊥}) hzi)

private theorem removalDense {n : ℕ} {F : Set (Space n)} (hf : Pluripolar F) :
    Dense Fᶜ := by
  intro x
  by_cases h : x ∈ F
  · obtain ⟨R,hR,u,psh,ub,hfinit,hpole⟩ := hf x h
    have xc : x ∈ closure {w | u w ≠ ⊥} :=
      denseFinite isOpen_ball (convex_ball x R).isPreconnected psh ub hfinit (mem_ball_self hR)
    apply _root_.mem_closure_iff.mpr
    intro O hO hxO
    obtain ⟨w,⟨hwO,hwR⟩,hw⟩ := _root_.mem_closure_iff.mp xc (O ∩ ball x R)
      (hO.inter isOpen_ball) ⟨hxO,mem_ball_self hR⟩
    exact ⟨w,hwO,fun he => hw (hpole w hwR he)⟩
  · exact subset_closure h

private theorem removal {n : ℕ} {Ω F : Set (Space n)} (op : IsOpen Ω) (hf : Pluripolar F) :
    IsConnected (Ω \ F) ↔ IsConnected Ω := by
  classical
  have dense := removalDense hf
  have cΩ : Ω ⊆ closure (Ω \ F) := by
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro O ho hO
    obtain ⟨w,⟨hw,hΩ⟩,hf'⟩ := dense.inter_open_nonempty (O ∩ Ω) (ho.inter op) ⟨x,hO,hx⟩
    exact ⟨w,hw,hΩ,hf'⟩
  constructor
  · intro h; exact h.subset_closure sdiff_subset cΩ
  · intro conn
    have ne := dense.inter_open_nonempty Ω op conn.nonempty
    refine ⟨by obtain ⟨w,hΩ,hw⟩ := ne; exact ⟨w,hΩ,hw⟩,?_⟩
    intro U V ou ov cover left right
    by_contra empty
    let A := Ω ∩ U
    let B := Ω ∩ V
    have oa : IsOpen A := op.inter ou
    have ob : IsOpen B := op.inter ov
    have dis : Disjoint A B := Set.disjoint_left.mpr fun {p} hx hy => by
      obtain ⟨w,⟨hA,hB⟩,hw⟩ := dense.inter_open_nonempty (A ∩ B) (oa.inter ob) ⟨_,hx,hy⟩
      exact empty ⟨w,⟨hA.1,hw⟩,hA.2,hB.2⟩
    have exclA : closure A ⊆ Bᶜ := closure_minimal (fun _ hA hB => Set.disjoint_left.mp dis hA hB) ob.isClosed_compl
    have exclB : closure B ⊆ Aᶜ := closure_minimal (fun _ hB hA => Set.disjoint_left.mp dis hA hB) oa.isClosed_compl
    have cov : Ω \ F ⊆ A ∪ B := by
      intro x hx
      exact (cover hx).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
    have cc : Ω ⊆ closure A ∪ closure B := by simpa only [closure_union] using cΩ.trans (closure_mono cov)
    obtain ⟨x,hΩ,hA,hB⟩ := isPreconnected_closed_iff.mp conn.isPreconnected (closure A) (closure B)
      isClosed_closure isClosed_closure cc
      (by obtain ⟨z,hz,hu⟩ := left; exact ⟨z,hz.1,subset_closure ⟨hz.1,hu⟩⟩)
      (by obtain ⟨z,hz,hv⟩ := right; exact ⟨z,hz.1,subset_closure ⟨hz.1,hv⟩⟩)
    have xF : x ∈ F := by
      by_contra h
      exact (cov ⟨hΩ,h⟩).elim (exclB hB) (exclA hA)
    obtain ⟨R,hR,u,psh,ub,ex,hpole⟩ := hf x xF
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (op.inter (isOpen_ball (x:=x) (ε:=R))) x ⟨hΩ,mem_ball_self hR⟩
    have hrR : ball x r ⊆ ball x R := fun _ h => (hball h).2
    obtain ⟨y,hy,hyB⟩ := _root_.mem_closure_iff.mp hB (ball x (r/6)) isOpen_ball (mem_ball_self (by linarith))
    obtain ⟨z,hz,hzA⟩ := _root_.mem_closure_iff.mp hA (ball x (r/6)) isOpen_ball (mem_ball_self (by linarith))
    have hzR : z ∈ ball x R := hrR (ball_subset_ball (by linarith : r/6 ≤ r) hz)
    have finiteZ := denseFinite isOpen_ball (convex_ball x R).isPreconnected psh ub ex hzR
    obtain ⟨w,⟨hw,hwA⟩,finiteW⟩ := _root_.mem_closure_iff.mp finiteZ (ball x (r/6) ∩ A)
      (isOpen_ball.inter oa) ⟨hz,hzA⟩
    have small : PlurisubharmonicOn u (ball x r) :=
      ⟨psh.1.mono hrR,fun p v hv W hw hc hm => psh.2 p v hv W hw hc (fun _ h => hrR (hm h))⟩
    apply finiteW
    apply barrier small (fun w h => ub w (hrR h)) oa (fun hey => exclA hey hyB) hwA (littleDisk hy hw)
    intro p hp hpr
    apply hpole p (hrR hpr)
    by_contra bad
    rcases cov ⟨(hball hpr).1,bad⟩ with h|h
    · exact hp.2 (oa.interior_eq.symm ▸ h)
    · exact exclA (frontier_subset_closure hp) h

end PolarRemoval261970

open OMA.S_mo_261970 PolarRemoval261970 in
theorem OMA.solution : type_of% @OMA.S_mo_261970.main := by
  intro n Ω F op _ hf
  exact removal op hf

