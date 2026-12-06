import OMAStatements.S_mo_332796
import Mathlib
open OMA.S_mo_332796 Set Filter Topology
private theorem posdot (u : V ℝ) (hu : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by contrapose! hu; ext i; exact hu i
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u i)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
private theorem dnon (u : V ℝ) : 0 ≤ dot u u := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
private theorem ds (a b : V ℝ) : dot a b = dot b a := by simp [dot,mul_comm]
private theorem os (a b : V ℝ) : om a b = -om b a := by simp [om,dot,j,Fin.sum_univ_four]; ring
private theorem cb (p u : V ℝ) (hu : metric p u u = 1) : ‖u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
  intro i
  have h : u i * u i ≤ dot u u := Finset.single_le_sum (f := fun k => u k*u k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  unfold metric at hu
  have hi : u i*u i ≤ 1 := by nlinarith [mul_nonneg (dnon p) (dnon u),sq_nonneg (om p u)]
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
private theorem atzero (a b : V ℝ) (ha : metric 0 a a = 1) (hb : metric 0 b b = 1) (hc : metric 0 a b = 0) : curv 0 a b a b < 0 := by
  have mz (u v : V ℝ) : metric 0 u v = dot u v := by simp [metric,dot,om,j,Fin.sum_univ_four]
  rw [mz] at ha hb hc
  have ha' : om a a = 0 := by linarith [os a a]
  have hb' : om b b = 0 := by linarith [os b b]
  have zc : ∀ x : V ℝ, dot 0 x = 0 := by simp [dot]
  have zo : ∀ x : V ℝ, om 0 x = 0 := by simp [om,j,dot,Fin.sum_univ_four]
  have zk (x y : V ℝ) : firstKind 0 x y = 0 := by ext; simp [firstKind,dg,zc,zo]
  have zr : raise (0 : V ℝ) 0 = 0 := by ext; simp [raise,zo,zc]
  simp [curv,zk,zr,zc,ddg,ha',hb',os b a,ds b a,ha,hb,hc]
  nlinarith [sq_nonneg (om a b)]
section
variable {X : Type*} [TopologicalSpace X]
private theorem cdot (a b : X → V ℝ) (ha : Continuous a) (hb : Continuous b) : Continuous fun x => dot (a x) (b x) := by unfold dot; fun_prop
private theorem cj (a : X → V ℝ) (ha : Continuous a) : Continuous fun x => j (a x) := by apply continuous_pi; intro i; fin_cases i <;> simp [j] <;> fun_prop
private theorem com (a b : X → V ℝ) (ha : Continuous a) (hb : Continuous b) : Continuous fun x => om (a x) (b x) := cdot _ _ (cj a ha) hb
private theorem cm (p a b : X → V ℝ) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b) : Continuous fun x => metric (p x) (a x) (b x) := by
  have h1 := cdot p p hp hp
  have h2 := cdot a b ha hb
  have h3 := com p a hp ha
  have h4 := com p b hp hb
  unfold metric; fun_prop
private theorem cdd (a b c d : X → V ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) : Continuous fun x => ddg (a x) (b x) (c x) (d x) := by
  have h1 := cdot a b ha hb
  have h2 := cdot c d hc hd
  have h3 := com a c ha hc
  have h4 := com b d hb hd
  have h5 := com b c hb hc
  have h6 := com a d ha hd
  unfold ddg; fun_prop
private theorem cdg (p a c d : X → V ℝ) (hp : Continuous p) (ha : Continuous a) (hc : Continuous c) (hd : Continuous d) : Continuous fun x => dg (p x) (a x) (c x) (d x) := by
  have h1 := cdot p a hp ha
  have h2 := cdot c d hc hd
  have h3 := com a c ha hc
  have h4 := com p d hp hd
  have h5 := com p c hp hc
  have h6 := com a d ha hd
  unfold dg; fun_prop
private theorem cg (p a b : X → V ℝ) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b) : Continuous fun x => firstKind (p x) (a x) (b x) := by
  apply continuous_pi; intro i
  let e : X → V ℝ := fun _ => Pi.single i 1
  have he : Continuous e := continuous_const
  exact (((cdg p a b e hp ha hb he).add (cdg p b a e hp hb ha he)).sub (cdg p e a b hp he ha hb)).div_const 2
private theorem ci (p a : X → V ℝ) (hp : Continuous p) (ha : Continuous a) : Continuous fun x => raise (p x) (a x) := by
  have h1 := cdot p p hp hp
  have h2 := com p a hp ha
  apply continuous_pi; intro i
  have h3 : Continuous fun x => j (p x) i := (continuous_apply i).comp (cj p hp)
  unfold raise
  fun_prop (disch := intro x; have hn := dnon (p x); nlinarith)
private theorem cR (p u v z w : X → V ℝ) (hp : Continuous p) (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) (hw : Continuous w) : Continuous fun x => curv (p x) (u x) (v x) (z x) (w x) := by
  have h1 := cdd u w v z hu hw hv hz
  have h2 := cdd v z u w hv hz hu hw
  have h3 := cdd u z v w hu hz hv hw
  have h4 := cdd v w u z hv hw hu hz
  have hi1 := cdot _ _ (ci p _ hp (cg p u w hp hu hw)) (cg p v z hp hv hz)
  have hi2 := cdot _ _ (ci p _ hp (cg p u z hp hu hz)) (cg p v w hp hv hw)
  exact (((((h1.add h2).sub h3).sub h4).div_const 2).add hi1).sub hi2
end
private theorem witnessC : ∃ u v : V ℂ, 0 < (curv 0 u v (fun i => star (u i)) (fun i => star (v i))).re := by
  refine ⟨![1,Complex.I,0,0], ![0,0,1,Complex.I], ?_⟩
  have e2 (a b c d : ℂ) : ![a,b,c,d] 2 = c := rfl
  have e3 (a b c d : ℂ) : ![a,b,c,d] 3 = d := rfl
  norm_num [curv,firstKind,dg,ddg,raise,metric,om,dot,j,Fin.sum_univ_four,e2,e3,Complex.star_def,Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
private abbrev T := V ℝ × (V ℝ × V ℝ)
private def S : Set T := {t | metric t.1 t.2.1 t.2.1 ≠ 1 ∨ metric t.1 t.2.2 t.2.2 ≠ 1 ∨ metric t.1 t.2.1 t.2.2 ≠ 0 ∨ curv t.1 t.2.1 t.2.2 t.2.1 t.2.2 < 0}
private theorem openS : IsOpen S := by
  let p := fun t : T => t.1
  let a := fun t : T => t.2.1
  let b := fun t : T => t.2.2
  have hp : Continuous p := continuous_fst
  have ha : Continuous a := continuous_fst.comp continuous_snd
  have hb : Continuous b := continuous_snd.comp continuous_snd
  exact (isClosed_eq (cm p a a hp ha ha) continuous_const).isOpen_compl.union ((isClosed_eq (cm p b b hp hb hb) continuous_const).isOpen_compl.union ((isClosed_eq (cm p a b hp ha hb) continuous_const).isOpen_compl.union (isOpen_lt (cR p a b a b hp ha hb ha hb) continuous_const)))
private theorem inverse (p a b : V ℝ) : metric p (raise p a) b = dot a b := by
  have hp := dnon p
  have h1 : 1 + dot p p ≠ 0 := by linarith
  have h2 : 1 + 5*dot p p ≠ 0 := by linarith
  have e2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have e3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  simp [metric,raise,om,dot,j,Fin.sum_univ_four,e2,e3] at h1 h2 ⊢
  field_simp
  ring
 theorem OMA.solution : type_of% @OMA.S_mo_332796.main := by
  refine ⟨inverse, ?_⟩
  let F := Metric.closedBall (0 : V ℝ × V ℝ) 1
  have sub : ({0} : Set (V ℝ)) ×ˢ F ⊆ S := by
    rintro ⟨p,a,b⟩ ⟨hp,hF⟩
    obtain rfl : p = 0 := hp
    by_cases ha : metric 0 a a = 1
    · by_cases hb : metric 0 b b = 1
      · by_cases hc : metric 0 a b = 0
        · exact Or.inr (Or.inr (Or.inr (atzero a b ha hb hc)))
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha
  obtain ⟨U,V',uo,vo,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) openS sub
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp uo 0 (hu (by simp))
  refine ⟨r,hr,?_,?_,witnessC⟩
  · intro p _ u h
    have := posdot u h
    unfold metric
    nlinarith [mul_nonneg (dnon p) (dnon u), sq_nonneg (om p u)]
  · intro p hp u v ha hb hc
    have hpU : p ∈ U := hrU (by simpa using hp)
    have hq : (u,v) ∈ F := by
      change (u,v) ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      exact ⟨cb p u ha,cb p v hb⟩
    have H : (p,(u,v)) ∈ S := hs (Set.mk_mem_prod hpU (hv hq))
    simp only [S, mem_setOf_eq] at H
    rcases H with H|H|H|H
    · exact False.elim (H ha)
    · exact False.elim (H hb)
    · exact False.elim (H hc)
    · exact le_of_lt H
