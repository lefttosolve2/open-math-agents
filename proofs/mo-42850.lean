import OMAStatements.S_mo_42850

namespace D8Path

noncomputable def pt (r : ℝ) : OMA.S_mo_42850.Plane := PiLp.single 2 (0 : Fin 2) r

lemma pt_dist (r s : ℝ) : dist (pt r) (pt s) = |r-s| := by
  simp [pt,PiLp.dist_single_same,Real.dist_eq]

lemma pt_injective : Function.Injective pt := by
  intro r s h
  have he := congrArg (fun x : OMA.S_mo_42850.Plane => x (0:Fin 2)) h
  simpa [pt] using he

lemma pt_affine (t a b : ℝ) : (1-t) • pt a+t • pt b = pt ((1-t)*a+t*b) := by
  ext i
  by_cases hi : i=0 <;> simp [pt,PiLp.single_apply,hi,smul_eq_mul]

noncomputable def left : Fin 3 → OMA.S_mo_42850.Plane := ![pt 0,pt 1,pt 5]
noncomputable def right : Fin 3 → OMA.S_mo_42850.Plane := ![pt 0,pt 2,pt 5]
noncomputable def path (r : ℝ) : Fin 3 → OMA.S_mo_42850.Plane := ![pt 0,pt r,pt 5]
noncomputable def opt : Fin 3 → OMA.S_mo_42850.Plane := right

lemma fit_data (p : Fin 3 → OMA.S_mo_42850.Plane) (hf : OMA.S_mo_42850.fits left right p) :
    ∃ r ∈ Set.Icc (1:ℝ) 2,p=path r := by
  obtain ⟨s,hs,hp1⟩ := hf (1:Fin 3)
  change p 1=(1-s) • pt 1+s • pt 2 at hp1
  rw [pt_affine] at hp1
  have he : (1-s)*1+s*2=1+s := by ring
  rw [he] at hp1
  have hp0 : p 0=pt 0 := by
    obtain ⟨u,hu,hp⟩ := hf (0:Fin 3)
    change p 0=(1-u) • pt 0+u • pt 0 at hp
    simpa only [← add_smul,sub_add_cancel,one_smul] using hp
  have hp2 : p 2=pt 5 := by
    obtain ⟨u,hu,hp⟩ := hf (2:Fin 3)
    change p 2=(1-u) • pt 5+u • pt 5 at hp
    simpa only [← add_smul,sub_add_cancel,one_smul] using hp
  refine ⟨1+s,⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
  funext i
  fin_cases i
  · simpa [path] using hp0
  · simpa [path] using hp1
  · simpa [path] using hp2

lemma edge_zero (r : ℝ) (hr : r ∈ Set.Icc (1:ℝ) 2) : OMA.S_mo_42850.edgeLength (path r) (0:Fin 2)=r := by
  change dist (pt 0) (pt r)=r
  rw [pt_dist,zero_sub,abs_neg,abs_of_nonneg (by linarith [hr.1])]

lemma edge_one (r : ℝ) (hr : r ∈ Set.Icc (1:ℝ) 2) : OMA.S_mo_42850.edgeLength (path r) (1:Fin 2)=5-r := by
  change dist (pt r) (pt 5)=5-r
  rw [pt_dist,abs_of_nonpos (by linarith [hr.2])]
  ring

lemma fit_opt : OMA.S_mo_42850.fits left right opt := by
  intro i
  exact ⟨1,by norm_num,by simp [opt]⟩

lemma bound_opt : OMA.S_mo_42850.bounded left right opt 3 := by
  refine ⟨fit_opt,?_⟩
  intro i
  fin_cases i
  · change OMA.S_mo_42850.edgeLength (path 2) (0:Fin 2) ≤ 3
    have h := edge_zero 2 (by norm_num)
    linarith
  · change OMA.S_mo_42850.edgeLength (path 2) (1:Fin 2) ≤ 3
    have h := edge_one 2 (by norm_num)
    linarith

lemma lower_bound (p : Fin 3 → OMA.S_mo_42850.Plane) (t : ℝ) (hb : OMA.S_mo_42850.bounded left right p t) : 3 ≤ t := by
  obtain ⟨r,hr,hp⟩ := fit_data p hb.1
  have he := hb.2 (1:Fin 2)
  rw [hp,edge_one r hr] at he
  linarith [hr.2]

lemma opt_min : OMA.S_mo_42850.minimax left right (opt,3) := by
  exact ⟨bound_opt,fun p t hb => lower_bound p t hb⟩

lemma unique_min : ∃! q,OMA.S_mo_42850.minimax left right q := by
  refine ⟨(opt,3),opt_min,?_⟩
  intro q hq
  obtain ⟨r,hr,hp⟩ := fit_data q.1 hq.1.1
  have hqt : q.2 ≤ 3 := hq.2 opt 3 bound_opt
  have hbt : 3 ≤ q.2 := lower_bound q.1 q.2 hq.1
  have ht : q.2=3 := le_antisymm hqt hbt
  have he := hq.1.2 (1:Fin 2)
  rw [hp,edge_one r hr,ht] at he
  have hr2 : r=2 := by linarith [hr.2]
  apply Prod.ext
  · simpa [hr2,opt,right,path] using hp
  · exact ht

lemma no_critical : ¬ ∃ p t,OMA.S_mo_42850.critical left right p t := by
  rintro ⟨p,t,hc⟩
  obtain ⟨r,hr,hp⟩ := fit_data p hc.1
  have h0 := hc.2.1 (0:Fin 2)
  have h1 := hc.2.1 (1:Fin 2)
  rw [hp,edge_zero r hr] at h0
  rw [hp,edge_one r hr] at h1
  linarith [hr.2]

lemma internal_nondegenerate : ∀ i : Fin 3,i ≠ 0 → i ≠ Fin.last 2 → left i ≠ right i := by
  intro i h0 hl
  fin_cases i
  · exact (h0 rfl).elim
  · intro he
    have h := pt_injective he
    norm_num [left,right] at h
  · exact (hl rfl).elim

def target : Prop :=
    ∀ (n : ℕ),0 < n → ∀ (left right : Fin (n+1) → OMA.S_mo_42850.Plane),
      (∀ i,i ≠ 0 → i ≠ Fin.last n → left i ≠ right i) →
      ((∃! q,OMA.S_mo_42850.minimax left right q) ↔ ∃ p t,OMA.S_mo_42850.critical left right p t)

lemma whole : ¬ target := by
  intro h
  exact no_critical ((h 2 (by decide) left right internal_nondegenerate).mp unique_min)

end D8Path

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := D8Path.whole
