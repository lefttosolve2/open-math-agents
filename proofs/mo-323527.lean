import OMAStatements.S_mo_323527
import Mathlib

open OMA.S_mo_323527 Set
open OMA.S_mo_323527 Set Filter Topology

private abbrev C := {x : ℝ // x ∈ cantorSet}

private abbrev I := Set.Icc (0:ℝ) 1

private abbrev mkF (c : C) (t : I) : CantorFan := Quotient.mk collapseApex (c,t)

private def topF (c : C) := mkF c ⟨1,by constructor <;> norm_num⟩

private lemma eqTop (c d : C) : topF c = topF d := Quotient.sound (Or.inr ⟨rfl,rfl⟩)

private noncomputable def cutF (s : Set C) (c : C) : CantorFan → CantorFan := by
  classical
  refine Quotient.lift (fun p : CantorCylinder => if p.1 ∈ s then mkF p.1 p.2 else topF c) ?_
  intro p q h
  rcases h with rfl | ⟨hp,hq⟩
  · rfl
  · have f (p : CantorCylinder) (hp : AtApex p) : mkF p.1 p.2 = topF c := Quotient.sound (Or.inr ⟨hp,rfl⟩)
    split <;> split
    · exact (f p hp).trans (f q hq).symm
    · exact f p hp
    · exact (f q hq).symm
    · rfl

private def sector (s : Set C) : Set CantorFan := {x | ∃ d ∈ s, ∃ t : I, (t:ℝ) ≠ 1 ∧ mkF d t = x}

private noncomputable def bit (n : ℕ) (d : C) := cantorSetHomeomorphNatToBool d n

private lemma memSector (s : Set C) (d : C) (t : I) : mkF d t ∈ sector s ↔ d ∈ s ∧ (t:ℝ) ≠ 1 := by
  constructor
  · rintro ⟨e,he,u,hu,h⟩
    rcases Quotient.exact h with h | h
    · cases h; exact ⟨he,hu⟩
    · exact (hu h.1).elim
  · rintro ⟨hd,ht⟩; exact ⟨d,hd,t,ht,rfl⟩

private lemma clbit (n : ℕ) (v : Bool) : IsClopen {d : C | bit n d = v} :=
  (isClopen_discrete ({v} : Set Bool)).preimage ((continuous_apply n).comp cantorSetHomeomorphNatToBool.continuous)

private lemma openSector (s : Set C) (hs : IsOpen s) : IsOpen (sector s) := by
  apply isOpen_coinduced.mpr
  change IsOpen {p : CantorCylinder | mkF p.1 p.2 ∈ sector s}
  simp only [memSector]
  exact (hs.preimage continuous_fst).inter (isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const)

private lemma sectorNon (s : Set C) (hs : s.Nonempty) : (sector s).Nonempty := by
  obtain ⟨d,hd⟩ := hs
  exact ⟨_,(memSector s d ⟨0,by constructor <;> norm_num⟩).2 ⟨hd,by norm_num⟩⟩

private lemma apexIn {X : Set CantorFan} (hX : IsConnected X) (hd : Dense X) (c : C) : topF c ∈ X := by
  by_contra hn
  let s := {d : C | bit 0 d = true}
  have hs : IsClopen s := clbit ..
  have ne (v : Bool) : ∃ d : C, bit 0 d = v := ⟨cantorSetHomeomorphNatToBool.symm (fun _ => v), by simp [bit]⟩
  have h1 := hd.inter_open_nonempty _ (openSector s hs.2) (sectorNon s (ne true))
  obtain ⟨d,h⟩ := ne false
  have h2 := hd.inter_open_nonempty _ (openSector sᶜ hs.compl.2) (sectorNon sᶜ ⟨d,by simp [s,h]⟩)
  have cov : X ⊆ sector s ∪ sector sᶜ := by
    rintro x hx; induction x using Quotient.inductionOn with | _ p => ?_
    by_cases hp : AtApex p
    · have e : mkF p.1 p.2 = topF c := Quotient.sound (Or.inr ⟨hp,rfl⟩)
      exact (hn (e ▸ hx)).elim
    · by_cases hh : p.1 ∈ s
      · exact Or.inl ((memSector _ _ _).2 ⟨hh,hp⟩)
      · exact Or.inr ((memSector _ _ _).2 ⟨hh,hp⟩)
  rw [inter_comm] at h1 h2
  obtain ⟨x,_,ha,hb⟩ := hX.2 _ _ (openSector s hs.2) (openSector sᶜ hs.compl.2) cov h1 h2
  induction x using Quotient.inductionOn with | _ p => exact ((memSector _ _ _).1 hb).1 ((memSector _ _ _).1 ha).1

private def cell (c : C) (n : ℕ) : Set C := {d | (∀ i < n, bit i d = bit i c) ∧ bit n d ≠ bit n c}

private noncomputable def flipC (c : C) (n : ℕ) : C := cantorSetHomeomorphNatToBool.symm (Function.update (cantorSetHomeomorphNatToBool c) n (!(bit n c)))

private lemma contCut (s : Set C) (hs : IsClopen s) (c : C) : Continuous (cutF s c) := by
  classical
  apply continuous_quot_lift
  apply Continuous.if _ continuous_quot_mk continuous_const
  intro a ha
  change a ∈ frontier (Prod.fst ⁻¹' s : Set CantorCylinder) at ha
  simpa [(hs.preimage continuous_fst).frontier_eq] using ha

private lemma cellUniq {c d : C} {n m : ℕ} (hn : d ∈ cell c n) (hm : d ∈ cell c m) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (hn.2 (hm.1 n h)).elim
  · exact h
  · exact (hm.2 (hn.1 m h)).elim

private lemma flipMem (c : C) (n : ℕ) : flipC c n ∈ cell c n := by
  constructor
  · intro i hi; simp [bit,flipC,Function.update_of_ne hi.ne]
  · simp [bit,flipC]

private lemma flipLim (c : C) (k : ℕ) : Tendsto (fun n => flipC c (2*n+k)) atTop (𝓝 c) := by
  apply cantorSetHomeomorphNatToBool.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have h : i ≠ 2*n+k := by omega
  simp [flipC,Function.update_of_ne h,Function.comp_def]

private lemma cellCl (c : C) (n : ℕ) : IsClopen (cell c n) := by
  have h (m : ℕ) : IsClopen {d : C | ∀ i < m, bit i d = bit i c} := by
    induction m with
    | zero => simpa using (isClopen_univ : IsClopen (univ : Set C))
    | succ m ih =>
      convert ih.inter (clbit m (bit m c)) using 1
      ext d
      change (∀ i < m+1, bit i d = bit i c) ↔ (∀ i < m, bit i d = bit i c) ∧ bit m d = bit m c
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h m (by omega)⟩
      · rintro ⟨h,e⟩ i hi; rcases lt_or_eq_of_le (by omega : i ≤ m) with hh|rfl
        · exact h i hh
        · exact e
  exact (h n).inter (clbit n (bit n c)).compl

private def heightF : CantorFan → ℝ := Quotient.lift (fun p : CantorCylinder => (p.2:ℝ)) (by
  intro p q h; rcases h with rfl|⟨hp,hq⟩
  · rfl
  · exact hp.trans hq.symm)

private lemma cutMk (s : Set C) (c d : C) (t : I) : cutF s c (mkF d t) = @ite _ (d ∈ s) (Classical.propDecidable _) (mkF d t) (topF c) := rfl

private lemma cutTop (s : Set C) (c : C) : cutF s c (topF c) = topF c := by unfold topF; rw [cutMk]; split <;> rfl

private lemma cutSub (s : Set C) (c : C) {X : Set CantorFan} (ht : topF c ∈ X) : cutF s c '' X ⊆ X := by
  rintro _ ⟨x,hx,rfl⟩; induction x using Quotient.inductionOn with | _ p => ?_
  rw [show Quotient.mk _ p = mkF p.1 p.2 from rfl,cutMk]; split <;> assumption

private lemma cutDir (s : Set C) (c d : C) (t : I) (ht : (t:ℝ) ≠ 1) {X : Set CantorFan} (h : mkF d t ∈ cutF s c '' X) : d ∈ s := by
  obtain ⟨x,_,hx⟩ := h; induction x using Quotient.inductionOn with | _ p => ?_
  rw [show Quotient.mk _ p = mkF p.1 p.2 from rfl,cutMk] at hx
  split at hx
  · rename_i hp; exact ((memSector s d t).1 ⟨p.1,hp,p.2,by have := congrArg heightF hx; exact fun e => ht (this.symm.trans e),hx⟩).1
  · exact (ht (congrArg heightF hx).symm).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  intro h
  obtain ⟨X,hX,hd,hi⟩ := h
  classical
  let c₀ := cantorSetHomeomorphNatToBool.symm (fun _ => false)
  obtain ⟨_,⟨c,_,t,ht,rfl⟩,hp⟩ := hd.inter_open_nonempty _ (openSector univ isOpen_univ) (sectorNon univ ⟨c₀,trivial⟩)
  have ha := apexIn hX hd c
  let U (k : ℕ) := ⋃ n : ℕ, cutF (cell c (2*n+k)) c '' X
  let V (k : ℕ) := insert (mkF c t) (U k)
  have hU (k : ℕ) : topF c ∈ U k := mem_iUnion.mpr ⟨0,_,ha,cutTop _ _⟩
  have con (k : ℕ) : IsConnected (U k) := by
    refine ⟨⟨_,hU k⟩,isPreconnected_iUnion ⟨topF c,mem_iInter.mpr fun n => ⟨_,ha,cutTop _ _⟩⟩ ?_⟩
    intro n; exact (hX.image _ (contCut _ (cellCl ..) _).continuousOn).2
  have close (k : ℕ) : mkF c t ∈ closure (U k) := by
    have cf : Continuous (fun d : C => mkF d t) := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
    apply isClosed_closure.mem_of_tendsto (cf.continuousAt.tendsto.comp (flipLim c k))
    apply Eventually.of_forall; intro n
    let m := 2*n+k
    have h := mem_closure_image (contCut _ (cellCl c m) c).continuousAt (hd (mkF (flipC c m) t))
    rw [cutMk,if_pos (flipMem c m)] at h
    exact closure_mono (subset_iUnion (fun n : ℕ => cutF (cell c (2*n+k)) c '' X) n) h
  have cv (k : ℕ) : IsConnected (V k) := (con k).subset_closure (subset_insert ..) (insert_subset (close k) subset_closure)
  have sub (k : ℕ) : V k ⊆ X := insert_subset hp (iUnion_subset fun n => cutSub _ c ha)
  have H := hi _ _ (sub 0) (sub 1) (cv 0) (cv 1)
  let Z := V 0 ∩ V 1
  have two : ∀ x ∈ Z, x = mkF c t ∨ x = topF c := by
    intro x hx; by_cases he : x = mkF c t
    · exact Or.inl he
    right; induction x using Quotient.inductionOn with | _ p => ?_
    by_contra hh
    have ht' : (p.2:ℝ) ≠ 1 := fun e => hh (Quotient.sound (Or.inr ⟨e,rfl⟩))
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hx.1.resolve_left he : Quotient.mk _ p ∈ U 0)
    obtain ⟨m,hm⟩ := mem_iUnion.mp (hx.2.resolve_left he : Quotient.mk _ p ∈ U 1)
    have := cellUniq (cutDir _ _ _ _ ht' hn) (cutDir _ _ _ _ ht' hm); omega
  let W := {x : CantorFan | (t:ℝ) < heightF x}
  have hw : IsOpen W := isOpen_lt continuous_const (continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd))
  have e : topF c ∈ W := lt_of_le_of_ne t.2.2 ht
  have p1 : mkF c t ∈ sector univ := (memSector ..).2 ⟨trivial,ht⟩
  have p2 : mkF c t ∈ Z := ⟨Or.inl rfl,Or.inl rfl⟩
  have a2 : topF c ∈ Z := ⟨Or.inr (hU 0),Or.inr (hU 1)⟩
  obtain ⟨x,hx,hu,hv⟩ := H _ _ (openSector univ isOpen_univ) hw (fun x hx => (two x hx).elim (fun e => e ▸ Or.inl p1) (fun h => h ▸ Or.inr e)) ⟨_,p2,p1⟩ ⟨_,a2,e⟩
  rcases two x hx with rfl|rfl
  · exact (lt_irrefl (t:ℝ)) hv
  · exact ((memSector _ _ _).1 hu).2 rfl
