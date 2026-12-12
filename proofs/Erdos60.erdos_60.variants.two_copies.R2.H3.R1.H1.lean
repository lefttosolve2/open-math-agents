import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1

/-!
# Counting the pentagons forced by triangle-free edges

An ordered pair of distinct neighbors along two triangle-free edges determines the first
three vertices of a labelled pentagon. Bounding these ordered pairs from below by the
degree-sum inequality and counting the ten labellings of a pentagon gives the result.
-/
-- Credit: @rongou
-- uses note #1614384

namespace Erdos60Pentagon
open SimpleGraph Finset
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1 (closing_path five_of_wedge)
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2 (edgeCount cycleGraph_four_ne_bot ncard_eq_filter_card)
variable {V : Type*}

theorem saturated_paths {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hf : (cycleGraph 4).Free F) (size : F.edgeFinset.card=extremalNumber n (cycleGraph 4))
    {u v : Fin n} (uv : u≠v) (miss : ¬F.Adj u v) :
    ∃ i j,F.Adj u i ∧ F.Adj i j ∧ F.Adj j v := by
  classical
  apply closing_path F u v hf
  by_contra free
  have canon (J : SimpleGraph (Fin n)) [Fintype J.edgeSet] : J.edgeSet.ncard=J.edgeFinset.card :=
    Set.ncard_eq_toFinset_card' _
  have upper (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (hj : (cycleGraph 4).Free J) :
      J.edgeSet.ncard ≤ extremalNumber n (cycleGraph 4) := by
    rw [canon J]
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (G:=J) hj
  have h := upper _ free
  have more := F.card_edgeFinset_sup_edge miss uv
  rw [←canon _,←canon _] at more
  rw [←canon _] at size
  omega

def Clean (F : SimpleGraph V) (u v : V) : Prop := F.Adj u v ∧ ¬∃w,F.Adj u w ∧ F.Adj v w

theorem label_card {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [inst : Fintype (H.Copy G)] : G.labelledCopyCount H = @Fintype.card _ inst := by
  classical
  unfold labelledCopyCount
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

theorem Clean.symm {F : SimpleGraph V} {u v : V} (h : Clean F u v) : Clean F v u :=
  ⟨h.1.symm, fun ⟨z,hv,hu⟩ => h.2 ⟨z,hu,hv⟩⟩

def bare (F : SimpleGraph V) : SimpleGraph V where
  Adj := Clean F
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => F.loopless.irrefl x h.1⟩

theorem count_wedges {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    [DecidableRel (bare F).Adj] (hf : (cycleGraph 4).Free F)
    (size : F.edgeFinset.card = extremalNumber n (cycleGraph 4)) :
    ∑ v, ((bare F).degree v * (bare F).degree v - (bare F).degree v) ≤
      F.labelledCopyCount (cycleGraph 5) := by
  classical
  let W := (v : Fin n) × ↥(((bare F).neighborFinset v).offDiag)
  have existsCopy (p : W) : ∃ f : (cycleGraph 5).Copy F,
      f 0=p.2.val.1 ∧ f 1=p.1 ∧ f 2=p.2.val.2 := by
    rcases mem_offDiag.mp p.2.prop with ⟨hu,hw,uw⟩
    have uv : Clean F p.2.val.1 p.1 := Clean.symm (((bare F).mem_neighborFinset _ _).mp hu)
    have vw : Clean F p.1 p.2.val.2 := ((bare F).mem_neighborFinset _ _).mp hw
    apply five_of_wedge _ _ _ _ uw uv vw
    apply saturated_paths F hf size uw
    exact fun h => uv.2 ⟨_,h,vw.1⟩
  choose f hf₀ hf₁ hf₂ using existsCopy
  have inj : Function.Injective f := by
    rintro ⟨v,⟨⟨u,w⟩,hp⟩⟩ ⟨v',⟨⟨u',w'⟩,hq⟩⟩ h
    have ev (i : Fin 5) := congrArg (fun g : (cycleGraph 5).Copy F => g i) h
    have hv : v=v' := (hf₁ _).symm.trans ((ev 1).trans (hf₁ _))
    have hu : u=u' := (hf₀ _).symm.trans ((ev 0).trans (hf₀ _))
    have hw : w=w' := (hf₂ _).symm.trans ((ev 2).trans (hf₂ _))
    subst v'; subst u'; subst w'; rfl
  have bound := Fintype.card_le_of_injective f inj
  have cardW : Fintype.card W = ∑ v, ((bare F).degree v*(bare F).degree v-(bare F).degree v) := by
    simp only [W,Fintype.card_sigma,Fintype.card_coe,offDiag_card,card_neighborFinset_eq_degree]
  rw [←cardW,label_card]
  exact bound

theorem degree_bound {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    [DecidableRel (bare F).Adj] (hf : (cycleGraph 4).Free F)
    (size : F.edgeFinset.card = extremalNumber n (cycleGraph 4)) :
    (2*(bare F).edgeFinset.card)^2 ≤ n*(2*(bare F).edgeFinset.card+F.labelledCopyCount (cycleGraph 5)) := by
  classical
  let d : Fin n → ℕ := fun v => (bare F).degree v
  have cauchy : (∑ v,d v)^2 ≤ n*∑ v,(d v)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) univ (fun _ : Fin n => 1) d
  have squares : (∑ v,(d v)^2) = (∑ v,d v) + ∑ v,(d v*d v-d v) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have h := Nat.le_mul_self (d v)
    rw [sq]
    omega
  have count := count_wedges F hf size
  change (∑ v,(d v*d v-d v)) ≤ _ at count
  rw [← (bare F).sum_degrees_eq_twice_card_edges]
  exact cauchy.trans (by rw [squares]; exact Nat.mul_le_mul_left n (Nat.add_le_add_left count _))

private abbrev P := cycleGraph 5

private theorem aut_inj : Function.Injective (fun e : P ≃g P => (e 0,e 1)) := by
  have unique_next : ∀ x y a b : Fin 5,P.Adj x y → P.Adj x a → P.Adj x b →
      a≠y → b≠y → a=b := by decide
  have step : ∀ i : Fin 5,P.Adj i (i+1) := by decide
  have distinct : ∀ i : Fin 5,i+1+1≠i := by decide
  intro f g eq
  have next (i : Fin 5) (at0 : f i=g i) (at1 : f (i+1)=g (i+1)) :
      f (i+1+1)=g (i+1+1) := by
    apply unique_next (f (i+1)) (f i)
    · exact (f.toHom.map_rel' (step i)).symm
    · exact f.toHom.map_rel' (step (i+1))
    · rw [at1]; exact g.toHom.map_rel' (step (i+1))
    · exact f.injective.ne (distinct i)
    · rw [at0]; exact g.injective.ne (distinct i)
  have h0 : f 0=g 0 := congrArg Prod.fst eq
  have h1 : f 1=g 1 := congrArg Prod.snd eq
  have h2 := next 0 h0 h1
  have h3 := next 1 h1 h2
  have h4 := next 2 h2 h3
  apply DFunLike.ext
  intro i
  fin_cases i <;> assumption

theorem five_labels {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.labelledCopyCount (cycleGraph 5) ≤ 10*G.copyCount (cycleGraph 5) := by
  classical
  let S := {D : G.Subgraph // Nonempty (P ≃g D.coe)}
  let base (D : S) : P ≃g D.1.coe := D.property.some
  let : Finite (P ≃g P) := Finite.of_injective _ aut_inj
  let := Fintype.ofFinite (P ≃g P)
  let cover (t : S × (P ≃g P)) : P.Copy G :=
    t.1.1.coeCopy.comp (((base t.1).comp t.2).toCopy)
  have onto : Function.Surjective cover := by
    intro f
    let D : S := ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩
    refine ⟨(D,(base D).symm.comp f.isoToSubgraph),?_⟩
    apply Copy.ext
    intro i
    change ((base D) ((base D).symm (f.isoToSubgraph i))).val=f i
    rw [RelIso.apply_symm_apply]
    rfl
  let A : Finset (Fin 5 × Fin 5) := univ.filter fun (i,j) => P.Adj i j
  have ten : A.card=10 := by decide +revert
  let edgeOf (e : P ≃g P) : ↥A :=
    ⟨(e 0,e 1),mem_filter.mpr ⟨mem_univ _,e.toHom.map_rel' (by decide : P.Adj 0 1)⟩⟩
  have bound := Fintype.card_le_of_injective edgeOf
    (fun _ _ h => aut_inj (congrArg Subtype.val h))
  rw [Fintype.card_coe,ten] at bound
  have sz : Fintype.card S = G.copyCount P := by
    simp only [S,copyCount,Fintype.card_subtype]
  have k := Fintype.card_le_of_surjective cover onto
  rw [Fintype.card_prod,sz] at k
  rw [label_card]
  exact k.trans ((Nat.mul_le_mul_left _ bound).trans_eq (Nat.mul_comm _ _))

theorem labelled_mono {V W : Type*} [Fintype V] [Fintype W]
    {F G : SimpleGraph V} (h : F ≤ G) (H : SimpleGraph W) :
    F.labelledCopyCount H ≤ G.labelledCopyCount H := by
  classical
  let f : H.Copy F → H.Copy G := (Copy.ofLE F G h).comp
  rw [label_card,label_card]
  apply Fintype.card_le_of_injective f
  intro x y eq
  exact Copy.ext fun i => congrArg (fun g : H.Copy G => g i) eq

variable [Fintype V]

theorem clean_loss {F G : SimpleGraph V} (sub : F ≤ G) :
    (bare G).edgeSet.ncard ≤ (bare F).edgeSet.ncard + (G.edgeSet.ncard-F.edgeSet.ncard) := by
  classical
  have incl : (bare G).edgeFinset ⊆ (bare F).edgeFinset ∪ (G.edgeFinset \ F.edgeFinset) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h : Clean G x y := mem_edgeFinset.mp he
      by_cases survives : F.Adj x y
      · apply mem_union_left
        apply mem_edgeFinset.mpr
        exact ⟨survives,fun ⟨z,hx,hy⟩ => h.2 ⟨z,sub hx,sub hy⟩⟩
      · apply mem_union_right
        exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.1,fun hx => survives (mem_edgeFinset.mp hx)⟩
  have h := (card_le_card incl).trans (card_union_le ..)
  rw [card_sdiff_of_subset (edgeFinset_mono sub)] at h
  rwa [←edgeCount _,←edgeCount _,←edgeCount _,←edgeCount _] at h

theorem clean_arcs (G : SimpleGraph V) :
    {p : V × V | G.Adj p.1 p.2 ∧ ¬∃z,G.Adj p.1 z ∧ G.Adj p.2 z}.ncard = 2*(bare G).edgeSet.ncard := by
  classical
  rw [edgeCount,(bare G).two_mul_card_edgeFinset]
  apply ncard_eq_filter_card
  intro p
  rfl

theorem smaller_root {W X n b : ℕ} (le : W≤X) (quad : X^2 ≤ n*(X+b)) : W^2 ≤ n*(W+b) := by
  by_cases h : W≤n
  · calc W^2 = W*W := sq W
         _ ≤ n*(W+b) := Nat.mul_le_mul h (by omega)
  · have hh : n≤X+W := by omega
    zify at le quad hh ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hh)]

theorem extremal_pentagons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (size : G.edgeFinset.card = extremalNumber n (cycleGraph 4) + G.copyCount (cycleGraph 4)) :
    let w := {p : Fin n × Fin n | G.Adj p.1 p.2 ∧ ¬∃z,G.Adj p.1 z ∧ G.Adj p.2 z}.ncard -
      2*G.copyCount (cycleGraph 4)
    w^2 ≤ n*(w+10*G.copyCount (cycleGraph 5)) := by
  classical
  let F := G.killCopies (cycleGraph 4)
  have hf : (cycleGraph 4).Free F := free_killCopies cycleGraph_four_ne_bot
  have sub : F ≤ G := killCopies_le_left
  have ub := card_edgeFinset_le_extremalNumber (G:=F) hf
  rw [←edgeCount] at ub
  have upper : F.edgeSet.ncard ≤ extremalNumber n (cycleGraph 4) := by simpa using ub
  have low := le_card_edgeFinset_killCopies_add_copyCount (G:=G) (H:=cycleGraph 4)
  rw [←edgeCount _,←edgeCount _] at low
  change G.edgeSet.ncard ≤ F.edgeSet.ncard+_ at low
  rw [←edgeCount] at size
  have exactSize : F.edgeSet.ncard=extremalNumber n (cycleGraph 4) := by omega
  have d := degree_bound F hf (by rw [←edgeCount]; exact exactSize)
  rw [←edgeCount] at d
  have bound := (labelled_mono sub (cycleGraph 5)).trans (five_labels G)
  have combined := d.trans (Nat.mul_le_mul_left n (Nat.add_le_add_left bound _))
  dsimp only
  rw [clean_arcs]
  apply smaller_root (X:=2*(bare F).edgeSet.ncard) _ combined
  have loss := clean_loss sub
  omega

end Erdos60Pentagon

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1.H1 :=
  fun _ G _ h => Erdos60Pentagon.extremal_pentagons G h
