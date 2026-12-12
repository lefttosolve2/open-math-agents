import OMAStatements.S_mo_508381
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Finset Set
open scoped Classical
namespace OMA.S_mo_508381
noncomputable section
variable {E : Type} [NormedAddCommGroup E]

private lemma first_step (b a x : E) (l : List E) :
    walk b a l ≤ dist a x + walk b x l := by
  cases l with
  | nil => simpa [walk] using dist_triangle a x b
  | cons y r =>
    simp only [walk]
    linarith [dist_triangle a x y]

private lemma shorten (a b : E) (S : Finset E) (l : List E) :
    ∃ r : List E, r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ l ∧ x ∈ S ∧ x ≠ b) ∧
      walk b a r ≤ walk b a l := by
  induction l generalizing a with
  | nil => exact ⟨[],by simp,by simp,le_rfl⟩
  | cons x l ih =>
    obtain ⟨r,hr,hmem,hcost⟩ := ih x
    by_cases h : x ∈ S ∧ x ≠ b ∧ x ∉ l
    · refine ⟨x::r,List.nodup_cons.mpr ⟨fun h' => h.2.2 ((hmem x).mp h').1,hr⟩,?_,?_⟩
      · intro y
        by_cases e : y=x
        · subst y; simp [h.1,h.2.1]
        · simp [e,hmem]
      · simpa only [walk] using add_le_add_right hcost (dist a x)
    · refine ⟨r, hr, ?_, (first_step b a x r).trans ?_⟩
      · intro y
        by_cases e : y=x
        · subst y; simp only [hmem,List.mem_cons]; tauto
        · simp [e,hmem]
      · simpa only [walk] using add_le_add_right hcost (dist a x)

private lemma simple (S : Finset E) (a : E) (ha : a ∈ S) {R : ℝ} (h : Can S a R) :
    ∃ r : List E, (a::r).Nodup ∧ (∀ x, x ∈ a::r ↔ x ∈ S) ∧ walk a a r ≤ R := by
  obtain ⟨l,hl,hc⟩ := h
  obtain ⟨r,hr,he,hw⟩ := shorten a a S l
  refine ⟨r,List.nodup_cons.mpr ⟨fun h' => ((he a).mp h').2.2 rfl,hr⟩, ?_,hw.trans hc⟩
  intro x
  by_cases e : x = a
  · subst x; simp [ha]
  · simp only [List.mem_cons,e,false_or,he,ne_eq,not_false_eq_true,and_true]
    exact ⟨And.right, fun hx => ⟨(List.mem_cons.mp (hl x hx)).resolve_left e,hx⟩⟩

omit [NormedAddCommGroup E] in
private lemma count_eq {S : Finset E} {a : E} {l : List E} (hd : (a::l).Nodup)
    (he : ∀ x, x ∈ a::l ↔ x ∈ S) : (S.card:ℝ) = l.length+1 := by
  have h : S = (a::l).toFinset := by ext x; simp only [List.mem_toFinset, he]
  rw [h,List.toFinset_card_of_nodup hd,List.length_cons]
  simp

private lemma step_gap {S : Finset E} (g : GridLike S) (a b : E) (l : List E)
    (hb : b ∈ S) (hs : ∀ x ∈ a::l, x ∈ S)
    (hd : (a::l).Nodup) (hn : b ∉ l) (hend : l = [] → a ≠ b) :
    (UnitSteps b a l ∧ walk b a l = (l.length:ℝ)+1) ∨
    (l.length:ℝ)+1+1/3 ≤ walk b a l := by
  induction l generalizing a with
  | nil =>
    rcases g a (hs a (by simp)) b hb (hend rfl) with h|h
    · left; simp [UnitSteps,walk,h]
    · right; simp only [walk,List.length_nil,Nat.cast_zero]; linarith
  | cons x l ih =>
    obtain ⟨hnx,ht⟩ := List.nodup_cons.mp hd
    have htail : ∀ y ∈ x::l, y ∈ S := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hne : a ≠ x := fun e => hnx (by simp [e])
    have he : x ≠ b := fun e => hn (by simp [e])
    have hi := ih x htail ht (fun h => hn (List.mem_cons_of_mem _ h)) (fun _ => he)
    simp only [walk,UnitSteps,List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases g a (hs a (by simp)) x (htail x (by simp)) hne with h|h
    · rcases hi with ⟨u,w⟩|w
      · exact .inl ⟨⟨h,u⟩,by linarith⟩
      · exact .inr (by linarith)
    · right
      rcases hi with ⟨_,w⟩|w <;> linarith

private lemma unit_length {a b : E} {l : List E} (h : UnitSteps b a l) :
    walk b a l = (l.length:ℝ)+1 := by
  induction l generalizing a with
  | nil => simpa [walk,UnitSteps] using h
  | cons x l ih =>
    rw [UnitSteps] at h
    simp only [walk,h.1,ih h.2,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

private lemma grid {S : Finset E} {a : E} (ha : a ∈ S) (g : GridLike S) (n : 3 ≤ S.card)
    (h : Can S a (S.card + (1:ℝ)/4)) : UnitCycle S a := by
  obtain ⟨r,hd,he,hw⟩ := simple S a ha h
  have hc := count_eq hd he
  have hn : r = [] → a ≠ a := by
    intro h'
    subst r
    simp at hc
    have : (3:ℝ) ≤ S.card := by exact_mod_cast n
    linarith
  refine ⟨r,hd,he,?_⟩
  rcases step_gap g a a r ha (fun x hx => (he x).mp hx) hd
      (List.nodup_cons.mp hd).1 hn with h'|h'
  · exact h'.1
  · linarith


private lemma fresh [NormedSpace ℝ E] (x y : E) (h : x ≠ y) (V : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∉ V, inside (x,y) z ∧ dist x z ≤ δ := by
  let f : ℝ → E := fun t => x + t • (y-x)
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hi : Function.Injective f := by
    intro t u he
    apply smul_left_injective ℝ (sub_ne_zero.mpr (Ne.symm h))
    exact add_left_cancel he
  have ht : 0 < min 1 (δ/‖y-x‖) := lt_min one_pos (div_pos hδ hp)
  obtain ⟨z,⟨t,⟨h₀,h₁⟩,rfl⟩,hz⟩ :=
    ((Set.Ioo_infinite ht).image hi.injOn).exists_notMem_finset V
  refine ⟨f t,hz,⟨t,h₀,(lt_min_iff.mp h₁).1,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  simp only [f,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h₀]
  exact ((lt_div_iff₀ hp).mp (lt_min_iff.mp h₁).2).le

private lemma detour (a b x z : E) (l : List E) (hx : x ∈ a::l) :
    ∃ r : List E, (∀ y ∈ a::l, y ∈ a::r) ∧ z ∈ a::r ∧
      walk b a r = walk b a l + 2*dist x z := by
  induction l generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨[z,a],by simp,by simp,?_⟩
    simp only [walk,dist_comm z a]
    ring
  | cons c l ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst x
      refine ⟨z::a::c::l,?_,by simp,?_⟩
      · simp only [List.mem_cons]; tauto
      · simp only [walk,dist_comm z a]; ring
    · obtain ⟨r,hr,hz,hw⟩ := ih c he
      refine ⟨c::r,?_,List.mem_cons_of_mem _ hz,?_⟩
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hr y))
      · simp only [walk,hw]; ring

private lemma decorate [NormedSpace ℝ E] (S : Finset E) (a : E) (edges : List (E × E))
    (h : ∀ e ∈ edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2)
    (η : ℝ) (hη : 0 < η) : ∃ Z : List E,
      Z.Nodup ∧ (∀ z ∈ Z, z ∉ S) ∧ List.Forall₂ inside edges Z ∧
      ∀ R : ℝ, Can S a R → Can (S ∪ Z.toFinset) a (R+η) := by
  induction edges generalizing η with
  | nil =>
    refine ⟨[],by simp,by simp,.nil,?_⟩
    rintro R ⟨l,hl,hw⟩
    exact ⟨l,by simpa using hl,by linarith⟩
  | cons e r ih =>
    obtain ⟨T,ht,hd,hf,hc⟩ := ih (fun d he => h d (List.mem_cons_of_mem _ he))
      (η/2) (by positivity)
    obtain ⟨hx,_,hne⟩ := h e (by simp)
    obtain ⟨z,hz,hz',hw⟩ := fresh e.1 e.2 hne (S ∪ T.toFinset)
      (show 0 < η/4 by positivity)
    simp only [Finset.mem_union,List.mem_toFinset,not_or] at hz
    refine ⟨z::T, List.nodup_cons.mpr ⟨hz.2,ht⟩, ?_,.cons hz' hf,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hz.1
      · exact hd y hy
    · intro R hR
      obtain ⟨l,hl,hw'⟩ := hc R hR
      obtain ⟨v,hv,hzv,hc'⟩ := detour a a e.1 z l (hl _ (Finset.mem_union_left _ hx))
      refine ⟨v,?_,by linarith⟩
      intro y hy
      simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons] at hy
      rcases hy with hys|rfl|hyt
      · exact hv _ (hl _ (Finset.mem_union_left _ hys))
      · exact hzv
      · exact hv _ (hl _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hyt)))


private lemma through (b x a : E) (l : List E) (hx : x ∈ a::l) :
    dist a x + dist x b ≤ walk b a l := by
  induction l generalizing x a with
  | nil => simp only [List.mem_singleton] at hx; subst a; simp [walk]
  | cons c r ih =>
    rw [walk]
    rcases List.mem_cons.mp hx with e|h
    · subst x
      have hw := ih c c (by simp)
      simp at hw
      simpa using (dist_triangle a c b).trans (add_le_add_right hw _)
    · linarith [ih x c h, dist_triangle a c x]

private lemma sorted_len (f : ℝ → E) (hf : Isometry f) (a b : ℝ) (l : List ℝ)
    (hab : a ≤ b) (hs : l.Pairwise (· ≤ ·)) (hc : ∀ x ∈ l, x ∈ Icc a b) :
    walk (f a) (f a) (l.map f ++ [f b]) = 2*(b-a) := by
  suffices h : ∀ t : ℝ, t ≤ b → (∀ x ∈ l, x ∈ Icc t b) →
      walk (f a) (f t) (l.map f ++ [f b]) = (b-t)+(b-a) by
    rw [h a hab hc]; ring
  clear hc
  induction l with
  | nil =>
    intro t ht _
    simp [walk,hf.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr hab)]
  | cons x l ih =>
    intro t _ h
    have hx := h x (by simp)
    obtain ⟨hp,hs⟩ := List.pairwise_cons.mp hs
    have htail : ∀ y ∈ l, y ∈ Icc x b :=
      fun y hy => ⟨hp y hy,(h y (List.mem_cons_of_mem _ hy)).2⟩
    simp only [List.map_cons,List.cons_append,walk,ih hs x hx.2 htail,
      hf.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1)]
    ring

private lemma easy (S : Finset E) (f : ℝ → E) (hf : Isometry f) (a b : ℝ)
    (hab : a ≤ b) (_ : f a ∈ S) (hb : f b ∈ S)
    (hc : ∀ x ∈ S, ∃ s ∈ Icc a b, f s = x) (R : ℝ) :
    Can S (f a) R ↔ 2*(b-a) ≤ R := by
  constructor
  · rintro ⟨l,hl,hw⟩
    have h := (through (f a) (f b) (f a) l (hl _ hb)).trans hw
    rw [dist_comm (f a) (f b),hf.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    linarith
  · intro hr
    choose t ht he using fun x : ↥S => hc x.val x.property
    let D := S.attach.image t
    let l := D.sort (· ≤ ·)
    have hl : ∀ x ∈ l, x ∈ Icc a b := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
      exact ht y
    refine ⟨l.map f ++ [f b], ?_, (sorted_len f hf a b l hab
      (Finset.pairwise_sort _ _) hl).le.trans hr⟩
    intro x hx
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨t ⟨x,hx⟩, (Finset.mem_sort _).mpr
      (Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_attach _ _,rfl⟩), he ⟨x,hx⟩⟩

end
end OMA.S_mo_508381

open OMA.S_mo_508381
theorem OMA.solution : type_of% @OMA.S_mo_508381.main := by
  intro E _ _
  refine ⟨?_,easy⟩
  intro S a ha edges he η hη
  obtain ⟨Z,hd,hz,hf,hc⟩ := decorate S a edges he η hη
  have hs (R : ℝ) : Can (S ∪ Z.toFinset) a R → Can S a R := by
    rintro ⟨l,hl,hw⟩
    exact ⟨l,fun x hx => hl x (Finset.mem_union_left _ hx),hw⟩
  refine ⟨Z,hd,hz,hf,fun R => ⟨hc R,hs R⟩,?_⟩
  intro g n h
  refine ⟨fun ht => grid ha g n (hs _ ht),?_⟩
  rintro ⟨l,hnd,hm,hu⟩
  have ht : Can S a S.card := ⟨l,fun x hx => (hm x).mpr hx,
    (unit_length hu).le.trans (count_eq hnd hm).ge⟩
  obtain ⟨r,hr,hw⟩ := hc _ ht
  exact ⟨r,hr,by linarith⟩


