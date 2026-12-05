import OMAStatements.S_mo_127151
import Mathlib
open OMA.S_mo_127151
namespace Compare
variable {V : Type*}
private theorem mono {P Q : List V → Prop} (h : ∀ s, P s → Q s) {x} (hx : InChains P x) : InChains Q x := by
  induction hx with
  | zero => exact .zero
  | basic s hs => exact .basic s (h s hs)
  | sub _ _ ih jh => exact .sub ih jh
private theorem mapped {P Q : List V → Prop} (f : Ch V →+ Ch V) (h : ∀ s, P s → InChains Q (f (gen s))) {x} (hx : InChains P x) : InChains Q (f x) := by
  induction hx with
  | zero => simpa using (InChains.zero : InChains Q 0)
  | basic s hs => exact h s hs
  | sub _ _ ih jh => simpa using InChains.sub ih jh
@[simp] private theorem cg (a : V) (s : List V) : cone a (gen s) = gen (a::s) := by simp [cone, gen]
@[simp] private theorem dg (s : List V) : bd (gen s) = faces s := by simp [bd, gen]
private theorem dc (a : V) (x : Ch V) : bd (cone a x) = x - cone a (bd x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => change bd (cone a (gen s)) = gen s - cone a (bd (gen s)); simp [faces]
  | neg s ih => simp only [map_neg, ih]; abel
  | add x y ih jh => simp [ih,jh]; abel
private theorem ddg (s : List V) : bd (faces s) = 0 := by
  induction s with
  | nil => simp [faces]
  | cons a s ih => simp [faces,dc,ih]
private def inside (s : List V) (n : ℕ) (t : List V) := t.length = n ∧ ∀ v ∈ t, v ∈ s
private theorem faceIn (s : List V) : InChains (inside s (s.length-1)) (faces s) := by
  induction s with
  | nil => exact .zero
  | cons a s ih =>
    rw [faces]; apply InChains.sub
    · apply InChains.basic; exact ⟨by simp, fun _ h => List.mem_cons_of_mem _ h⟩
    · cases s with
      | nil => simp [faces]; exact .zero
      | cons b s =>
        apply mapped (cone a) _ ih
        intro t ht; rw [cg]; apply InChains.basic
        constructor
        · simp_all [inside]
        · intro v hv; simp only [List.mem_cons] at hv ⊢; rcases hv with h|h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons.mp (ht.2 _ h))
private def allLen (n : ℕ) (s : List V) := s.length = n
private def liftF (f : List V → Ch V) : Ch V →+ Ch V := FreeAbelianGroup.lift f
@[simp] private theorem lg (f : List V → Ch V) (s) : liftF f (gen s) = f s := by simp [liftF,gen]
private theorem agree {P : List V → Prop} (f g : Ch V →+ Ch V) (h : ∀ s, P s → f (gen s) = g (gen s)) {x} (hx : InChains P x) : f x = g x := by
  induction hx with
  | zero => simp
  | basic s hs => exact h s hs
  | sub _ _ ih jh => simp [ih,jh]
variable [LinearOrder V]
private def ord (s : List V) := s.Pairwise (· < ·)
private def capF (a : V) (s : List V) : Ch V := if a ∈ s then 0 else gen (a::s)
private noncomputable def cap (a : V) := liftF (capF a)
@[simp] private theorem capg (a : V) (s : List V) : cap a (gen s) = (if a ∈ s then 0 else gen (a::s)) := lg _ _
private theorem capcone (a : V) (x : Ch V) : cap a (cone a x) = 0 := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of s => change cap a (cone a (gen s)) = 0; simp
  | neg s ih => simp [ih]
  | add x y ih jh => simp [ih,jh]
private theorem capAbsent (a : V) (s : List V) (h : a ∉ s) : cap a (faces s) = cone a (faces s) := by
  apply agree _ _ _ (faceIn s)
  intro t ht; simp [show a ∉ t from fun hm => h (ht.2 _ hm)]
private theorem capIdG (a : V) (s : List V) (hs : ord s) (hm : ∀ v ∈ s, a ≤ v) : bd (cap a (gen s)) = gen s - cap a (bd (gen s)) := by
  by_cases h : a ∈ s
  · cases s with
    | nil => simp at h
    | cons b t =>
      obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hs
      have e : a = b := by
        rcases List.mem_cons.mp h with e|e
        · exact e
        · exact False.elim ((not_lt_of_ge (hm _ (by simp))) (hb _ e))
      subst b
      have ha : a ∉ t := fun hh => lt_irrefl a (hb _ hh)
      simp [faces,capcone,ha]
  · simp [h,faces,capAbsent a s h]
private theorem capId (a : V) {P : List V → Prop} (h : ∀ t, P t → ord t ∧ ∀ v ∈ t, a ≤ v) {x} (hx : InChains P x) : bd (cap a x) = x - cap a (bd x) := by
  induction hx with
  | zero => simp
  | basic s hs => exact capIdG _ _ (h _ hs).1 (h _ hs).2
  | sub _ _ ih jh => simp only [map_sub,ih,jh]; abel
private structure Good (n : ℕ) (R H : Ch V →+ Ch V) : Prop where
 
  localR : ∀ s : List V, s.length = n → InChains (fun t => inside s n t ∧ ord t) (R (gen s))
  localH : ∀ s : List V, s.length = n → InChains (inside s (n+1)) (H (gen s))
  fixOrd : ∀ s : List V, s.length = n → ord s → R (gen s) = gen s
 
  cycles : ∀ x, InChains (allLen n) x → bd x = 0 → bd (R x) = 0 ∧ bd (H x) = x - R x
private theorem base : Good 0 (AddMonoidHom.id (Ch V)) 0 := by
 
  constructor
  · intro s hs; have := List.length_eq_zero_iff.mp hs; subst s; exact .basic _ ⟨⟨rfl,fun _ h => h⟩,.nil⟩
  · intro s _; exact .zero
  · intros; rfl
  · intros; simp_all
private theorem faceLoc {s : List V} {n} (hs : s.length = n+1) : InChains (inside s n) (faces s) := by simpa [hs] using faceIn s
 
private theorem stepG {n} {R H : Ch V →+ Ch V} (G : Good n R H) (s : List V) (hs : s.length = n+1) :
    ∃ r h : Ch V, InChains (fun t => inside s (n+1) t ∧ ord t) r ∧ InChains (inside s (n+2)) h ∧ (ord s → r = gen s) ∧ bd r = R (faces s) ∧ bd h = gen s - r - H (faces s) := by
 
  classical
  have fl := faceLoc hs
  have ⟨rcy,hcy⟩ := G.cycles (faces s) (mono (fun _ h => h.1) fl) (ddg s)
  have rl : InChains (fun t => inside s n t ∧ ord t) (R (faces s)) := by
    apply mapped R _ fl; intro t ht
    apply mono _ (G.localR t ht.1); intro u hu
    exact ⟨⟨hu.1.1, fun v hv => ht.2 v (hu.1.2 v hv)⟩,hu.2⟩
  have hl : InChains (inside s (n+1)) (H (faces s)) := by
 
    apply mapped H _ fl; intro t ht
    apply mono _ (G.localH t ht.1); intro u hu
    exact ⟨hu.1, fun v hv => ht.2 v (hu.2 v hv)⟩
  have sne : s.toFinset.Nonempty := by
    cases s with
    | nil => simp at hs
    | cons a t => exact ⟨a, by simp⟩
  let a := s.toFinset.min' sne
  have ha : a ∈ s := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have amin : ∀ v ∈ s, a ≤ v := fun v hv => Finset.min'_le _ _ (List.mem_toFinset.mpr hv)
  have sg : InChains (inside s (n+1)) (gen s) := .basic _ ⟨hs, fun _ hv => hv⟩
  have aux : ∃ r, InChains (fun t => inside s (n+1) t ∧ ord t) r ∧ (ord s → r = gen s) ∧ bd r = R (faces s) := by
    by_cases os : ord s
    · refine ⟨gen s, .basic _ ⟨⟨hs, fun _ hv => hv⟩,os⟩,fun _ => rfl, ?_⟩
      rw [dg]; symm
      have ofl : InChains (fun t => ord t) (faces s) := by
        clear * - os
        induction s with
        | nil => exact .zero
        | cons a t ih =>
          obtain ⟨hlt,ot⟩ := List.pairwise_cons.mp os
          rw [faces]; apply InChains.sub (.basic _ ot)
          have fi : InChains (fun u => u.Sublist t) (faces t) := by
            clear * - t
            induction t with
            | nil => exact .zero
            | cons b u ih =>
              rw [faces]; apply InChains.sub
              · apply InChains.basic; exact (List.Sublist.refl _).cons _
              apply mapped _ _ ih; intro w hw; rw [cg]; exact .basic _ (hw.cons₂ _)
          apply mapped _ _ fi; intro u hu; rw [cg]; exact .basic _ ((List.pairwise_cons.mpr ⟨fun v hv => hlt v (hu.subset hv),ot.sublist hu⟩))
      -- Use the sublist carrier to keep the length and the order simultaneously.
      have both : InChains (fun t => t.Sublist s ∧ t.length = s.length-1) (faces s) := by
        clear * - s
        induction s with
        | nil => exact .zero
        | cons a t ih =>
          rw [faces]; apply InChains.sub (.basic _ ⟨(List.Sublist.refl _).cons _,by simp⟩)
          cases t with
          | nil => simp [faces]; exact .zero
          | cons b t =>
            apply mapped _ _ ih; intro w hw; rw [cg]; apply InChains.basic
            exact ⟨hw.1.cons₂ _, by simpa using hw.2⟩
      exact agree R (AddMonoidHom.id _) (fun t ht => G.fixOrd t (by simpa [hs] using ht.2) (os.sublist ht.1)) both
    · refine ⟨cap a (R (faces s)), ?_,fun o => (os o).elim, ?_⟩
      · apply mapped _ _ rl; intro t ht; rw [capg]; split
        · exact .zero
        · rename_i h; apply InChains.basic; refine ⟨⟨by simp [ht.1.1], ?_⟩, List.pairwise_cons.mpr ⟨?_, ht.2⟩⟩
          · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
            · exact ha
            · exact ht.1.2 v hv
          · intro v hv; exact lt_of_le_of_ne (amin v (ht.1.2 v hv)) (fun e => h (e ▸ hv))
      · rw [capId a (fun t ht => ⟨ht.2, fun v hv => amin v (ht.1.2 v hv)⟩) rl, rcy, map_zero, sub_zero]
  obtain ⟨r,hr,hfix,br⟩ := aux
  let u := gen s - r - H (faces s)
  have bu : bd u = 0 := by simp [u,br,hcy]
  refine ⟨r,cone a u,hr,?_,hfix,br,?_⟩
  · apply mapped _ _ (InChains.sub (InChains.sub sg (mono (fun _ h => h.1) hr)) hl)
    intro t ht; rw [cg]; apply InChains.basic; refine ⟨by simp [ht.1], ?_⟩
    intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · exact ha
    · exact ht.2 v hv
 
  · rw [dc,bu,map_zero,sub_zero]
private theorem nextG {n} {R H : Ch V →+ Ch V} (G : Good n R H) : ∃ S T : Ch V →+ Ch V, Good (n+1) S T ∧ ∀ x, InChains (allLen (n+1)) x → bd (S x) = R (bd x) := by
  classical
  have ex (s : List V) : ∃ r h : Ch V, s.length = n+1 → InChains (fun t => inside s (n+1) t ∧ ord t) r ∧ InChains (inside s (n+2)) h ∧ (ord s → r = gen s) ∧ bd r = R (faces s) ∧ bd h = gen s - r - H (faces s) := by
    by_cases e : s.length = n+1
    · obtain ⟨r,h,hh⟩ := stepG G s e; exact ⟨r,h,fun _ => hh⟩
    · exact ⟨0,0,fun q => (e q).elim⟩
  choose r h spec using ex
  let S := liftF r
  let T := liftF h
  have chain (x) (hx : InChains (allLen (n+1)) x) : bd (S x) = R (bd x) := by
    apply agree (bd.comp S) (R.comp bd) _ hx
    intro s hs; simpa [S] using (spec s hs).2.2.2.1
  refine ⟨S,T,⟨?_,?_,?_,?_⟩,chain⟩
  · intro s hs; simpa [S] using (spec s hs).1
  · intro s hs; simpa [T] using (spec s hs).2.1
  · intro s hs os; simpa [S] using (spec s hs).2.2.1 os
  · intro x hx bx
    have ht : bd (T x) = x - S x - H (bd x) := by
      have p := agree (bd.comp T) (AddMonoidHom.id (Ch V) - S - H.comp bd) (P := allLen (n+1)) (fun s hs => by simpa [T,S] using (spec s hs).2.2.2.2) hx
      simpa using p
    exact ⟨by simp [chain x hx,bx], by simpa [bx] using ht⟩
private theorem existsG (n : ℕ) : ∃ R H : Ch V →+ Ch V, Good n R H := by
  induction n with
  | zero => exact ⟨_,_,base⟩
  | succ n ih => obtain ⟨R,H,G⟩ := ih; obtain ⟨S,T,G',_⟩ := nextG G; exact ⟨S,T,G'⟩
end Compare
open Compare
theorem OMA.solution : type_of% @OMA.S_mo_127151.main := by
  intro V _ X hX k
  dsimp only
  obtain ⟨R,H,G⟩ := existsG (V := V) (k+1)
  have memX {s t : List V} (hs : s.toFinset ∈ X) (ht : ∀ v ∈ t, v ∈ s) : t.toFinset ∈ X := by
    apply hX _ hs; intro v hv; exact List.mem_toFinset.mpr (ht v (List.mem_toFinset.mp hv))
  constructor
  · intro x hx bx
    obtain ⟨rb,hb⟩ := G.cycles x (mono (fun _ h => h.1) hx) bx
    refine ⟨R x,H x,?_,rb,?_,hb.symm⟩
    · apply mapped R _ hx; intro s hs
      exact mono (fun _ ht => ⟨⟨ht.1.1,memX hs.2 ht.1.2⟩,ht.2⟩) (G.localR s hs.1)
    · apply mapped H _ hx; intro s hs
      exact mono (fun _ ht => ⟨ht.1,memX hs.2 ht.2⟩) (G.localH s hs.1)
  · intro x z hx hz bz
    obtain ⟨S,T,G',chain⟩ := nextG G
    refine ⟨S z,?_,?_⟩
    · apply mapped S _ hz; intro s hs
      exact mono (fun _ ht => ⟨⟨ht.1.1,memX hs.2 ht.1.2⟩,ht.2⟩) (G'.localR s hs.1)
    · rw [chain z (mono (fun _ h => h.1) hz), bz]
      exact agree R (AddMonoidHom.id _) (fun s hs => G.fixOrd s hs.1.1 hs.2) hx
