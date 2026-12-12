import OMAStatements.S_mo_393256
import Mathlib

-- Problem: mo-393256
-- Upstream: https://mathoverflow.net/questions/393256
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_393256
open OMA.S_mo_393256
variable {V : Type} {K : SimpComplex V} {s a b : V → Bool} {c d : List (V → Bool)}

lemma strictUp (h : sStrict a b) (g : sSubset b s) : sStrict a s := by
  obtain ⟨f, v, hv, ha⟩ := h
  exact ⟨fun x hx => g x (f x hx), v, g v hv, ha⟩

lemma ne (h : sStrict a b) : a ≠ b := by
  rintro rfl
  obtain ⟨_, v, h₁, h₂⟩ := h
  simp_all

lemma desc : IsStrictDesc c ↔ c.Pairwise (fun x y => sStrict y x) := by
  induction c with
  | nil => simp [IsStrictDesc]
  | cons x l ih =>
    cases l with
    | nil => simp [IsStrictDesc]
    | cons y l =>
      rw [IsStrictDesc, ih, List.pairwise_cons (a := x)]
      constructor
      · rintro ⟨h, g⟩
        refine ⟨?_, g⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact strictUp ((List.pairwise_cons.mp g).1 z hz) h.1
      · exact fun h => ⟨h.1 y (by simp), h.2⟩

lemma splitD : IsStrictDesc (c ++ d) ↔ IsStrictDesc c ∧ IsStrictDesc d ∧
    ∀ x ∈ c, ∀ y ∈ d, sStrict y x := by
  simp only [desc, List.pairwise_append]

lemma lastD : chainLast (c ++ [s]) = some s := by
  induction c with
  | nil => rfl
  | cons x xs ih => cases xs <;> exact ih

lemma decomp (h : c ≠ []) : ∃ l x, c = l ++ [x] := by
  exact ⟨c.dropLast, c.getLast h, (List.dropLast_append_getLast h).symm⟩

lemma bottom (h : IsSdSimplex K c) :
    ∃ x ∈ c, chainLast c = some x ∧ ∀ y ∈ c, sSubset x y := by
  obtain ⟨l,x,rfl⟩ := decomp h.1
  refine ⟨x, by simp, lastD, ?_⟩
  intro y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact ((splitD.mp h.2.2).2.2 y hy x (by simp)).1
  · exact fun _ t => t

lemma insertD (hs : K.mem s) :
    IsSdSimplex K (c ++ s :: d) ↔
    (c = [] ∨ InDualBdry K s c) ∧ (d = [] ∨ InSdBdry K s d) := by
  have hd : IsStrictDesc (s :: d) ↔ (∀ y ∈ d, sStrict y s) ∧ IsStrictDesc d := by
    rw [desc, List.pairwise_cons, desc]
  constructor
  · intro h
    obtain ⟨hc, ht, cross⟩ := splitD.mp h.2.2
    exact ⟨or_iff_not_imp_left.mpr fun hn =>
      ⟨⟨hn, fun x hx => h.2.1 x (by simp [hx]), hc⟩,
        fun x hx => cross x hx s (by simp)⟩,
      or_iff_not_imp_left.mpr fun hn =>
      ⟨⟨hn, fun x hx => h.2.1 x (by simp [hx]), (hd.mp ht).2⟩, (hd.mp ht).1⟩⟩
  · rintro ⟨hc, ht⟩
    have left : IsStrictDesc c ∧ ∀ x ∈ c, K.mem x ∧ sStrict s x := by
      rcases hc with rfl | h
      · simp [IsStrictDesc]
      exact ⟨h.1.2.2, fun x hx => ⟨h.1.2.1 x hx, h.2 x hx⟩⟩
    have right : IsStrictDesc d ∧ ∀ x ∈ d, K.mem x ∧ sStrict x s := by
      rcases ht with rfl | h
      · simp [IsStrictDesc]
      exact ⟨h.1.2.2, fun x hx => ⟨h.1.2.1 x hx, h.2 x hx⟩⟩
    refine ⟨by simp, ?_, splitD.mpr ⟨left.1,
      hd.mpr ⟨fun y hy => (right.2 y hy).2, right.1⟩, ?_⟩⟩
    · simp only [List.mem_append, List.mem_cons]
      rintro x (hx | rfl | hx)
      · exact (left.2 x hx).1
      · exact hs
      · exact (right.2 x hx).1
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (left.2 x hx).2
      · exact strictUp (right.2 y hy).2 (left.2 x hx).2.1

lemma mapped {W : Type} {L : SimpComplex W} (f : (V → Bool) → W → Bool)
    (h : IsSdSimplex K c) (hm : ∀ x ∈ c, L.mem (f x))
    (hf : ∀ x ∈ c, ∀ y ∈ c, sStrict y x → sStrict (f y) (f x)) :
    IsSdSimplex L (c.map f) := by
  refine ⟨by simpa using h.1, by simpa using hm, desc.mpr ?_⟩
  rw [List.pairwise_map]
  exact (desc.mp h.2.2).imp_of_mem (fun hx hy => hf _ hx _ hy)

lemma restore (h : sSubset s a) : sUnion s (sDiff a s) = a := by
  funext v
  specialize h v
  simp [sUnion, sDiff]
  cases e : s v <;> simp_all

lemma removeS (h : sDisjoint s a) : sDiff (sUnion s a) s = a := by
  funext v
  specialize h v
  simp [sDiff, sUnion]
  cases e : s v <;> simp_all

lemma forwardD (h : InDualBdry K s c) :
    IsSdSimplex (linkComplex K s) (dualToLink s c) := by
  apply mapped _ h.1
  · intro x hx
    obtain ⟨sub, v, hv, nv⟩ := h.2 x hx
    refine ⟨K.down_closed (h.1.2.1 x hx) ⟨v, by simp [sDiff, hv, nv]⟩
      (fun w hw => (Bool.and_eq_true_iff.mp hw).1), ?_, ?_⟩
    · intro w hw
      simp [sDiff, hw]
    · rw [restore sub]
      exact h.1.2.1 x hx
  · rintro x _ y hy ⟨sub, v, hv, nv⟩
    have ns : s v = false := by
      have := (h.2 y hy).1 v
      grind
    simp only [sSubset, sStrict, sDiff, Bool.and_eq_true_iff]
    exact ⟨fun w hw => ⟨sub w hw.1, hw.2⟩, v, ⟨hv, by simp [ns]⟩, by simp [nv]⟩

lemma backwardD (h : IsSdSimplex (linkComplex K s) c) :
    InDualBdry K s (linkToDual s c) := by
  constructor
  · apply mapped _ h (fun x hx => (h.2.1 x hx).2.2)
    rintro x hx y _ ⟨sub, v, hv, nv⟩
    have ns : s v = false := by
      have := (h.2.1 x hx).2.1 v
      grind
    simp only [sStrict, sSubset, sUnion, Bool.or_eq_true]
    exact ⟨fun w hw => hw.imp_right (sub w), v, .inr hv, by simp [ns,nv]⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,hv⟩ := K.nonempty x (h.2.1 x hx).1
    have := (h.2.1 x hx).2.1 v
    exact ⟨fun w hw => by simp [sUnion,hw], v, by simp [sUnion,hv], by grind⟩

lemma cancelMap {α β : Type} {l : List α} {f : α → β} {g : β → α}
    (h : ∀ x ∈ l, g (f x) = x) : (l.map f).map g = l := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) h).trans (List.map_id _)

lemma cancelD (h : InDualBdry K s c) : linkToDual s (dualToLink s c) = c :=
  cancelMap fun x hx => restore (h.2 x hx).1

lemma cancelL (h : IsSdSimplex (linkComplex K s) c) : dualToLink s (linkToDual s c) = c :=
  cancelMap fun x hx => removeS (h.2.1 x hx).2.1

abbrev edgeLink (L : SimpComplex V) :=
  linkComplex (doubleSuspComplex L) doubleSuspEdge

lemma embedM (h : K.mem a) : (edgeLink K).mem (embedInDoubleSusp a) := by
  have hn := K.nonempty a h
  simp [edgeLink, linkComplex, doubleSuspComplex, suspComplex, sUnion, sDisjoint,
    sNonempty, Sum.exists, Sum.forall, Bool.forall_bool, Bool.exists_bool,
    doubleSuspEdge, embedInDoubleSusp, h] at *
  tauto

variable {t : Sum Bool (Sum Bool V) → Bool}

lemma projectM (h : (edgeLink K).mem t) :
    K.mem (projFromDoubleSusp t) ∧ embedInDoubleSusp (projFromDoubleSusp t) = t := by
  simp [edgeLink, linkComplex, doubleSuspComplex, suspComplex, sUnion, sDisjoint,
    sNonempty, Sum.exists, Sum.forall, Bool.forall_bool, Bool.exists_bool,
    doubleSuspEdge] at h
  constructor
  · unfold projFromDoubleSusp
    grind
  · funext x
    rcases x with (_ | _ ) | ((_ | _) | v) <;>
      simp [embedInDoubleSusp, projFromDoubleSusp] <;> grind

lemma embedC (h : IsSdSimplex K c) :
    IsSdSimplex (edgeLink K) (c.map embedInDoubleSusp) := by
  apply mapped _ h (fun x hx => embedM (h.2.1 x hx))
  intro x _ y _ g
  simpa [sStrict, sSubset, Sum.exists, Sum.forall, Bool.forall_bool, Bool.exists_bool,
    embedInDoubleSusp] using g

lemma projectC {l : List (Sum Bool (Sum Bool V) → Bool)} (h : IsSdSimplex (edgeLink K) l) :
    IsSdSimplex K (l.map projFromDoubleSusp) := by
  apply mapped _ h (fun x hx => (projectM (h.2.1 x hx)).1)
  intro x hx y hy g
  rw [← (projectM (h.2.1 x hx)).2, ← (projectM (h.2.1 y hy)).2] at g
  simpa [sStrict, sSubset, Sum.exists, Sum.forall, Bool.forall_bool, Bool.exists_bool,
    embedInDoubleSusp] using g

lemma triangle (v : Fin 3) :
    bdDelta2.mem (fin3Single v) ∧
    ∀ η, (linkComplex bdDelta2 (fin3Single v)).mem η ↔
      ∃ w : Fin 3, w ≠ v ∧ η = fin3Single w := by
  fin_cases v <;> simp [bdDelta2, linkComplex, fin3Single, sNonempty, sDisjoint,
    sUnion, funext_iff, Fin.forall_fin_succ, Fin.exists_fin_succ] <;> grind

lemma edges (e : Fin 3 → Bool) (he : bdDelta2.mem e)
    (h : ∃ u v : Fin 3, u ≠ v ∧ e u = true ∧ e v = true)
    (η) : ¬ (linkComplex bdDelta2 e).mem η := by
  simp [bdDelta2, linkComplex, sNonempty, sDisjoint, sUnion,
    Fin.forall_fin_succ, Fin.exists_fin_succ] at *
  grind

end OMA.Aux_mo_393256

open OMA.S_mo_393256 OMA.Aux_mo_393256

theorem OMA.solution : type_of% @OMA.S_mo_393256.main := by
  refine ⟨?_, ?_, ?_, triangle, edges⟩
  · intro V K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro s c ⟨h,hl⟩
      obtain ⟨x, _, hx, sub⟩ := bottom h
      rw [hl] at hx
      cases hx
      exact ⟨h, sub⟩
    · exact fun _ _ h => ⟨h.1, fun x hx => (h.2 x hx).1⟩
    · rintro s c ⟨⟨h,hl⟩, hb⟩
      obtain ⟨x, hm, hx, _⟩ := bottom h
      exact ne (hb.2 x hm) (Option.some.inj (hl.symm.trans hx))
    · intro s c h hn
      obtain ⟨x, hm, hx, sub⟩ := bottom h.1
      have eq : x = s := by
        have hs := h.2 x hm
        by_contra he
        apply hn
        refine ⟨h.1, fun y hy => strictUp ⟨hs, ?_⟩ (sub y hy)⟩
        by_contra hh
        apply he
        funext v
        specialize hs v
        grind
      exact ⟨h.1, eq ▸ hx⟩
    · intro c h
      obtain ⟨x, hm, hx, _⟩ := bottom h
      exact ⟨x, h.2.1 x hm, ⟨h,hx⟩, fun _ g => Option.some.inj (g.2.symm.trans hx)⟩
    · intro s c
      constructor
      · intro h
        obtain ⟨x, hm, _, sub⟩ := bottom h.1
        exact ⟨x, h.1.2.1 x hm, h.2 x hm, h.1, sub⟩
      · rintro ⟨x, _, hs, h⟩
        exact ⟨h.1, fun y hy => strictUp hs (h.2 y hy)⟩
    · intro f hf s c h
      constructor
      · intro g v hv
        refine ⟨h, fun x hx w hw => g.2 x hx w ?_⟩
        exact (hf v w |>.mp hw) ▸ hv
      · exact fun g => ⟨h, fun x hx v hv => (g v hv).2 x hx v ((hf v v).mpr rfl)⟩
    · intro s hs
      constructor
      · exact fun c h => ⟨(insertD hs).mpr ⟨.inr h, .inl rfl⟩, lastD⟩
      · rintro c ⟨h,hl⟩
        obtain ⟨l,x,rfl⟩ := decomp h.1
        rw [lastD] at hl
        cases hl
        rcases ((insertD hs).mp h).1 with rfl | g
        · exact .inl rfl
        · exact .inr ⟨l,g,rfl⟩
  · intro V K s hs
    refine ⟨fun _ => forwardD, fun _ => backwardD, fun _ => cancelD, fun _ => cancelL, ?_⟩
    intro c
    constructor
    · rintro ⟨h, _, l, r, rfl, g⟩
      refine ⟨l,r,rfl, ?_, (insertD hs).mp g⟩
      by_cases e : l = []
      · exact .inr (by simpa [e] using h.1)
      · exact .inl e
    · rintro ⟨l,r,rfl,hn,hl,hr⟩
      have g := (insertD (c := l) (d := r) hs).mpr ⟨hl,hr⟩
      obtain ⟨dl,dr,cross⟩ := splitD.mp g.2.2
      have small := List.pairwise_cons.mp (desc.mp dr)
      refine ⟨⟨by simp only [ne_eq, List.append_eq_nil_iff] at *; tauto, ?_, splitD.mpr ⟨dl,desc.mpr small.2,?_⟩⟩,
        ?_, l,r,rfl,g⟩
      · intro x hx
        apply g.2.1
        simp at hx ⊢
        tauto
      · exact fun x hx y hy => strictUp (small.1 y hy) (cross x hx s (by simp)).1
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (ne (cross x hx s (by simp))).symm
        · exact ne (small.1 x hx)
  · intro V L
    refine ⟨?_, fun _ => embedM, fun _ h => (projectM h).1, fun _ => rfl,
      fun _ h => (projectM h).2, fun _ h => projectC (forwardD h),
      fun _ h => backwardD (embedC h), ?_, ?_⟩
    · simp [doubleSuspComplex, suspComplex, sNonempty, Sum.exists, Bool.exists_bool,
        doubleSuspEdge]
    · intro c h
      rw [cancelL (s := doubleSuspEdge) (embedC h)]
      exact cancelMap fun _ _ => rfl
    · intro c h
      have g := forwardD h
      have eq : ((dualToLink doubleSuspEdge c).map projFromDoubleSusp).map
          embedInDoubleSusp = dualToLink doubleSuspEdge c :=
        cancelMap fun x hx => (projectM (g.2.1 x hx)).2
      rw [eq, cancelD h]
