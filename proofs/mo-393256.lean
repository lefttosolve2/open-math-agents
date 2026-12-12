import OMAStatements.S_mo_393256
import Mathlib

open OMA.S_mo_393256

namespace OMA.P_mo_393256

variable {V : Type} {K : SimpComplex V} {a b d : V → Bool} {c : List (V → Bool)}

theorem strictTrans (h : sStrict a b) (k : sStrict b d) : sStrict a d := by
  obtain ⟨v, hv, ha⟩ := h.2
  exact ⟨fun w hw => k.1 w (h.1 w hw), v, k.1 v hv, ha⟩

theorem strictNe (h : sStrict a b) : a ≠ b := by
  rintro rfl
  obtain ⟨v, ht, hf⟩ := h.2
  simp_all

theorem strictOfSub (h : sSubset a b) (hn : a ≠ b) : sStrict a b := by
  classical
  refine ⟨h, ?_⟩
  by_contra! he
  apply hn
  funext v
  cases ha : a v <;> cases hb : b v <;> simp_all [sSubset]

abbrev Desc {W : Type} := List.Pairwise (fun a b : W → Bool => sStrict b a)

theorem descIff (c : List (V → Bool)) : IsStrictDesc c ↔ Desc c := by
  induction c with
  | nil => simp [IsStrictDesc, Desc]
  | cons a tail ih =>
    cases tail with
    | nil => simp [IsStrictDesc, Desc]
    | cons b rest =>
      rw [IsStrictDesc, ih]
      simp only [Desc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hab, hbr, hr⟩
        exact ⟨⟨hab, fun z hz => strictTrans (hbr z hz) hab⟩, hbr, hr⟩
      · rintro ⟨⟨hab, _⟩, hbr, hr⟩
        exact ⟨hab, hbr, hr⟩

theorem lastEq (c : List (V → Bool)) : chainLast c = c.getLast? := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest => simpa [chainLast] using ih

theorem lastSplit {c : List (V → Bool)} : chainLast c = some a ↔ ∃ p, c = p ++ [a] := by
  rw [lastEq, List.getLast?_eq_some_iff]

theorem sdIff {c : List (V → Bool)} :
    IsSdSimplex K c ↔ c ≠ [] ∧ (∀ x ∈ c, K.mem x) ∧ Desc c := by
  simp only [IsSdSimplex, descIff]

theorem sdMap {W : Type} {J : SimpComplex W} {c : List (V → Bool)} {f : (V → Bool) → W → Bool}
    {P : (V → Bool) → Prop} (hc : IsSdSimplex K c) (hp : ∀ x ∈ c, P x)
    (hm : ∀ x, K.mem x → P x → J.mem (f x))
    (hs : ∀ x y, P x → P y → sStrict x y → sStrict (f x) (f y)) :
    IsSdSimplex J (c.map f) := by
  obtain ⟨hne, hmem, hd⟩ := sdIff.mp hc
  refine sdIff.mpr ⟨by simpa using hne, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hm x (hmem x hx) (hp x hx)
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hx hy h => hs _ _ (hp _ hy) (hp _ hx) h) hd

theorem partsOne (V : Type) (K : SimpComplex V) :
    (∀ σ c, InOpenDual K σ c → InClosedDual K σ c) ∧
    (∀ σ c, InDualBdry K σ c → InClosedDual K σ c) ∧
    (∀ σ c, ¬ (InOpenDual K σ c ∧ InDualBdry K σ c)) ∧
    (∀ σ c, InClosedDual K σ c → ¬ InDualBdry K σ c → InOpenDual K σ c) ∧
    (∀ c, IsSdSimplex K c →
      ∃ σ, K.mem σ ∧ InOpenDual K σ c ∧ ∀ σ', InOpenDual K σ' c → σ' = σ) ∧
    (∀ σ c, InDualBdry K σ c ↔ ∃ τ, K.mem τ ∧ sStrict σ τ ∧ InClosedDual K τ c) ∧
    (∀ (eqb : V → V → Bool), (∀ x y, eqb x y = true ↔ x = y) →
      ∀ σ c, IsSdSimplex K c →
        (InClosedDual K σ c ↔ ∀ v, σ v = true → InClosedDual K (eqb v) c)) ∧
    (∀ σ, K.mem σ →
      (∀ c, InDualBdry K σ c → InOpenDual K σ (c ++ [σ])) ∧
      (∀ c, InOpenDual K σ c → c = [σ] ∨ ∃ c', InDualBdry K σ c' ∧ c = c' ++ [σ])) := by
  have split : ∀ c : List (V → Bool), c ≠ [] → ∃ σ p, c = p ++ [σ] := by
    intro c hc
    exact ⟨c.getLast hc, List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hc)⟩
  have before : ∀ (p : List (V → Bool)) σ, IsSdSimplex K (p ++ [σ]) →
      Desc p ∧ ∀ τ ∈ p, sStrict σ τ := by
    intro p σ h
    have h' := List.pairwise_append.mp (sdIff.mp h).2.2
    exact ⟨h'.1, fun τ ht => h'.2.2 τ ht σ (by simp)⟩
  have closed : ∀ σ c, InOpenDual K σ c → InClosedDual K σ c := by
    intro σ c h
    obtain ⟨p, rfl⟩ := lastSplit.mp h.2
    refine ⟨h.1, fun τ ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact (before p σ h.1).2 τ ht |>.1
    · have he := List.mem_singleton.mp ht
      subst τ
      exact fun _ hv => hv
  refine ⟨closed, fun _ _ h => ⟨h.1, fun x hx => (h.2 x hx).1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro σ c ⟨ho, hb⟩
    obtain ⟨p, rfl⟩ := lastSplit.mp ho.2
    exact strictNe (hb.2 σ (by simp)) rfl
  · intro σ c hc hn
    obtain ⟨τ, p, rfl⟩ := split c hc.1.1
    by_cases he : σ = τ
    · subst τ
      exact ⟨hc.1, lastSplit.mpr ⟨p, rfl⟩⟩
    · exfalso
      apply hn
      have hh := strictOfSub (hc.2 τ (by simp)) he
      refine ⟨hc.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact strictTrans hh ((before p τ hc.1).2 x hx)
      · simpa only [List.mem_singleton.mp hx] using hh
  · intro c hc
    obtain ⟨σ, p, rfl⟩ := split c hc.1
    have hl : chainLast (p ++ [σ]) = some σ := lastSplit.mpr ⟨p, rfl⟩
    exact ⟨σ, hc.2.1 σ (by simp), ⟨hc, hl⟩, fun _ h => Option.some.inj (h.2.symm.trans hl)⟩
  · intro σ c
    constructor
    · intro h
      obtain ⟨τ, p, rfl⟩ := split c h.1.1
      exact ⟨τ, h.1.2.1 τ (by simp), h.2 τ (by simp), closed τ _ ⟨h.1, lastSplit.mpr ⟨p, rfl⟩⟩⟩
    · rintro ⟨τ, _, hστ, h⟩
      refine ⟨h.1, fun x hx => ⟨fun v hv => h.2 x hx v (hστ.1 v hv), ?_⟩⟩
      obtain ⟨v, ht, hf⟩ := hστ.2
      exact ⟨v, h.2 x hx v ht, hf⟩
  · intro eqb he σ c hc
    exact ⟨fun h v hv => ⟨hc, fun x hx w hw => by rw [← (he v w).mp hw]; exact h.2 x hx v hv⟩,
      fun h => ⟨hc, fun x hx v hv => (h v hv).2 x hx v ((he v v).mpr rfl)⟩⟩
  · intro σ hσ
    constructor
    · intro c h
      refine ⟨sdIff.mpr ⟨by simp, ?_, List.pairwise_append.mpr ⟨(sdIff.mp h.1).2.2, by simp, ?_⟩⟩,
        lastSplit.mpr ⟨c, rfl⟩⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.1.2.1 x hx
        · simpa only [List.mem_singleton.mp hx] using hσ
      · intro x hx y hy
        simpa only [List.mem_singleton.mp hy] using h.2 x hx
    · intro c h
      obtain ⟨p, rfl⟩ := lastSplit.mp h.2
      by_cases hp : p = []
      · exact Or.inl (by simp [hp])
      · obtain ⟨hd, hs⟩ := before p σ h.1
        exact Or.inr ⟨p, ⟨sdIff.mpr ⟨hp, fun x hx => h.1.2.1 x (List.mem_append_left _ hx), hd⟩, hs⟩, rfl⟩

theorem unionDiff (h : sSubset a b) : sUnion a (sDiff b a) = b := by
  funext v
  have hv := h v
  cases ha : a v <;> cases hb : b v <;> simp_all [sUnion, sDiff]

theorem diffUnion (h : sDisjoint a b) : sDiff (sUnion a b) a = b := by
  funext v
  have hv := h v
  cases ha : a v <;> cases hb : b v <;> simp_all [sUnion, sDiff]

theorem diffStrict (ha : sSubset a b) (h : sStrict b d) : sStrict (sDiff b a) (sDiff d a) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · have hb : b v = true := (Bool.and_eq_true_iff.mp hv).1
    exact Bool.and_eq_true_iff.mpr ⟨h.1 v hb, (Bool.and_eq_true_iff.mp hv).2⟩
  · obtain ⟨v, hd, hb⟩ := h.2
    have hv : a v = false := by
      cases ha' : a v
      · rfl
      · exact Bool.noConfusion (hb.symm.trans (ha v ha'))
    exact ⟨v, by simp [sDiff, hd, hv], by simp [sDiff, hb]⟩

theorem unionStrict (ha : sDisjoint a d) (h : sStrict b d) : sStrict (sUnion a b) (sUnion a d) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · change (a v || b v) = true at hv
    rcases Bool.or_eq_true_iff.mp hv with hv | hv
    · simp [sUnion, hv]
    · simp [sUnion, h.1 v hv]
  · obtain ⟨v, hd, hb⟩ := h.2
    have hv : a v = false := by
      cases he : a v
      · rfl
      · exact Bool.noConfusion (hd.symm.trans (ha v he))
    exact ⟨v, by simp [sUnion, hd], by simp [sUnion, hv, hb]⟩

theorem toLink (h : InDualBdry K a c) : IsSdSimplex (linkComplex K a) (dualToLink a c) := by
  apply sdMap h.1 h.2
  · intro x hx hs
    obtain ⟨v, ht, hf⟩ := hs.2
    refine ⟨K.down_closed hx ⟨v, by simp [sDiff, ht, hf]⟩ (fun w hw => (Bool.and_eq_true_iff.mp hw).1),
      fun w hw => by simp [sDiff, hw], ?_⟩
    rw [unionDiff hs.1]
    exact hx
  · exact fun _ _ hx _ hxy => diffStrict hx.1 hxy

theorem toDual (h : IsSdSimplex (linkComplex K a) c) : InDualBdry K a (linkToDual a c) := by
  refine ⟨sdMap h (fun x hx => (h.2.1 x hx).2.1) (fun _ hm _ => hm.2.2)
    (fun _ _ _ hy hxy => unionStrict hy hxy), ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨v, hv⟩ := K.nonempty x (h.2.1 x hx).1
  have hd := (h.2.1 x hx).2.1 v
  refine ⟨fun w hw => by simp [sUnion, hw], v, by simp [sUnion, hv], ?_⟩
  cases ha : a v <;> simp_all

theorem dualRound (h : InDualBdry K a c) : linkToDual a (dualToLink a c) = c := by
  simpa [linkToDual, dualToLink, List.map_map, Function.comp_def] using
    List.map_congr_left (l := c) (g := id) (fun x hx => unionDiff (h.2 x hx).1)

theorem linkRound (h : IsSdSimplex (linkComplex K a) c) : dualToLink a (linkToDual a c) = c := by
  simpa [linkToDual, dualToLink, List.map_map, Function.comp_def] using
    List.map_congr_left (l := c) (g := id) (fun x hx => diffUnion (h.2.1 x hx).2.1)

theorem joinSplit (ha : K.mem a) (c : List (V → Bool)) :
    (IsSdSimplex K c ∧ (∀ x ∈ c, x ≠ a) ∧
      ∃ hi lo, c = hi ++ lo ∧ IsSdSimplex K (hi ++ a :: lo)) ↔
    (∃ hi lo, c = hi ++ lo ∧ (hi ≠ [] ∨ lo ≠ []) ∧
      (hi = [] ∨ InDualBdry K a hi) ∧ (lo = [] ∨ InSdBdry K a lo)) := by
  classical
  constructor
  · rintro ⟨hc, _, hi, lo, rfl, hall⟩
    obtain ⟨hdhi, hdrest, hhi⟩ := List.pairwise_append.mp (sdIff.mp hall).2.2
    obtain ⟨hlo, hdlo⟩ := List.pairwise_cons.mp hdrest
    refine ⟨hi, lo, rfl, ?_, ?_, ?_⟩
    · by_contra! h
      exact hc.1 (by simp [h.1, h.2])
    · by_cases hn : hi = []
      · exact Or.inl hn
      · exact Or.inr ⟨sdIff.mpr ⟨hn, fun x hx => hc.2.1 x (List.mem_append_left _ hx), hdhi⟩,
          fun x hx => hhi x hx a (by simp)⟩
    · by_cases hn : lo = []
      · exact Or.inl hn
      · exact Or.inr ⟨sdIff.mpr ⟨hn, fun x hx => hc.2.1 x (List.mem_append_right _ hx), hdlo⟩, hlo⟩
  · rintro ⟨hi, lo, rfl, hne, hhi, hlo⟩
    have hh : Desc hi ∧ ∀ x ∈ hi, K.mem x ∧ sStrict a x := by
      rcases hhi with rfl | h
      · simp [Desc]
      · exact ⟨(sdIff.mp h.1).2.2, fun x hx => ⟨h.1.2.1 x hx, h.2 x hx⟩⟩
    have hl : Desc lo ∧ ∀ x ∈ lo, K.mem x ∧ sStrict x a := by
      rcases hlo with rfl | h
      · simp [Desc]
      · exact ⟨(sdIff.mp h.1).2.2, fun x hx => ⟨h.1.2.1 x hx, h.2 x hx⟩⟩
    have hcross : ∀ x ∈ hi, ∀ y ∈ lo, sStrict y x :=
      fun x hx y hy => strictTrans (hl.2 y hy).2 (hh.2 x hx).2
    refine ⟨sdIff.mpr ⟨fun h => hne.elim (fun hn => hn (List.append_eq_nil_iff.mp h).1)
      (fun hn => hn (List.append_eq_nil_iff.mp h).2), ?_,
      List.pairwise_append.mpr ⟨hh.1, hl.1, hcross⟩⟩, ?_, hi, lo, rfl,
      sdIff.mpr ⟨by simp, ?_, List.pairwise_append.mpr
        ⟨hh.1, List.pairwise_cons.mpr ⟨fun y hy => (hl.2 y hy).2, hl.1⟩, ?_⟩⟩⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun h => (hh.2 x h).1) (fun h => (hl.2 x h).1)
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun h => (strictNe (hh.2 x h).2).symm) (fun h => strictNe (hl.2 x h).2)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hh.2 x hx).1
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact (hl.2 x hx).1
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hh.2 x hx).2
      · exact hcross x hx y hy

variable {L : SimpComplex V}

theorem edgeMem : (doubleSuspComplex L).mem doubleSuspEdge := by
  change _ ∧ _ ∧ _
  refine ⟨⟨Sum.inl false, rfl⟩, by simp [doubleSuspEdge], fun _ => ?_⟩
  change _ ∧ _ ∧ _
  refine ⟨⟨Sum.inl false, rfl⟩, by simp [doubleSuspEdge], ?_⟩
  simp [sNonempty, doubleSuspEdge]

theorem embMem {x : V → Bool} (hx : L.mem x) :
    (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp x) := by
  obtain ⟨v, hv⟩ := L.nonempty x hx
  refine ⟨⟨⟨Sum.inr (Sum.inr v), hv⟩, by simp [embedInDoubleSusp], fun _ =>
    ⟨⟨Sum.inr v, hv⟩, by simp [embedInDoubleSusp], fun _ => hx⟩⟩, ?_,
    ⟨⟨Sum.inl false, rfl⟩, by simp [sUnion, doubleSuspEdge, embedInDoubleSusp], fun _ =>
      ⟨⟨Sum.inl false, rfl⟩, by simp [sUnion, doubleSuspEdge, embedInDoubleSusp], fun _ => hx⟩⟩⟩
  rintro (b | (b | w)) h
  · cases b <;> rfl
  · cases b <;> rfl
  · simp [doubleSuspEdge] at h

theorem projData {x : Sum Bool (Sum Bool V) → Bool}
    (hx : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem x) :
    L.mem (projFromDoubleSusp x) ∧ embedInDoubleSusp (projFromDoubleSusp x) = x := by
  obtain ⟨hm, hd, hu⟩ := hx
  have ofa : x (Sum.inl false) = false := hd _ rfl
  have ifa : x (Sum.inr (Sum.inl false)) = false := hd _ rfl
  have inner := hu.2.2 ⟨Sum.inl false, rfl⟩
  have ot : x (Sum.inl true) = false := by
    have h := hu.2.1
    change ¬ (sUnion doubleSuspEdge x (Sum.inl false) = true ∧ sUnion doubleSuspEdge x (Sum.inl true) = true) at h
    simpa [sUnion, doubleSuspEdge] using h
  have it : x (Sum.inr (Sum.inl true)) = false := by
    have h := inner.2.1
    change ¬ (sUnion doubleSuspEdge x (Sum.inr (Sum.inl false)) = true ∧
      sUnion doubleSuspEdge x (Sum.inr (Sum.inl true)) = true) at h
    simpa [sUnion, doubleSuspEdge] using h
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := hm.1
    apply (hm.2.2 ?_).2.2
    all_goals
      rcases w with (b | (b | v))
      · cases b <;> simp_all
      · cases b <;> simp_all
      · first | exact ⟨v, hw⟩ | exact ⟨Sum.inr v, hw⟩
  · funext w
    rcases w with (b | (b | v))
    · cases b <;> simp_all [embedInDoubleSusp]
    · cases b <;> simp_all [embedInDoubleSusp]
    · rfl

theorem embStrict {x y : V → Bool} (h : sStrict x y) :
    sStrict (embedInDoubleSusp x) (embedInDoubleSusp y) := by
  refine ⟨?_, ?_⟩
  · rintro (b | (b | v)) hv
    · cases b <;> contradiction
    · cases b <;> contradiction
    · exact h.1 v hv
  · obtain ⟨v, ht, hf⟩ := h.2
    exact ⟨Sum.inr (Sum.inr v), ht, hf⟩

theorem projSd {c : List (Sum Bool (Sum Bool V) → Bool)} (hc : IsSdSimplex (linkComplex (doubleSuspComplex L) doubleSuspEdge) c) :
    IsSdSimplex L (c.map projFromDoubleSusp) := by
  apply sdMap hc hc.2.1 (fun _ h _ => (projData h).1)
  intro x y hx hy h
  refine ⟨fun v hv => h.1 _ hv, ?_⟩
  obtain ⟨w, ht, hf⟩ := h.2
  rw [← (projData hy).2] at ht
  rcases w with (b | (b | v))
  · cases b <;> contradiction
  · cases b <;> contradiction
  · exact ⟨v, ht, hf⟩

end OMA.P_mo_393256

open OMA.P_mo_393256

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : type_of% @OMA.S_mo_393256.main := by
  refine ⟨partsOne, ?_, ?_, ?_⟩
  · exact fun _ _ _ hs => ⟨fun _ => toLink, fun _ => toDual, fun _ => dualRound, fun _ => linkRound, joinSplit hs⟩
  · intro V L
    refine ⟨edgeMem, fun _ => embMem, fun _ h => (projData h).1, fun _ => rfl,
      fun _ h => (projData h).2, fun _ h => projSd (toLink h), ?_, ?_, ?_⟩
    · intro c h
      exact toDual (sdMap h (fun _ _ => True.intro) (fun _ hm _ => embMem hm) (fun _ _ _ _ => embStrict))
    · intro c h
      rw [linkRound (sdMap h (fun _ _ => True.intro) (fun _ hm _ => embMem hm) (fun _ _ _ _ => embStrict))]
      rw [List.map_map]
      exact List.map_id'' (fun _ => rfl) c
    · intro c h
      rw [List.map_map]
      have hh := List.map_congr_left (l := dualToLink doubleSuspEdge c) (g := id)
        (fun x hx => (projData ((toLink h).2.1 x hx)).2)
      change linkToDual doubleSuspEdge (((dualToLink doubleSuspEdge c).map (fun x =>
        embedInDoubleSusp (projFromDoubleSusp x)))) = c
      rw [hh, List.map_id]
      exact dualRound h
  · simp only [bdDelta2, linkComplex, sNonempty, sDisjoint, sUnion, funext_iff, fin3Single]
    constructor
    · intro v
      fin_cases v <;> constructor
      all_goals first
        | simp only [Fin.exists_fin_succ, Fin.exists_fin_zero]
          decide +kernel
        | simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
          intro b₀ b₁ b₂
          cases b₀ <;> cases b₁ <;> cases b₂ <;>
            (simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_zero]
             simp [Fin.cons_zero, Fin.cons_succ, Fin.ext_iff] <;> decide +kernel)
    · simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
      intro a₀ a₁ a₂ h₁ h₂ b₀ b₁ b₂
      revert h₁ h₂
      cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
        (simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_zero]
         simp [Fin.cons_zero, Fin.cons_succ, Fin.ext_iff] <;> decide +kernel)
