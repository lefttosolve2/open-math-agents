import OMAStatements.S_mo_498503
import Mathlib

-- Problem: mo-498503
-- Upstream: https://mathoverflow.net/questions/498503
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_498503
open OMA.S_mo_498503

theorem pair_eq {d : Nat} (m u : Lat d) : pair m u = ∑ i : Fin d, m i * u i := by
  unfold pair
  rw [← List.sum_ofFn]
  rfl

theorem pair_sub {d : Nat} (a b u : Lat d) : pair (latSub a b) u = pair a u - pair b u := by
  simp only [pair_eq, latSub, sub_mul, Finset.sum_sub_distrib]

theorem pair_add {d : Nat} (a b u : Lat d) : pair (latAdd a b) u = pair a u + pair b u := by
  simp only [pair_eq, latAdd, add_mul, Finset.sum_add_distrib]

theorem pair_zero {d : Nat} (u : Lat d) : pair latZero u = 0 := by
  simp [pair_eq, latZero]

theorem eqv0 {d k : Nat} (F : Fan d k) (K : Lat d → Prop) (B₁ B₂ : ToricCocycle d k)
    (hg : ∀ i j x, B₂.g i j x = B₁.g i j x) (hw : ∀ i, K (latSub (B₂.w i) (B₁.w i))) :
    EqvIso F K B₁ B₂ := by
  refine ⟨fun _ => latZero, fun i u _ => pair_zero u, fun i j => ?_, fun i => ?_⟩
  · funext x
    simp only [latSub, latAdd, latZero, hg]
    omega
  · have e : latSub (latSub (B₂.w i) (B₁.w i)) latZero = latSub (B₂.w i) (B₁.w i) := by
      funext x
      simp only [latSub, latZero]
      omega
    rw [e]; exact hw i

theorem p1a {d k : Nat} (F : Fan d k) (K : Lat d → Prop) (hK : IsSubLat K)
    (m : Fin k → Lat d) (hm : IsSupportFn F m) : IsEqvToricBundle F K (toBundle m) := by
  refine ⟨fun i j u hu => ?_, fun i j l => ?_, fun i j => ?_⟩
  · show pair (latSub (m i) (m j)) u = 0
    rw [pair_sub, hm i j u hu, sub_self]
  · show latAdd (latSub (m i) (m j)) (latSub (m j) (m l)) = latSub (m i) (m l)
    funext x
    simp only [latAdd, latSub]
    omega
  · show K (latSub (latSub (m i) (m j)) (latSub (m i) (m j)))
    have e : latSub (latSub (m i) (m j)) (latSub (m i) (m j)) = latZero := by
      funext x
      simp only [latSub, latZero]
      omega
    rw [e]; exact hK.1

theorem p1b {d k : Nat} (hk : 0 < k) (F : Fan d k) (K : Lat d → Prop)
    (B : ToricCocycle d k) (hB : IsEqvToricBundle F K B) :
    ∃ m, IsSupportFn F m ∧ EqvIso F K (toBundle m) B := by
  obtain ⟨h1, h2, h3⟩ := hB
  have key : ∀ i j, latSub (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩))
      (latAdd (B.g j ⟨0, hk⟩) (B.w ⟨0, hk⟩)) = B.g i j := by
    intro i j
    funext x
    have := congrFun (h2 i j ⟨0, hk⟩) x
    simp only [latAdd, latSub] at this ⊢
    omega
  refine ⟨fun i => latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩), ?_, ?_⟩
  · intro i j u hu
    have e := pair_sub (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩))
      (latAdd (B.g j ⟨0, hk⟩) (B.w ⟨0, hk⟩)) u
    rw [key, h1 i j u hu] at e
    show pair (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩)) u =
      pair (latAdd (B.g j ⟨0, hk⟩) (B.w ⟨0, hk⟩)) u
    linarith
  · refine ⟨fun _ => latZero, fun i u _ => pair_zero u, fun i j => ?_, fun i => ?_⟩
    · show B.g i j = latSub (latAdd (latSub (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩))
        (latAdd (B.g j ⟨0, hk⟩) (B.w ⟨0, hk⟩))) latZero) latZero
      rw [key]
      funext x
      simp only [latAdd, latSub, latZero]
      omega
    · show K (latSub (latSub (B.w i) (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩))) latZero)
      have e : latSub (latSub (B.w i) (latAdd (B.g i ⟨0, hk⟩) (B.w ⟨0, hk⟩))) latZero =
          latSub (latSub (B.w i) (B.w ⟨0, hk⟩)) (B.g i ⟨0, hk⟩) := by
        funext x
        simp only [latAdd, latSub, latZero]
        omega
      rw [e]; exact h3 i ⟨0, hk⟩

theorem p1c {d k : Nat} (hk : 0 < k) (F : Fan d k) (K : Lat d → Prop)
    (m₁ m₂ : Fin k → Lat d) :
    EqvIso F K (toBundle m₁) (toBundle m₂) ↔
      ∃ c : Lat d, K c ∧ SFEquiv F m₂ (sfAdd m₁ (constSF c)) := by
  constructor
  · rintro ⟨h, hh, hg, hw⟩
    refine ⟨latSub (latSub (m₂ ⟨0, hk⟩) (m₁ ⟨0, hk⟩)) (h ⟨0, hk⟩), hw ⟨0, hk⟩, ?_⟩
    intro i u hu
    show pair (m₂ i) u =
      pair (latAdd (m₁ i) (latSub (latSub (m₂ ⟨0, hk⟩) (m₁ ⟨0, hk⟩)) (h ⟨0, hk⟩))) u
    have hg' : latSub (m₂ i) (m₂ ⟨0, hk⟩) =
        latSub (latAdd (latSub (m₁ i) (m₁ ⟨0, hk⟩)) (h i)) (h ⟨0, hk⟩) := hg i ⟨0, hk⟩
    have e : latAdd (latAdd (m₁ i) (latSub (latSub (m₂ ⟨0, hk⟩) (m₁ ⟨0, hk⟩)) (h ⟨0, hk⟩)))
        (h i) = m₂ i := by
      funext x
      have := congrFun hg' x
      simp only [latAdd, latSub] at this ⊢
      omega
    have e2 := pair_add (latAdd (m₁ i) (latSub (latSub (m₂ ⟨0, hk⟩) (m₁ ⟨0, hk⟩)) (h ⟨0, hk⟩)))
      (h i) u
    rw [e, hh i u hu] at e2
    linarith
  · rintro ⟨c, hc, hs⟩
    refine ⟨fun i => latSub (latSub (m₂ i) (m₁ i)) c, fun i u hu => ?_, fun i j => ?_, fun i => ?_⟩
    · have e : pair (m₂ i) u = pair (latAdd (m₁ i) c) u := hs i u hu
      rw [pair_add] at e
      show pair (latSub (latSub (m₂ i) (m₁ i)) c) u = 0
      rw [pair_sub, pair_sub]
      linarith
    · show latSub (m₂ i) (m₂ j) = latSub (latAdd (latSub (m₁ i) (m₁ j))
        (latSub (latSub (m₂ i) (m₁ i)) c)) (latSub (latSub (m₂ j) (m₁ j)) c)
      funext x
      simp only [latAdd, latSub]
      omega
    · show K (latSub (latSub (m₂ i) (m₁ i)) (latSub (latSub (m₂ i) (m₁ i)) c))
      have e : latSub (latSub (m₂ i) (m₁ i)) (latSub (latSub (m₂ i) (m₁ i)) c) = c := by
        funext x
        simp only [latSub]
        omega
      rw [e]; exact hc

theorem zsub (d : Nat) : IsSubLat (zeroSubLat d) := by
  refine ⟨rfl, fun a b ha hb => ?_, fun a ha => ?_⟩
  · have ha' : a = latZero := ha
    have hb' : b = latZero := hb
    subst ha' hb'
    show latAdd latZero latZero = latZero
    funext x
    simp [latAdd, latZero]
  · have ha' : a = latZero := ha
    subst ha'
    show latNeg latZero = latZero
    funext x
    simp [latNeg, latZero]

theorem p1_pair (m u : Lat 1) : pair m u = m 0 * u 0 := by
  simp [pair_eq]

theorem supp_p1 (m : Fin 2 → Lat 1) : IsSupportFn P1Fan m := by
  intro i j u hu
  by_cases h : i = j
  · subst h; rfl
  · simp [P1Fan, h] at hu

theorem h0_zero (h : Fin 2 → Lat 1)
    (hh : ∀ i u, u ∈ P1Fan.cone i → pair (h i) u = 0) : h 0 0 = 0 ∧ h 1 0 = 0 := by
  have a := hh 0 (fun _ => 1) (List.mem_singleton.mpr rfl)
  have b := hh 1 (fun _ => -1) (List.mem_singleton.mpr rfl)
  have a' : h 0 0 * 1 = 0 := (p1_pair (h 0) (fun _ => 1)).symm.trans a
  have b' : h 1 0 * (-1) = 0 := (p1_pair (h 1) (fun _ => -1)).symm.trans b
  constructor
  · simpa using a'
  · simpa using b'

end OMA.Aux_mo_498503

open OMA.S_mo_498503 OMA.Aux_mo_498503 in
theorem OMA.solution : type_of% @OMA.S_mo_498503.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k hk F _ K hK
    refine ⟨fun m hm => p1a F K hK m hm, fun B hB => p1b hk F K B hB,
      fun m₁ m₂ _ _ => p1c hk F K m₁ m₂, fun m₁ m₂ => ⟨?_, ?_, ?_⟩⟩
    · apply eqv0
      · intro i j x
        simp only [toBundle, zeroBundle, sfZero, latSub, latZero]
        omega
      · intro i
        have e : latSub ((zeroBundle : ToricCocycle d k).w i) ((toBundle (sfZero : Fin k → Lat d)).w i) = latZero := by
          funext x
          simp only [toBundle, zeroBundle, sfZero, latSub, latZero]
          omega
        rw [e]; exact hK.1
    · apply eqv0
      · intro i j x
        simp only [toBundle, addBundle, sfAdd, latSub, latAdd]
        omega
      · intro i
        have e : latSub ((addBundle (toBundle m₁) (toBundle m₂)).w i) ((toBundle (sfAdd m₁ m₂)).w i) = latZero := by
          funext x
          simp only [toBundle, addBundle, sfAdd, latSub, latAdd, latZero]
          omega
        rw [e]; exact hK.1
    · apply eqv0
      · intro i j x
        simp only [toBundle, negBundle, sfNeg, latSub, latNeg]
        omega
      · intro i
        have e : latSub ((negBundle (toBundle m₁)).w i) ((toBundle (sfNeg m₁)).w i) = latZero := by
          funext x
          simp only [toBundle, negBundle, sfNeg, latSub, latNeg, latZero]
          omega
        rw [e]; exact hK.1
  · intro d k hk F _
    refine ⟨fun m₁ m₂ _ _ => ?_, fun m₁ m₂ _ _ => ?_, fun K₁ K₂ _ hK₂ _ B₁ hB₁ => ?_⟩
    · rw [p1c hk]
      constructor
      · rintro ⟨c, hc, hs⟩ i u hu
        have hc' : c = latZero := hc
        have e : pair (m₂ i) u = pair (latAdd (m₁ i) c) u := hs i u hu
        rw [pair_add, hc', pair_zero] at e
        linarith
      · intro hs
        refine ⟨latZero, rfl, fun i u hu => ?_⟩
        show pair (m₂ i) u = pair (latAdd (m₁ i) latZero) u
        rw [pair_add, pair_zero, hs i u hu, add_zero]
    · rw [p1c hk]
      constructor
      · rintro ⟨c, _, hs⟩; exact ⟨c, hs⟩
      · rintro ⟨c, hs⟩; exact ⟨c, trivial, hs⟩
    · obtain ⟨m, hm, hiso⟩ := p1b hk F K₁ B₁ hB₁
      exact ⟨toBundle m, p1a F K₂ hK₂ m hm, hiso⟩
  · refine ⟨?_, ?_, supp_p1 _, supp_p1 _, supp_p1 _, ?_, ?_, ?_, ?_⟩
    · intro i j u hu
      by_cases h : i = j
      · subst h
        simp only [P1Fan, if_true] at hu ⊢
        exact ⟨hu, hu⟩
      · simp [P1Fan, h] at hu
    · refine ⟨⟨0, rfl⟩, ?_, ?_⟩
      · rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, by simp only [latAdd]; omega⟩
      · rintro a ⟨s, hs⟩
        exact ⟨-s, by simp only [latNeg]; omega⟩
    · apply eqv0
      · intro i j x
        simp [toBundle, zeroBundle, sfP1, latSub, latZero]
      · intro i; trivial
    · rintro ⟨h, hh, _, hw⟩
      obtain ⟨h0, _⟩ := h0_zero h hh
      obtain ⟨t, ht⟩ := hw 0
      simp [toBundle, zeroBundle, sfP1, sfZero, latSub, latZero, h0] at ht
      omega
    · apply eqv0
      · intro i j x
        simp [toBundle, zeroBundle, sfP1, latSub, latZero]
      · intro i
        exact ⟨-1, by simp [toBundle, zeroBundle, sfP1, sfZero, latSub, latZero]⟩
    · rintro ⟨h, hh, hg, _⟩
      obtain ⟨h0, h1⟩ := h0_zero h hh
      have := congrFun (hg 0 1) 0
      simp [toBundle, zeroBundle, sfP1, latSub, latAdd, latZero, h0, h1] at this
