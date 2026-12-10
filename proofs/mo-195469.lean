import OMAStatements.S_mo_195469
import Mathlib

-- Problem: mo-195469
-- Upstream: https://mathoverflow.net/questions/195469
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_195469
open OMA.S_mo_195469

def det {K : Type} [Field K] (L M N : AffineLine K) : K :=
  (L.a * M.b - L.b * M.a) * N.c +
  (L.b * M.c - L.c * M.b) * N.a +
  (L.c * M.a - L.a * M.c) * N.b

theorem on_div {K : Type} [Field K] (L : AffineLine K) (x y d : K) (hd : d ≠ 0) :
    OnLine L (x / d, y / d) ↔ L.a * x + L.b * y + L.c * d = 0 := by
  change L.a * (x / d) + L.b * (y / d) + L.c = 0 ↔ _
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← eq_neg_iff_add_eq_zero, div_eq_iff hd]
  constructor <;> intro H <;> linear_combination H

theorem concurrent_iff_det {K : Type} [Field K] (L M N : AffineLine K)
    (h : IntersectsUniquely L M) : Concurrent L M N ↔ det L M N = 0 := by
  unfold IntersectsUniquely at h
  constructor
  · rintro ⟨⟨x,y⟩, hL, hM, hN⟩
    simp only [OnLine] at hL hM hN
    unfold det
    linear_combination (M.a * N.b - M.b * N.a) * hL +
      (N.a * L.b - N.b * L.a) * hM + (L.a * M.b - L.b * M.a) * hN
  · intro hD
    refine ⟨((L.b * M.c - L.c * M.b) / (L.a * M.b - L.b * M.a),
       (L.c * M.a - L.a * M.c) / (L.a * M.b - L.b * M.a)), ?_, ?_, ?_⟩
    · rw [on_div _ _ _ _ h]
      ring
    · rw [on_div _ _ _ _ h]
      ring
    · rw [on_div _ _ _ _ h]
      unfold det at hD
      linear_combination hD

theorem validD : IsValidWiringDiagram desarguesWiring := by
  unfold IsValidWiringDiagram
  constructor
  · decide
  · decide

theorem validN : IsValidWiringDiagram nonDesarguesWiring := by
  unfold IsValidWiringDiagram
  constructor
  · decide
  · decide

theorem pairD : ∀ (i j : Fin 10), i ≠ j →
    IntersectsUniquely (desarguesLinesQ i) (desarguesLinesQ j) := by
  unfold IntersectsUniquely
  decide +kernel

theorem tripleD : ∀ (i j k : Fin 10), i ≠ j → i ≠ k → j ≠ k →
    (det (desarguesLinesQ i) (desarguesLinesQ j) (desarguesLinesQ k) = 0 ↔
      AreConcurrentInWiring desarguesWiring i j k) := by
  unfold AreConcurrentInWiring
  decide +kernel

def ev {K : Type} [Field K] (L : AffineLine K) (p : K × K) : K :=
  L.a * p.1 + L.b * p.2 + L.c

theorem pair_point {K : Type} [Field K] (L M : AffineLine K)
    (h : IntersectsUniquely L M) : ∃ p, OnLine L p ∧ OnLine M p := by
  unfold IntersectsUniquely at h
  refine ⟨((L.b * M.c - L.c * M.b) / (L.a * M.b - L.b * M.a),
       (L.c * M.a - L.a * M.c) / (L.a * M.b - L.b * M.a)), ?_, ?_⟩
  · rw [on_div _ _ _ _ h]
    ring
  · rw [on_div _ _ _ _ h]
    ring

theorem spanEval {K : Type} [Field K] (L M N : AffineLine K)
    (h : IntersectsUniquely L M) (hNM : IntersectsUniquely N M)
    (hc : Concurrent L M N) :
    ∃ u v : K, u ≠ 0 ∧ ∀ p, ev N p = u * ev L p + v * ev M p := by
  have hd := (concurrent_iff_det L M N h).mp hc
  unfold IntersectsUniquely at h hNM
  refine ⟨(N.a * M.b - N.b * M.a) / (L.a * M.b - L.b * M.a),
    (L.a * N.b - L.b * N.a) / (L.a * M.b - L.b * M.a),
    div_ne_zero hNM h, ?_⟩
  intro p
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (eq_div_iff h).2
  unfold ev det at *
  linear_combination hd

theorem normalized {K : Type} [Field K] (O A A' : AffineLine K)
    (h : IntersectsUniquely O A) (h' : IntersectsUniquely A' A)
    (hc : Concurrent O A A') :
    ∃ u x : K, u ≠ 0 ∧ ∀ p, ev A' p = u * (ev O p + x * ev A p) := by
  obtain ⟨u,v,hu,hv⟩ := spanEval O A A' h h' hc
  refine ⟨u, v / u, hu, ?_⟩
  intro p
  rw [hv, mul_add, ← mul_assoc, mul_div_cancel₀ v hu]

theorem side {K : Type} [Field K] (O A B A' B' S : AffineLine K)
    (u v x y : K) (hu : u ≠ 0)
    (hx : ∀ p, ev A' p = u * (ev O p + x * ev A p))
    (hy : ∀ p, ev B' p = v * (ev O p + y * ev B p))
    (hAB : IntersectsUniquely A B) (hABO : ¬ Concurrent A B O)
    (hABS : Concurrent A B S) (hSB : IntersectsUniquely S B)
    (hp : IntersectsUniquely A' B') (hq : IntersectsUniquely S B')
    (hc : Concurrent A' B' S) :
    ∀ p, OnLine S p ↔ x * ev A p = y * ev B p := by
  obtain ⟨r,s,hr,hs⟩ := spanEval A' B' S hp hq hc
  obtain ⟨t,htA,htB⟩ := pair_point A B hAB
  change ev A t = 0 at htA
  change ev B t = 0 at htB
  have htO : ev O t ≠ 0 := by
    intro h
    exact hABO ⟨t,htA,htB,h⟩
  have htS : ev S t = 0 := by
    obtain ⟨q,q',hq',hhq⟩ := spanEval A B S hAB hSB hABS
    rw [hhq,htA,htB,mul_zero,mul_zero,add_zero]
  have hsum : r*u + s*v = 0 := by
    have hEq := hs t
    rw [hx,hy,htA,htB,htS,mul_zero,mul_zero,add_zero] at hEq
    apply (mul_eq_zero.mp (show (r*u+s*v) * ev O t = 0 by
      linear_combination -hEq)).resolve_right htO
  intro p
  change ev S p = 0 ↔ _
  have heq : ev S p = (r*u) * (x * ev A p - y * ev B p) := by
    rw [hs,hx,hy]
    linear_combination (ev O p + y * ev B p) * hsum
  rw [heq, mul_eq_zero]
  simp [hr, hu, sub_eq_zero]

theorem impossible {K : Type} [Field K] :
    ¬ ∃ A : Fin 10 → AffineLine K, RealizesWiring nonDesarguesWiring A := by
  rintro ⟨A,h⟩
  have c024 : Concurrent (A 0) (A 2) (A 4) :=
    (h.2 0 2 4 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c035 : Concurrent (A 0) (A 3) (A 5) :=
    (h.2 0 3 5 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c067 : Concurrent (A 0) (A 6) (A 7) :=
    (h.2 0 6 7 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c231 : Concurrent (A 2) (A 3) (A 1) :=
    (h.2 2 3 1 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c451 : Concurrent (A 4) (A 5) (A 1) :=
    (h.2 4 5 1 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c269 : Concurrent (A 2) (A 6) (A 9) :=
    (h.2 2 6 9 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c479 : Concurrent (A 4) (A 7) (A 9) :=
    (h.2 4 7 9 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c368 : Concurrent (A 3) (A 6) (A 8) :=
    (h.2 3 6 8 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have c578 : Concurrent (A 5) (A 7) (A 8) :=
    (h.2 5 7 8 (by decide) (by decide) (by decide)).2 (by unfold AreConcurrentInWiring; decide)
  have n230 : ¬ Concurrent (A 2) (A 3) (A 0) := by
    intro hc
    have hn : ¬ AreConcurrentInWiring nonDesarguesWiring 2 3 0 := by
      unfold AreConcurrentInWiring
      decide
    exact hn ((h.2 2 3 0 (by decide) (by decide) (by decide)).1 hc)
  have n260 : ¬ Concurrent (A 2) (A 6) (A 0) := by
    intro hc
    have hn : ¬ AreConcurrentInWiring nonDesarguesWiring 2 6 0 := by
      unfold AreConcurrentInWiring
      decide
    exact hn ((h.2 2 6 0 (by decide) (by decide) (by decide)).1 hc)
  have n360 : ¬ Concurrent (A 3) (A 6) (A 0) := by
    intro hc
    have hn : ¬ AreConcurrentInWiring nonDesarguesWiring 3 6 0 := by
      unfold AreConcurrentInWiring
      decide
    exact hn ((h.2 3 6 0 (by decide) (by decide) (by decide)).1 hc)
  have n198 : ¬ Concurrent (A 1) (A 9) (A 8) := by
    intro hc
    have hn : ¬ AreConcurrentInWiring nonDesarguesWiring 1 9 8 := by
      unfold AreConcurrentInWiring
      decide
    exact hn ((h.2 1 9 8 (by decide) (by decide) (by decide)).1 hc)
  obtain ⟨u,x,hu,hx⟩ := normalized (A 0) (A 2) (A 4)
    (h.1 0 2 (by decide)) (h.1 4 2 (by decide)) c024
  obtain ⟨v,y,hv,hy⟩ := normalized (A 0) (A 3) (A 5)
    (h.1 0 3 (by decide)) (h.1 5 3 (by decide)) c035
  obtain ⟨w,z,hw,hz⟩ := normalized (A 0) (A 6) (A 7)
    (h.1 0 6 (by decide)) (h.1 7 6 (by decide)) c067
  have s1 := side (A 0) (A 2) (A 3) (A 4) (A 5) (A 1)
    u v x y hu hx hy (h.1 2 3 (by decide)) n230 c231
    (h.1 1 3 (by decide)) (h.1 4 5 (by decide)) (h.1 1 5 (by decide)) c451
  have s9 := side (A 0) (A 2) (A 6) (A 4) (A 7) (A 9)
    u w x z hu hx hz (h.1 2 6 (by decide)) n260 c269
    (h.1 9 6 (by decide)) (h.1 4 7 (by decide)) (h.1 9 7 (by decide)) c479
  have s8 := side (A 0) (A 3) (A 6) (A 5) (A 7) (A 8)
    v w y z hv hy hz (h.1 3 6 (by decide)) n360 c368
    (h.1 8 6 (by decide)) (h.1 5 7 (by decide)) (h.1 8 7 (by decide)) c578
  obtain ⟨p,h1,h9⟩ := pair_point (A 1) (A 9) (h.1 1 9 (by decide))
  exact n198 ⟨p,h1,h9,(s8 p).2 (((s1 p).1 h1).symm.trans ((s9 p).1 h9))⟩

end OMA.Aux_mo_195469

open OMA.S_mo_195469 OMA.Aux_mo_195469 in
theorem OMA.solution : type_of% @OMA.S_mo_195469.main := by
  refine ⟨⟨validD, pairD, ?_⟩,validN,?_⟩
  · intro i j k hij hik hjk
    exact (concurrent_iff_det _ _ _ (pairD i j hij)).trans (tripleD i j k hij hik hjk)
  · intro K inst
    exact impossible
