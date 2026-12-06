import OMAStatements.S_arxiv_2302_11625
import Mathlib

open OMA.S_arxiv_2302_11625
variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
private lemma normalF (f : R ≃ₐ[K] R) {x : R} (h : IsNormalElement x) : IsNormalElement (f x) := by
  unfold IsNormalElement at *
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    have H : x * f.symm a ∈ Set.range (· * x) := h ▸ (Set.mem_range_self (f := (x * ·)) (f.symm a))
    obtain ⟨b,hb⟩ := H
    exact ⟨f b, by simpa using congrArg f hb⟩
  · rintro ⟨a,rfl⟩
    have H : f.symm a * x ∈ Set.range (x * ·) := h.symm ▸ (Set.mem_range_self (f := (· * x)) (f.symm a))
    obtain ⟨b,hb⟩ := H
    exact ⟨f b, by simpa using congrArg f hb⟩
private lemma adjF (f : R ≃ₐ[K] R) {x : R} (h : x ∈ Algebra.adjoin K {a : R | IsNormalElement a}) : f x ∈ Algebra.adjoin K {a : R | IsNormalElement a} := by
  let A := Algebra.adjoin K {a : R | IsNormalElement a}
  have H : A ≤ A.comap f.toAlgHom := Algebra.adjoin_le (fun a ha => Algebra.subset_adjoin (normalF f ha))
  exact H h

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ g _ f hg q d l m
  dsimp only
  let S := normalPiece g d
  let c : K := ↑(q ^ m)
  have hs (x : R) : f x ∈ S ↔ x ∈ S := by
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by simpa using adjF f.symm ha, (hg d x).mp hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨adjF f ha,(hg d x).mpr hb⟩
  have he (x y : R) : f x * f y = c • (f y * f x) ↔ x * y = c • (y * x) := by
    rw [← map_mul, ← map_mul, ← map_smul, f.injective.eq_iff]
  have hc (x : R) : f x ∈ commonCommuting (g 1) S c ↔ x ∈ commonCommuting (g 1) S c := by
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨(hg 1 x).mp ha, fun y hy => (he x y).mp (hb _ ((hs y).mpr hy))⟩
    · rintro ⟨ha,hb⟩
      refine ⟨(hg 1 x).mpr ha, ?_⟩
      intro z hz
      obtain ⟨y,rfl⟩ := f.surjective z
      exact (he x y).mpr (hb y ((hs y).mp hz))
  have hr (x : R) : Module.rank K (commutingWith S c x) = Module.rank K (commutingWith S c (f x)) := by
    have hm : (commutingWith S c x).map f.toLinearEquiv.toLinearMap = commutingWith S c (f x) := by
      ext z
      obtain ⟨y,rfl⟩ := f.surjective z
      constructor
      · rintro ⟨w,hw,e⟩
        have : w = y := f.injective e
        subst w
        exact ⟨(hs y).mpr hw.1,(he x y).mpr hw.2⟩
      · rintro ⟨ha,hb⟩
        exact ⟨y,⟨(hs y).mp ha,(he x y).mp hb⟩,rfl⟩
    exact ((f.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hm)).rank_eq
  constructor
  · ext z
    obtain ⟨x,rfl⟩ := f.surjective z
    constructor
    · rintro ⟨y,hy,e⟩
      have : y = x := f.injective e
      subst y
      exact (hc x).mpr hy
    · intro h
      exact ⟨x,(hc x).mp h,rfl⟩
  · ext z
    obtain ⟨x,rfl⟩ := f.surjective z
    constructor
    · rintro ⟨y,⟨ha,hb⟩,e⟩
      have : y = x := f.injective e
      subst y
      exact ⟨(hg 1 x).mpr ha,(hr x).symm.trans hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨x,⟨(hg 1 x).mp ha,(hr x).trans hb⟩,rfl⟩
