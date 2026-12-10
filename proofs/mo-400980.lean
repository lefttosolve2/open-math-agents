import OMAStatements.S_mo_400980

namespace OMA.P_mo_400980

open OMA.S_mo_400980

private lemma multiplicity_one {K : Type} [Field K] (d : ℕ)
    (h : ∀ (g : Fin 2 → Fin 2 → K) (i j : Fin (2 * d)),
      kronMat g (idMat d) i j =
        kronMat (idMat d) g ⟨i.1, Nat.mul_comm 2 d ▸ i.2⟩
          ⟨j.1, Nat.mul_comm 2 d ▸ j.2⟩) : d ≤ 1 := by
  by_cases hle : d ≤ 1
  · exact hle
  · exfalso
    have h1 : 1 < 2 * d := by omega
    let g : Fin 2 → Fin 2 → K := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    have heq := h g ⟨1, h1⟩ ⟨1, h1⟩
    have hdiv : ∀ hp : 1 / d < 2, (⟨1 / d, hp⟩ : Fin 2) = 0 := fun hp =>
      Fin.ext (Nat.div_eq_of_lt (by omega))
    have hmod : ∀ hp : 1 % 2 < 2, (⟨1 % 2, hp⟩ : Fin 2) ≠ 0 := by
      intro hp hc
      have hv := congrArg Fin.val hc
      simp at hv
    simp only [kronMat, idMat, g, hdiv, hmod, and_self, ↓reduceIte, mul_one, one_mul] at heq
    exact one_ne_zero heq

private lemma rigidity_pointed {K S : Type} [Field K] [DecidableEq S]
    (u : S) (F : S → S → K)
    (hF : ∀ s t : S, F s t = if s = t then 1 else 0)
    (hny : ∀ y : S, F y u ≠ 0) :
    ∀ y : S, y = u := by
  intro y
  by_cases hyeq : y = u
  · exact hyeq
  · exfalso
    have hy := hF y u
    simp only [hyeq, ↓reduceIte] at hy
    exact hny y hy

private lemma coboundary_is_cocycle {G K : Type} [Group G] [Field K]
    (ω : G → G → G → Kˣ) (h : IsThreeCoboundary ω) : IsThreeCocycle ω := by
  rcases h with ⟨β, hβ⟩
  intro a b c d
  have h' : ∀ x y z : G, ω x y z * (β y z * β x (y * z)) = β x y * β (x * y) z := by
    intro x y z
    rw [hβ, inv_mul_cancel_right]
  let hD :=
    (β b c * β a (b * c)) * (β (b * c) d * β a (b * c * d)) *
      (β c d * β b (c * d)) * (β c d * β (a * b) (c * d)) *
      (β b (c * d) * β a (b * (c * d)))
  apply mul_right_cancel (b := hD)
  have hL :
      ω a b c * ω a (b * c) d * ω b c d * hD =
        (ω a b c * (β b c * β a (b * c))) *
          (ω a (b * c) d * (β (b * c) d * β a (b * c * d))) *
          (ω b c d * (β c d * β b (c * d))) *
          (β c d * β (a * b) (c * d)) *
          (β b (c * d) * β a (b * (c * d))) := by
    dsimp only [hD]
    ac_rfl
  have hR :
      ω (a * b) c d * ω a b (c * d) * hD =
        (ω (a * b) c d * (β c d * β (a * b) (c * d))) *
          (ω a b (c * d) * (β b (c * d) * β a (b * (c * d)))) *
          (β b c * β a (b * c)) *
          (β (b * c) d * β a (b * c * d)) *
          (β c d * β b (c * d)) := by
    dsimp only [hD]
    ac_rfl
  rw [hL, hR, h' a b c, h' a (b * c) d, h' b c d, h' (a * b) c d, h' a b (c * d),
    mul_assoc a b c, mul_assoc b c d]
  simp only [mul_left_comm, mul_comm]

private lemma gaugeStrict_iff_coboundary {G K : Type} [Group G] [Field K]
    (ω : G → G → G → Kˣ) : GaugeStrict ω ↔ IsThreeCoboundary ω := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun a b c => ?_⟩
    apply eq_mul_inv_of_mul_eq
    rw [← mul_assoc]
    exact hβ a b c
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun a b c => ?_⟩
    rw [mul_assoc, hβ, inv_mul_cancel_right]

private lemma negOneUnit_sq (K : Type) [Field K] :
    negOneUnit K * negOneUnit K = 1 := by
  apply Units.ext
  change (-1 : K) * (-1 : K) = 1
  rw [neg_mul_neg, one_mul]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma omegaC2_cocycle (K : Type) [Field K] :
    IsThreeCocycle (omegaC2 K) := by
  intro a b c d
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsq := negOneUnit_sq K
  rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
    rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb <;>
    rcases zmod2_cases (Multiplicative.toAdd c) with hc | hc <;>
    rcases zmod2_cases (Multiplicative.toAdd d) with hd | hd <;>
    simp [omegaC2, ha, hb, hc, hd, h11, h01, hsq]

private lemma omegaC2_not_coboundary (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsThreeCoboundary (omegaC2 K) := by
  rintro ⟨β, hβ⟩
  let e0 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
  let e1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have he10 : e1 * e0 = e1 := by
    apply Multiplicative.toAdd.injective
    change (1 : ZMod 2) + 0 = 1
    decide
  have he01 : e0 * e1 = e1 := by
    apply Multiplicative.toAdd.injective
    change (0 : ZMod 2) + 1 = 1
    decide
  have he11 : e1 * e1 = e0 := by
    apply Multiplicative.toAdd.injective
    change (1 : ZMod 2) + 1 = 0
    decide
  have hstep1 : β e0 e1 = β e1 e0 := by
    have h1 := hβ e1 e0 e1
    have hom : omegaC2 K e1 e0 e1 = 1 := by
      simp [omegaC2, e0, e1, h01]
    rw [hom, he10, he01] at h1
    have hmul : (1 : Kˣ) * (β e0 e1 * β e1 e1) = β e1 e0 * β e1 e1 := by
      rw [h1, inv_mul_cancel_right]
    rw [one_mul] at hmul
    exact mul_right_cancel hmul
  have hstep2 : negOneUnit K = 1 := by
    have h1 := hβ e1 e1 e1
    have hom : omegaC2 K e1 e1 e1 = negOneUnit K := by
      simp [omegaC2, e1]
    rw [hom, he11, hstep1] at h1
    rw [h1, mul_inv_cancel]
  have hval : (-1 : K) = 1 := congrArg Units.val hstep2
  have hzero : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    calc
      (1 : K) + 1 = (-1 : K) + 1 := by rw [hval]
      _ = 0 := neg_add_cancel 1
  exact h2 hzero

end OMA.P_mo_400980

theorem OMA.solution : type_of% @OMA.S_mo_400980.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ d h
    exact OMA.P_mo_400980.multiplicity_one d h
  · intro K S _ _ u F hF hny
    exact OMA.P_mo_400980.rigidity_pointed u F hF hny
  · intro G K _ _ ω
    exact ⟨OMA.P_mo_400980.coboundary_is_cocycle ω,
      OMA.P_mo_400980.gaugeStrict_iff_coboundary ω⟩
  · intro K _
    exact ⟨OMA.P_mo_400980.omegaC2_cocycle K,
      OMA.P_mo_400980.omegaC2_not_coboundary K⟩
