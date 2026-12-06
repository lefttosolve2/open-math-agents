import OMAStatements.S_mo_266109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266109.main := by
  intro p _hp I G _ _ _ P _ _ hP hquot hcop f
  let _ : IsCyclic (I ⧸ P) := hquot
  let g : P →* G := f.comp P.subtype
  have hPker : P ≤ f.ker := by
    intro x hx
    change f x = 1
    let y : P := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hP y
    have hdivp : orderOf (g y) ∣ p ^ n := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow, hn, map_one]
    have hdivcard : orderOf (g y) ∣ Fintype.card G := orderOf_dvd_card
    have hdivgcd : orderOf (g y) ∣ Nat.gcd (p ^ n) (Fintype.card G) :=
      Nat.dvd_gcd hdivp hdivcard
    have hgcd : Nat.gcd (p ^ n) (Fintype.card G) = 1 :=
      (hcop.pow_left n).gcd_eq_one
    have horder : orderOf (g y) = 1 := by
      rw [hgcd] at hdivgcd
      exact Nat.dvd_one.mp hdivgcd
    exact orderOf_eq_one_iff.mp horder
  let F : (I ⧸ P) →* G := QuotientGroup.lift P f hPker
  have hFrange : F.range = f.range := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine QuotientGroup.induction_on q ?_
      intro x
      exact ⟨x, by simp [F]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x : I ⧸ P), by simp [F]⟩
  have hsurj : Function.Surjective F.rangeRestrict := by
    intro z
    obtain ⟨q, hq⟩ := z.property
    refine ⟨q, ?_⟩
    apply Subtype.ext
    exact hq
  have hCyc : IsCyclic F.range :=
    isCyclic_of_surjective F.rangeRestrict hsurj
  rw [← hFrange]
  exact hCyc
