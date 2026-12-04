import OMAStatements.S_mo_76628
import Mathlib

-- Problem: Hilbert class field of Quadratic fields
-- Upstream: formal-conjectures statements/mo-76628.lean:0 (declaration OMA.S_mo_76628.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea: in a UFD every irreducible is prime. The element 2 is irreducible because the
-- norm a^2 + d b^2 (with d at least 5) only takes the values 0, 1, 4 or values at least 5,
-- so a factorization of 2 (norm 4) has a factor of norm 1, a unit. But 2 is not prime:
-- it divides (1 + sqrt(-d)) (1 - sqrt(-d)) = 1 + d and divides neither factor.

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 hdom hufm
  have hd5 : (5 : ℤ) ≤ (d : ℤ) := by omega
  have h2 : (2 : ℤ√(-(d : ℤ))) = ((2 : ℤ) : ℤ√(-(d : ℤ))) := by norm_cast
  have hn2 : (2 : ℤ√(-(d : ℤ))).norm = 4 := by
    rw [h2, Zsqrtd.norm_intCast]; norm_num
  -- possible values of the norm
  have key : ∀ c : ℤ√(-(d : ℤ)),
      c.norm = 0 ∨ c.norm = 1 ∨ c.norm = 4 ∨ 5 ≤ c.norm := by
    intro c
    rw [Zsqrtd.norm_def]
    generalize c.re = x
    generalize c.im = y
    by_cases hy : y = 0
    · subst hy
      have hx : x ≤ -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
      rcases hx with h | h | h | h | h | h | h
      · right; right; right; nlinarith
      · subst h; right; right; left; norm_num
      · subst h; right; left; norm_num
      · subst h; left; norm_num
      · subst h; right; left; norm_num
      · subst h; right; right; left; norm_num
      · right; right; right; nlinarith
    · right; right; right
      have hy1 : 1 ≤ y * y := by
        rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
      nlinarith [mul_self_nonneg x]
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      rw [← Zsqrtd.norm_eq_one_iff, hn2] at hu
      norm_num at hu
    · intro a b hab
      have hn := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, hn2] at hn
      have hua : a.norm = 1 → IsUnit a := fun h => by
        rw [← Zsqrtd.norm_eq_one_iff, h]; rfl
      have hub : b.norm = 1 → IsUnit b := fun h => by
        rw [← Zsqrtd.norm_eq_one_iff, h]; rfl
      rcases key a with ha | ha | ha | ha
      · rw [ha] at hn; norm_num at hn
      · exact Or.inl (hua ha)
      · right
        apply hub
        rw [ha] at hn
        omega
      · exfalso
        rcases key b with hb | hb | hb | hb
        · rw [hb] at hn; norm_num at hn
        · rw [hb] at hn; omega
        · rw [hb] at hn; omega
        · nlinarith
  have hprime : Prime (2 : ℤ√(-(d : ℤ))) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    rw [h2, Zsqrtd.intCast_dvd]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · have : (1 : ℤ) * 1 + -(d : ℤ) * 1 * -1 = 2 * (((d : ℤ) + 1) / 2) := by
        ring_nf
        omega
      rw [this]
      exact Dvd.intro _ rfl
    · norm_num
  rcases hprime.dvd_or_dvd hdvd with h | h
  · rw [h2, Zsqrtd.intCast_dvd] at h
    have h' : (2 : ℤ) ∣ 1 := h.2
    norm_num at h'
  · rw [h2, Zsqrtd.intCast_dvd] at h
    have h' : (2 : ℤ) ∣ -1 := h.2
    norm_num at h'
