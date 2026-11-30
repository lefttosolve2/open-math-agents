import OMAStatements.S_mo_431729
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431729.main) := by
  intro h
  classical
  let f : ℕ → ℚ := fun n => 1 - 1 / ((n : ℚ) + 1)
  have hmono : Monotone f := by
    intro a b hab
    have hab' : ((a : ℚ) + 1) ≤ ((b : ℚ) + 1) := by exact_mod_cast Nat.add_le_add_right hab 1
    have : (1 : ℚ) / ((b : ℚ) + 1) ≤ 1 / ((a : ℚ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hab'
    show 1 - 1 / ((a : ℚ) + 1) ≤ 1 - 1 / ((b : ℚ) + 1)
    linarith
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : (1 : ℚ) / ((a : ℚ) + 1) = 1 / ((b : ℚ) + 1) := by
      have : 1 - 1 / ((a : ℚ) + 1) = 1 - 1 / ((b : ℚ) + 1) := hab
      linarith
    have ha : (0 : ℚ) < (a : ℚ) + 1 := by positivity
    have hb : (0 : ℚ) < (b : ℚ) + 1 := by positivity
    rw [div_eq_div_iff ha.ne' hb.ne'] at hab'
    have : (a : ℚ) = b := by linarith
    exact_mod_cast this
  have hpwo : (Set.range f).IsPWO := by
    rw [← Set.image_univ]
    exact (Set.isPWO_univ_iff.mpr inferInstance).image_of_monotone hmono
  let r : HahnSeries ℚ ℤ := ⟨fun g => if g ∈ Set.range f then 1 else 0, by
    apply hpwo.mono
    intro g hg
    by_contra hng
    simp [Function.mem_support] at hg
    exact hng hg⟩
  obtain ⟨p, hp, hge⟩ := h ℚ ℤ r 1
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
  obtain ⟨g, hg, hgp⟩ := (hinf.sdiff hp).nonempty
  have hp0 : p.coeff g = 0 := by
    by_contra hne
    exact hgp ((HahnSeries.mem_support p g).mpr hne)
  have hcoeff : (r - p).coeff g = 1 := by
    rw [HahnSeries.coeff_sub, hp0, sub_zero]
    show (if g ∈ Set.range f then (1 : ℤ) else 0) = 1
    rw [if_pos hg]
  have hmem : g ∈ (r - p).support := by
    rw [HahnSeries.mem_support, hcoeff]
    norm_num
  have hle := hge g hmem
  obtain ⟨n, rfl⟩ := hg
  have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  have : (1 : ℚ) ≤ 1 - 1 / ((n : ℚ) + 1) := hle
  linarith
