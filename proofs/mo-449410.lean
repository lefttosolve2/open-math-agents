import OMAStatements.S_mo_449410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449410.main := by
  intro n p q hp hq i j k hij hik hjk h
  have pij : p i ≠ p j := hp.ne hij
  have pik : p i ≠ p k := hp.ne hik
  have pjk : p j ≠ p k := hp.ne hjk
  have qij : q i ≠ q j := hq.ne hij
  have qik : q i ≠ q k := hq.ne hik
  have qjk : q j ≠ q k := hq.ne hjk
  have s1 : p i - p k ≠ 0 := sub_ne_zero.mpr pik
  have s2 : p j - p k ≠ 0 := sub_ne_zero.mpr pjk
  have s3 : p j - p i ≠ 0 := sub_ne_zero.mpr pij.symm
  have t1 : q i - q k ≠ 0 := sub_ne_zero.mpr qik
  have t2 : q j - q k ≠ 0 := sub_ne_zero.mpr qjk
  have t3 : q j - q i ≠ 0 := sub_ne_zero.mpr qij.symm
  have detP : (-(p i - p k)) * ((p j - p k) * p i) - ((p i - p k) * p j) * (-(p j - p k)) ≠ 0 := by
    have : (-(p i - p k)) * ((p j - p k) * p i) - ((p i - p k) * p j) * (-(p j - p k))
        = (p i - p k) * (p j - p k) * (p j - p i) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero s1 s2) s3
  have detQ : (-(q i - q k)) * ((q j - q k) * q i) - ((q i - q k) * q j) * (-(q j - q k)) ≠ 0 := by
    have : (-(q i - q k)) * ((q j - q k) * q i) - ((q i - q k) * q j) * (-(q j - q k))
        = (q i - q k) * (q j - q k) * (q j - q i) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero t1 t2) t3
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (q j - q k) * q i * (-(p i - p k)) + (-( (q i - q k) * q j)) * (-(p j - p k)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = (q j - q k) * q i * ((p i - p k) * p j) + (-( (q i - q k) * q j)) * ((p j - p k) * p i) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(-(q j - q k)) * (-(p i - p k)) + (-(q i - q k)) * (-(p j - p k)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = -(-(q j - q k)) * ((p i - p k) * p j) + (-(q i - q k)) * ((p j - p k) * p i) := ⟨_, rfl⟩
  have hdet : a * d - b * c ≠ 0 := by
    have : a * d - b * c = ((-(q i - q k)) * ((q j - q k) * q i) - ((q i - q k) * q j) * (-(q j - q k))) *
        ((-(p i - p k)) * ((p j - p k) * p i) - ((p i - p k) * p j) * (-(p j - p k))) := by
      rw [ha, hb, hc, hd]; ring
    rw [this]; exact mul_ne_zero detQ detP
  refine ⟨a, b, c, d, hdet, fun l => ?_⟩
  have hcross : ((p i - p k) * (p j - p l)) * ((q j - q k) * (q i - q l))
      = ((q i - q k) * (q j - q l)) * ((p j - p k) * (p i - p l)) := by
    by_cases hli : l = i
    · subst hli; ring
    by_cases hlj : l = j
    · subst hlj; ring
    by_cases hlk : l = k
    · subst hlk; ring
    have hpl : p i - p l ≠ 0 := sub_ne_zero.mpr (hp.ne (Ne.symm hli))
    have hql : q i - q l ≠ 0 := sub_ne_zero.mpr (hq.ne (Ne.symm hli))
    have hl := h l hli hlj hlk
    unfold OMA.S_mo_449410.cr at hl
    have e1 : p i - p l ≠ 0 := hpl
    field_simp [pij, pjk, qjk, hpl, hql, sub_ne_zero.mpr pjk, sub_ne_zero.mpr qjk] at hl
    linear_combination hl
  have hT : a * p l + b = q l * (c * p l + d) := by
    rw [ha, hb, hc, hd]
    linear_combination hcross
  have hB : c * p l + d ≠ 0 := by
    intro hB0
    have hT0 : a * p l + b = 0 := by rw [hT, hB0]; ring
    have hnp : (p i - p k) * (p j - p l) = 0 := by
      have : ((p i - p k) * (p j - p l)) * ((-(q i - q k)) * ((q j - q k) * q i) - ((q i - q k) * q j) * (-(q j - q k)))
          = (-(q i - q k)) * (a * p l + b) + ((q i - q k) * q j) * (c * p l + d) := by
        rw [ha, hb, hc, hd]; ring
      rw [hT0, hB0] at this
      simp only [mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right detQ
    have hdp : (p j - p k) * (p i - p l) = 0 := by
      have : ((p j - p k) * (p i - p l)) * ((-(q i - q k)) * ((q j - q k) * q i) - ((q i - q k) * q j) * (-(q j - q k)))
          = (-(q j - q k)) * (a * p l + b) + ((q j - q k) * q i) * (c * p l + d) := by
        rw [ha, hb, hc, hd]; ring
      rw [hT0, hB0] at this
      simp only [mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right detQ
    rcases mul_eq_zero.mp hnp with h1 | h1
    · exact s1 h1
    rcases mul_eq_zero.mp hdp with h2 | h2
    · exact s2 h2
    have : p j = p l := sub_eq_zero.mp h1
    have : p i = p l := sub_eq_zero.mp h2
    exact pij (by rw [‹p j = p l›, ‹p i = p l›])
  exact ⟨hB, by rw [eq_div_iff hB]; rw [hT]⟩