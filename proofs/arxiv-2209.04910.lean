import OMAStatements.S_arxiv_2209_04910

namespace OMA.P_arxiv_2209_04910

open OMA.S_arxiv_2209_04910

theorem solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hch : ringChar F = 2 := by
      have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
      have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact (hne1 h1).elim
      · exact h2'
    have hcard_dvd : 2 ∣ Fintype.card F := by
      have hch' : CharP F 2 := hch ▸ ringChar.charP F
      obtain ⟨k, hcard⟩ := FiniteField.card F 2
      rw [hcard.2]
      exact dvd_pow_self 2 k.ne_zero
    omega
  have h3ne_of_not_dvd : ∀ h3 : Fintype.card F % 3 ≠ 0, (3 : F) ≠ 0 := by
    intro h3 hzero
    have hch : ringChar F = 3 := by
      have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by simpa using hzero)
      have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
      · exact (hne1 h1).elim
      · exact h3'
    have hcard_dvd : 3 ∣ Fintype.card F := by
      have hch' : CharP F 3 := hch ▸ ringChar.charP F
      obtain ⟨k, hcard⟩ := FiniteField.card F 3
      rw [hcard.2]
      exact dvd_pow_self 3 k.ne_zero
    omega
  -- Equivalence: 3 * x^2 + 1 = 0 ↔ ω := (-1 + 3*x) / 2 satisfies ω^2 + ω + 1 = 0!
  -- Wait: (2 * ω + 1)^2 = -3 ↔ 4 * (ω^2 + ω + 1) = 0! And for x with 3*x^2 = -1, (3*x)^2 = -3!
  have hquad_iff : ∀ (h3 : (3 : F) ≠ 0) (x : F),
      3 * x ^ 2 + 1 = 0 ↔ ((3 * x - 1) / 2) ^ 2 + (3 * x - 1) / 2 + 1 = 0 := by
    intro h3 x
    have h4ne : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne
    have h1 : ((3 * x - 1) / 2) ^ 2 + (3 * x - 1) / 2 + 1 = (3 / 4 : F) * (3 * x ^ 2 + 1) := by
      field_simp [h2ne, h4ne]
      ring
    rw [h1]
    have h34 : (3 / 4 : F) ≠ 0 := div_ne_zero h3 (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne)
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left h34⟩
  constructor
  · -- Case q % 3 = 2: no roots!
    intro hmod x hx
    have h3 : (3 : F) ≠ 0 := h3ne_of_not_dvd (by omega)
    let ω : F := (3 * x - 1) / 2
    have hω : ω ^ 2 + ω + 1 = 0 := (hquad_iff h3 x).mp hx
    have hω_ne0 : ω ≠ 0 := fun h0 => by rw [h0] at hω; norm_num at hω
    have hω_ne1 : ω ≠ 1 := fun h1 => by
      rw [h1] at hω
      have : (3 : F) = 0 := by linear_combination hω
      exact h3 this
    have hω3 : ω ^ 3 = 1 := by
      have : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
      rw [hω, mul_zero] at this
      exact sub_eq_zero.mp this
    let u : Fˣ := Units.mk0 ω hω_ne0
    have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hω3)
    have hu1 : u ≠ 1 := fun h => hω_ne1 (congrArg Units.val h)
    have hord : orderOf u = 3 := by
      have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
      · exact (hu1 (orderOf_eq_one_iff.mp h1)).elim
      · exact h3'
    have hlag : orderOf u ∣ Fintype.card Fˣ := orderOf_dvd_card
    rw [hord, Fintype.card_units] at hlag
    omega
  · -- Case q % 3 = 1: exactly 2 distinct roots!
    intro hmod
    have h3 : (3 : F) ≠ 0 := h3ne_of_not_dvd (by omega)
    have hdvd3 : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      omega
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 3 hdvd3
    let ω : F := (u : F)
    have hω3 : ω ^ 3 = 1 := by
      have : u ^ 3 = 1 := by rw [← hu_ord]; exact pow_orderOf_eq_one u
      exact congrArg Units.val this
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have : u = 1 := Units.ext h1
      rw [this, orderOf_one] at hu_ord
      norm_num at hu_ord
    have hω_quad : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
        calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    let r : F := (2 * ω + 1) / 3
    have hr_root : 3 * r ^ 2 + 1 = 0 := by
      dsimp only [r]
      field_simp [h3]
      linear_combination 4 * hω_quad
    have hr_ne0 : r ≠ 0 := fun h0 => by
      rw [h0] at hr_root
      norm_num at hr_root
    have hr_ne_neg : r ≠ -r := fun h => hr_ne0 (by
      have : 2 * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2ne)
    have hfilter : Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0) = {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hdiff : 3 * (x - r) * (x + r) = 0 := by
          linear_combination hx - hr_root
        have hprod : (x - r) * (x + r) = 0 := by
          have : 3 * ((x - r) * (x + r)) = 0 := by linear_combination hdiff
          exact (mul_eq_zero.mp this).resolve_left h3
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      · rintro (rfl | rfl)
        · exact hr_root
        · linear_combination hr_root
    rw [hfilter, Finset.card_pair hr_ne_neg]

end OMA.P_arxiv_2209_04910

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main :=
  OMA.P_arxiv_2209_04910.solution
