import OMAStatements.S_arxiv_2209_04910

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hq
  let q := Fintype.card F
  have qpos : 0 < q := Fintype.card_pos
  have hcast (p : ℕ) [Fact p.Prime] (h : (p:F) = 0) : p ∣ q := by
    have ho : addOrderOf (1 : F) = p := by
      apply addOrderOf_eq_prime _ one_ne_zero
      simpa [nsmul_eq_mul] using h
    have hd := addOrderOf_dvd_natCard (1 : F)
    rw [ho, Nat.card_eq_fintype_card] at hd
    exact hd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h₂ : (2 : F) ≠ 0 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd (hcast 2 h)
    change q % 2 = 1 at hq
    omega
  have h₃ (h : q % 3 ≠ 0) : (3 : F) ≠ 0 := by
    intro h0
    exact h (Nat.mod_eq_zero_of_dvd (hcast 3 h0))
  have auxiliary (x : F) (hx : 3*x^2+1=0) :
      let z := (3*x-1)/2
      z^2+z+1=0 := by
    dsimp only
    field_simp [h₂]
    linear_combination (3 : F)*hx
  constructor
  · intro hq₃ x hx
    change q % 3 = 2 at hq₃
    have hn₃ := h₃ (by omega)
    let z := (3*x-1)/2
    have hz : z^2+z+1=0 := auxiliary x hx
    have hz1 : z ≠ 1 := by
      intro e
      rw [e] at hz
      exact hn₃ (by linear_combination hz)
    have hz3 : z^3=1 := by linear_combination (z-1)*hz
    have hz0 : z ≠ 0 := by
      intro e
      simp [e] at hz3
    have ho : orderOf z = 3 := orderOf_eq_prime hz3 hz1
    have hd : 3 ∣ q-1 := ho ▸ orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z hz0)
    have hh := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hq₃
    change q % 3 = 1 at hq₃
    have hn₃ := h₃ (by omega)
    have hd : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      change 3 ∣ q-1
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 hd
    let z : F := u
    have hzorder : orderOf z = 3 := orderOf_units.trans hu
    have ⟨hz3,hz1⟩ := orderOf_eq_prime_iff.mp hzorder
    have hz : z^2+z+1=0 := by
      have hprod : (z-1)*(z^2+z+1)=0 := by linear_combination hz3
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz1)
    let x := (2*z+1)/3
    have hx : 3*x^2+1=0 := by
      dsimp only [x]
      field_simp [hn₃]
      linear_combination (4 : F)*hz
    have hx0 : x ≠ 0 := by
      intro e
      simp [e] at hx
    have hxx : x ≠ -x := by
      intro e
      have hp : 2*x=0 := by linear_combination e
      exact hx0 ((mul_eq_zero.mp hp).resolve_left h₂)
    have hset : (univ.filter (fun y : F => 3*y^2+1=0)) = {x,-x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hy
        have hprod : 3*((y-x)*(y+x))=0 := by linear_combination hy-hx
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hn₃) with he|he
        · exact Or.inl (sub_eq_zero.mp he)
        · exact Or.inr (eq_neg_of_add_eq_zero_left he)
      · rintro (rfl|rfl)
        · exact hx
        · simpa using hx
    rw [hset, card_insert_of_notMem (by simpa using hxx), card_singleton]
