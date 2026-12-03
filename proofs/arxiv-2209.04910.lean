import OMAStatements.S_arxiv_2209_04910
import Mathlib

private lemma char_ne_of_card_mod {F : Type} [Field F] [Fintype F]
    (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ Fintype.card F) : (p : F) ≠ 0 := by
  intro h0
  have hrc_dvd : ringChar F ∣ p := (ringChar.spec F p).mp h0
  have hrc_ne0 : ringChar F ≠ 0 := by
    intro hrc0
    have hcard0 : ((Fintype.card F : ℕ) : F) = 0 := by
      have : (Fintype.card F : ℕ) • (1 : F) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (addOrderOf_dvd_card (x := (1 : F)))
      simpa [nsmul_eq_mul] using this
    have := (ringChar.spec F (Fintype.card F)).mp hcard0
    rw [hrc0, zero_dvd_iff] at this
    exact Fintype.card_ne_zero this
  have hrc_prime : (ringChar F).Prime :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hrc_ne0
  have hrc_eq : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hrc_prime hp).mp hrc_dvd
  have hchar : CharP F p := hrc_eq ▸ ringChar.charP F
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  apply hndvd
  rw [hcard]
  exact dvd_pow_self p n.ne_zero

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have h2ne : (2 : F) ≠ 0 := char_ne_of_card_mod 2 Nat.prime_two (by omega)
  constructor
  · intro hmod3 x hx
    have h3ne : (3 : F) ≠ 0 := char_ne_of_card_mod 3 Nat.prime_three (by omega)
    let ω : F := (3 * x - 1) / 2
    have hω_quad : ω ^ 2 + ω + 1 = 0 := by
      dsimp only [ω]
      field_simp
      linear_combination 3 * hx
    have hω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_quad
    have hω_ne1 : ω ≠ 1 := by
      intro h1; rw [h1] at hω_quad
      exact h3ne (by linear_combination hω_quad)
    have hω_ne0 : ω ≠ 0 := by
      intro h0; rw [h0] at hω_cube; simp at hω_cube
    let u : Fˣ := Units.mk0 ω hω_ne0
    have hu_cube : u ^ 3 = 1 := Units.ext (by simpa [u] using hω_cube)
    have hu_ne1 : u ≠ 1 := fun h => hω_ne1 (congrArg Units.val h)
    have hord : orderOf u = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime hu_cube hu_ne1
    have hdvd : orderOf u ∣ Fintype.card Fˣ := orderOf_dvd_card
    rw [hord, Fintype.card_units] at hdvd
    omega
  · intro hmod3
    have h3ne : (3 : F) ≠ 0 := char_ne_of_card_mod 3 Nat.prime_three (by omega)
    have hcard_gt : 1 < Fintype.card F := Fintype.one_lt_card
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have h3dvd : 3 ∣ Fintype.card F - 1 := by omega
    let k : ℕ := (Fintype.card F - 1) / 3
    have hk3 : 3 * k = Fintype.card F - 1 := Nat.mul_div_cancel' h3dvd
    let u : Fˣ := g ^ k
    have hu_cube : u ^ 3 = 1 := by
      dsimp only [u]; rw [← pow_mul, mul_comm, hk3, ← hord_g, pow_orderOf_eq_one]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1
      rw [hord_g] at hdvd
      have hk_pos : 0 < k := by dsimp only [k]; omega
      have hle : Fintype.card F - 1 ≤ k := Nat.le_of_dvd hk_pos hdvd
      omega
    have hω_quad : (u : F) ^ 2 + (u : F) + 1 = 0 := by
      have hfac : ((u : F) - 1) * ((u : F) ^ 2 + (u : F) + 1) = 0 := by
        have h3 : (u : F) ^ 3 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu_cube
        linear_combination h3
      have hne : (u : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu_ne1 (Units.ext h))
      exact (mul_eq_zero.mp hfac).resolve_left hne
    let x1 : F := (2 * (u : F) + 1) / 3
    have hx1 : 3 * x1 ^ 2 + 1 = 0 := by
      dsimp only [x1]; field_simp; linear_combination 4 * hω_quad
    have hx1_ne0 : x1 ≠ 0 := by
      intro h0; rw [h0] at hx1; simp at hx1
    have hx1_ne_neg : x1 ≠ -x1 := by
      intro h; have : 2 * x1 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).elim h2ne hx1_ne0
    have hfilt : Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0) = {x1, -x1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hfac : 3 * ((x - x1) * (x + x1)) = 0 := by linear_combination hx - hx1
        have hfac' : (x - x1) * (x + x1) = 0 := (mul_eq_zero.mp hfac).resolve_left h3ne
        rcases mul_eq_zero.mp hfac' with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact hx1
        · simpa using hx1
    rw [hfilt, Finset.card_pair hx1_ne_neg]
