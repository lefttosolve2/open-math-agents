import OMAStatements.S_mo_478397

open OMA.S_mo_478397 MvPolynomial

private noncomputable def xVar : MvPolynomial (Option (Fin 1)) ℤ := X (some 0)
private noncomputable def polys : Finset (MvPolynomial (Option (Fin 1)) ℤ) :=
  {C 2, xVar ^ 2 + xVar + 1}

private theorem eval_x {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun (xVar ^ 2 + xVar + 1) a b = a 0 ^ 2 + a 0 + 1 := by
  simp [polyFun, xVar]

private theorem eval_two {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun (C 2) a b = (2 : R) := by
  simp [polyFun]

private theorem zmod_ifp (n : ℕ) (hn : 0 < n) : HasIFP polys (ZMod n) := by
  intro a b hb c hc
  change ∀ p ∈ polys, polyFun p a b = 0 at hb
  have ht : (2 : ZMod n) = 0 := by
    rw [← eval_two a b]
    exact hb _ (by simp [polys])
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp ht
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  interval_cases n
  · exact Subsingleton.elim b c
  · have hz := hb _ (by simp [polys] : xVar ^ 2 + xVar + 1 ∈ polys)
    rw [eval_x] at hz
    generalize a 0 = x at hz
    fin_cases x <;> contradiction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  classical
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hx : ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
    by_contra! hh
    have he : (Finset.univ : Finset K) ⊆ {0, 1} := by
      intro z _
      by_cases hz : z = 0
      · simp [hz]
      · simp [hh z hz]
    have hle := Finset.card_le_card he
    simp [hcard, zero_ne_one] at hle
  obtain ⟨x, hx0, hx1⟩ := hx
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hp := FiniteField.pow_card x
  rw [hcard] at hp
  have hz : x ^ 2 + x + 1 = 0 := by
    have hf : x * (x - 1) * (x ^ 2 + x + 1) = 0 := by
      linear_combination hp
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hx0 (sub_ne_zero.mpr hx1))
  have roots (b : K) : ∀ q ∈ polys, polyFun q (fun _ => x) b = 0 := by
    intro q hq
    simp only [polys, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [eval_two, htwo]
    · rw [eval_x, hz]
  have hi := h 1 polys zmod_ifp 2 2 (by decide) (fun _ => x)
  exact zero_ne_one (hi (roots 0) (roots 1))
