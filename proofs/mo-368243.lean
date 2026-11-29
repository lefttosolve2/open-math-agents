import OMAStatements.S_mo_368243
import Mathlib

/-!
# Proof of mo-368243

For an odd prime `p` and `a : ZMod p` such that `X ^ 2 + C a * X + 1` is irreducible,
we show that `psi a : ZMod p × ZMod p → ZMod p` is surjective by completing the square
and applying a pigeonhole argument on squares in `ZMod p`. Taking a section of `psi a`
on the nonzero elements of `ZMod p` yields the desired `Finset` of cardinality `p - 1`.
-/

open OMA.S_mo_368243 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_368243.main := by
  intro p _ hp_odd a hirr
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    obtain ⟨k, hk⟩ := hp_odd
    have := hp.two_le
    omega
  have ha2 : a ≠ 2 := by
    intro h
    rw [h] at hirr
    have hfac : (X : (ZMod p)[X]) ^ 2 + C 2 * X + 1 = (X + 1) * (X + 1) := by
      rw [show (C (2 : ZMod p) : (ZMod p)[X]) = 2 by exact map_ofNat C 2]
      ring
    rw [hfac] at hirr
    have hu : IsUnit (X + 1 : (ZMod p)[X]) := by
      rcases hirr.isUnit_or_isUnit rfl with h | h <;> exact h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [show (X + 1 : (ZMod p)[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C] at hdeg
    omega
  have ha_neg2 : a ≠ -2 := by
    intro h
    rw [h] at hirr
    have hfac : (X : (ZMod p)[X]) ^ 2 + C (-2) * X + 1 = (X - 1) * (X - 1) := by
      rw [show (C (-2 : ZMod p) : (ZMod p)[X]) = -2 by rw [map_neg, map_ofNat]]
      ring
    rw [hfac] at hirr
    have hu : IsUnit (X - 1 : (ZMod p)[X]) := by
      rcases hirr.isUnit_or_isUnit rfl with h | h <;> exact h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [show (X - 1 : (ZMod p)[X]) = X - C 1 by simp, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  let d : ZMod p := 1 - a ^ 2 / 4
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hd : d ≠ 0 := by
    intro hd0
    have h4d : 4 * d = 0 := by rw [hd0, mul_zero]
    have hmul : (2 - a) * (2 + a) = 0 := by
      have : (2 - a) * (2 + a) = 4 * d := by
        dsimp only [d]
        field_simp [h4]
        ring
      rw [this, h4d]
    rcases mul_eq_zero.mp hmul with h | h
    · exact ha2 (sub_eq_zero.mp h).symm
    · exact ha_neg2 (eq_neg_of_add_eq_zero_right h)
  let A : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p => u ^ 2)
  have hA_card : p < 2 * A.card := by
    have h0A : (0 : ZMod p) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ y ∈ A, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card := by
      simpa [A] using (Finset.card_eq_sum_card_fiberwise
        (f := fun u : ZMod p => u ^ 2) (s := Finset.univ) (t := A)
        (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    have hfib0 : (Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0)).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0) ⊆ {0} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at hu
        simp [hu]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hfib2 : ∀ y ∈ A.erase 0, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card ≤ 2 := by
      intro y hy
      obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      have hsub : Finset.univ.filter (fun u : ZMod p => u ^ 2 = y) ⊆ {u₀, -u₀} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hsq : u ^ 2 = u₀ ^ 2 := hu.trans hu₀.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsplit : ∑ y ∈ A, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card =
        (Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0)).card +
        ∑ y ∈ A.erase 0, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card :=
      (Finset.add_sum_erase A _ h0A).symm
    have hle : p ≤ 1 + 2 * (A.erase 0).card := by
      calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
        _ = (Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0)).card +
            ∑ y ∈ A.erase 0, (Finset.univ.filter (fun u : ZMod p => u ^ 2 = y)).card := by
          rw [hsum, hsplit]
        _ ≤ 1 + ∑ _y ∈ A.erase 0, 2 :=
          Nat.add_le_add hfib0 (Finset.sum_le_sum hfib2)
        _ = 1 + 2 * (A.erase 0).card := by simp [mul_comm]
    have herase : (A.erase 0).card = A.card - 1 := Finset.card_erase_of_mem h0A
    have hApos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨0, h0A⟩
    omega
  have hsum_sq : ∀ s : ZMod p, ∃ u w : ZMod p, u ^ 2 + d * w ^ 2 = s := by
    intro s
    let B : Finset (ZMod p) := A.image (fun z : ZMod p => s - d * z)
    have hB_card : B.card = A.card := by
      apply Finset.card_image_of_injective
      intro z₁ z₂ h
      have hmul : d * z₁ = d * z₂ := by
        have := congrArg (fun x => s - x) h
        simpa using this
      exact mul_left_cancel₀ hd hmul
    have hunion : (A ∪ B).card ≤ p := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = p := ZMod.card p
    have hinter : 0 < (A ∩ B).card := by
      have h := Finset.card_union_add_card_inter A B
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter] at hz
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hz.1
    obtain ⟨z', hz', hz'eq⟩ := Finset.mem_image.mp hz.2
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hz'
    refine ⟨u, w, ?_⟩
    rw [hu, hw, ← hz'eq]
    ring
  have hsurj : ∀ t : ZMod p, ∃ v : ZMod p × ZMod p, psi a v = t := by
    intro t
    let c : ZMod p := -(1 - a / 2) ^ 2 / (4 * d) - 1 / 4
    obtain ⟨u, w, huw⟩ := hsum_sq (t - c)
    let y : ZMod p := w - (1 - a / 2) / (2 * d)
    let x : ZMod p := u + (a / 2) * y + 1 / 2
    refine ⟨(x, y), ?_⟩
    have hpsi : psi a (x, y) = u ^ 2 + d * w ^ 2 + c := by
      dsimp only [psi, x, y, c]
      field_simp [h2, h4, hd]
      dsimp only [d]
      field_simp [h4]
      ring
    rw [hpsi, huw]
    ring
  let g : ZMod p → ZMod p × ZMod p := fun t => Classical.choose (hsurj t)
  have hg : ∀ t : ZMod p, psi a (g t) = t := fun t => Classical.choose_spec (hsurj t)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have := congrArg (psi a) h
    rwa [hg, hg] at this
  let S : Finset (ZMod p) := Finset.univ.erase 0
  refine ⟨S.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S hg_inj,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  · refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_erase,
        Finset.mem_univ, and_true] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      simpa [hg] using ht
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.coe_image, Set.mem_image] at hv₁ hv₂
      obtain ⟨t₁, _, rfl⟩ := hv₁
      obtain ⟨t₂, _, rfl⟩ := hv₂
      rw [hg, hg] at heq
      rw [heq]
    · intro t ht
      refine ⟨g t, ?_, hg t⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨t, ht, rfl⟩
