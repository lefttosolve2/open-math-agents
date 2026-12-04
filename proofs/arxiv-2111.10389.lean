import OMAStatements.S_arxiv_2111_10389
import Mathlib
namespace OMA.P2111

open Finset

theorem fib {R G : Type*} [AddCommGroup R] [Fintype R] [AddCommGroup G] [DecidableEq G]
    (f : R →+ G) (t : G) :
    (univ.filter (fun c => f c = t)).card =
      if (∃ c, f c = t) then (univ.filter (fun c => f c = 0)).card else 0 := by
  split_ifs with h
  · obtain ⟨c0, hc0⟩ := h
    apply Finset.card_bij (fun c _ => c - c0)
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [map_sub, hc, hc0, sub_self]
    · intro c1 _ c2 _ h
      exact sub_left_injective h
    · intro c hc
      refine ⟨c + c0, ?_, by abel⟩
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [map_add, hc, hc0, zero_add]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ hc
    exact h ⟨c, hc⟩

theorem IK {R G : Type*} [AddCommGroup R] [Fintype R] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : R →+ G) :
    (univ.filter (fun t => ∃ c, f c = t)).card * (univ.filter (fun c => f c = 0)).card =
      Fintype.card R := by
  have h1 : ∑ t, (univ.filter (fun c => f c = t)).card = Fintype.card R := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun c => f c) (by simp)).symm
  rw [← h1, Finset.sum_congr rfl (fun t _ => fib f t)]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]

variable {R F : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Field F] [DecidableEq F]

theorem trans_card (b e : R) :
    (univ.filter (fun a => ∃ c, b * c = a - e)).card =
      (univ.filter (fun x => ∃ c, b * c = x)).card := by
  apply Finset.card_bij (fun a _ => a - e)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha
  · intro a1 _ a2 _ h; exact sub_left_injective h
  · intro x hx
    refine ⟨x + e, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, by rw [hc]; ring⟩

theorem per_b (π : R →+* F) (hu : ∀ x, IsUnit x ↔ π x ≠ 0) (D : R) (h1D : IsUnit (1 - D))
    (b : R) :
    ∑ a, (univ.filter (fun c => b * c = -((a - 1) * (a - D)))).card =
      if π b = 0 then 2 * Fintype.card R else Fintype.card R := by
  have hfib : ∀ a, (univ.filter (fun c => b * c = -((a - 1) * (a - D)))).card =
      if (∃ c, b * c = -((a - 1) * (a - D))) then (univ.filter (fun c => b * c = 0)).card
        else 0 := fun a => fib (AddMonoidHom.mulLeft b) _
  rw [Finset.sum_congr rfl (fun a _ => hfib a)]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  have hIK := IK (AddMonoidHom.mulLeft b)
  simp only [AddMonoidHom.coe_mulLeft] at hIK
  have hπ1D : π (1 - D) ≠ 0 := (hu _).1 h1D
  split_ifs with hb
  · -- b nonunit
    have hsplit : univ.filter (fun a => ∃ c, b * c = -((a - 1) * (a - D))) =
        univ.filter (fun a => ∃ c, b * c = a - 1) ∪ univ.filter (fun a => ∃ c, b * c = a - D) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨c, hc⟩
        have h0 : π ((a - 1) * (a - D)) = 0 := by
          have := congrArg π hc
          rw [map_mul, hb, zero_mul, map_neg] at this
          exact neg_eq_zero.1 this.symm
        rw [map_mul, mul_eq_zero] at h0
        rcases h0 with h | h
        · left
          have hu2 : IsUnit (a - D) := (hu _).2 (by
            have : a - D = (a - 1) + (1 - D) := by ring
            rw [this, map_add, h, zero_add]; exact hπ1D)
          obtain ⟨u, hu'⟩ := hu2
          refine ⟨-(c * ↑u⁻¹), ?_⟩
          rw [← hu'] at hc
          calc b * -(c * ↑u⁻¹) = -(b * c) * ↑u⁻¹ := by ring
            _ = (a - 1) * (↑u * ↑u⁻¹) := by rw [hc]; ring
            _ = a - 1 := by rw [Units.mul_inv, mul_one]
        · right
          have hu2 : IsUnit (a - 1) := (hu _).2 (by
            have : a - 1 = (a - D) - (1 - D) := by ring
            rw [this, map_sub, h, zero_sub, neg_ne_zero]; exact hπ1D)
          obtain ⟨u, hu'⟩ := hu2
          refine ⟨-(c * ↑u⁻¹), ?_⟩
          rw [← hu'] at hc
          calc b * -(c * ↑u⁻¹) = -(b * c) * ↑u⁻¹ := by ring
            _ = (a - D) * (↑u * ↑u⁻¹) := by rw [hc]; ring
            _ = a - D := by rw [Units.mul_inv, mul_one]
      · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
        · exact ⟨-(c * (a - D)), by rw [← hc]; ring⟩
        · exact ⟨-(c * (a - 1)), by rw [← hc]; ring⟩
    have hdisj : Disjoint (univ.filter (fun a => ∃ c, b * c = a - 1))
        (univ.filter (fun a => ∃ c, b * c = a - D)) := by
      rw [Finset.disjoint_filter]
      rintro a - ⟨c1, h1⟩ ⟨c2, h2⟩
      apply hπ1D
      have e1 := congrArg π h1
      have e2 := congrArg π h2
      rw [map_mul, hb, zero_mul] at e1 e2
      have : 1 - D = (a - D) - (a - 1) := by ring
      rw [this, map_sub, ← e1, ← e2, sub_zero]
    rw [hsplit, card_union_of_disjoint hdisj, trans_card, trans_card, ← hIK]
    ring_nf
    congr 1
  · have hbu : IsUnit b := (hu b).2 hb
    obtain ⟨u, rfl⟩ := hbu
    have hall : univ.filter (fun a => ∃ c, (u : R) * c = -((a - 1) * (a - D))) = univ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact ⟨((u⁻¹ : Rˣ) : R) * -((a - 1) * (a - D)), by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    have hK : univ.filter (fun c => (u : R) * c = 0) = {0} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        have := congrArg (fun x => ((u⁻¹ : Rˣ) : R) * x) h
        simpa [← mul_assoc] using this
      · rintro rfl; exact mul_zero _
    rw [hall, hK, card_univ, card_singleton, mul_one]

theorem count_triples (π : R →+* F) (hu : ∀ x, IsUnit x ↔ π x ≠ 0) (D : R)
    (h1D : IsUnit (1 - D)) :
    (univ.filter (fun x : R × R × R => x.2.1 * x.2.2 = -((x.1 - 1) * (x.1 - D)))).card =
      Fintype.card R * (Fintype.card R + (univ.filter (fun b => π b = 0)).card) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have : ∀ a b : R, (∑ c, if b * c = -((a - 1) * (a - D)) then 1 else 0) =
      (univ.filter (fun c => b * c = -((a - 1) * (a - D)))).card := by
    intro a b; rw [Finset.card_filter]
  simp only [this]
  rw [Finset.sum_comm]
  simp_rw [per_b π hu D h1D]
  rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have hc : (univ.filter (fun b => ¬ π b = 0)).card =
      Fintype.card R - (univ.filter (fun b => π b = 0)).card := by
    rw [Finset.filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
  have hle : (univ.filter (fun b => π b = 0)).card ≤ Fintype.card R := by
    rw [← card_univ]; exact card_filter_le _ _
  rw [hc]
  set M := (univ.filter (fun b => π b = 0)).card
  set N := Fintype.card R
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, Nat.add_sub_cancel_left]
  ring

end OMA.P2111

open Finset OMA.P2111 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10389.main := by
  intro p hp k hk D hD h1D
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hπ : ∀ x : ZMod (p ^ k), π x = ((x.val : ℕ) : ZMod p) := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast π x.val
  have hu : ∀ x : ZMod (p ^ k), IsUnit x ↔ π x ≠ 0 := by
    intro x
    rw [hπ, Ne, ZMod.natCast_eq_zero_iff]
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  -- matrix count = triple count
  have hbij : Nat.card {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) // g.det = D ∧ (g - 1).det = 0} =
      (univ.filter (fun x : ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) =>
        x.2.1 * x.2.2 = -((x.1 - 1) * (x.1 - D)))).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine
      { toFun := fun g => ⟨(g.1 0 0, g.1 0 1, g.1 1 0), ?_⟩
        invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2, D + 1 - x.1.1], ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · obtain ⟨g, h1, h2⟩ := g
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1 h2 ⊢
      linear_combination (g 0 0 - 1) * h1 - (g 0 0) * h2
    · obtain ⟨⟨a, b, c⟩, h⟩ := x
      simp only at h
      simp only [Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.det_fin_two]
      constructor
      · linear_combination -h
      · linear_combination -h
    · rintro ⟨g, h1, h2⟩
      apply Subtype.ext
      have h3 : g 1 1 = D + 1 - g 0 0 := by
        simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1 h2
        linear_combination h1 - h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h3]
    · rintro ⟨⟨a, b, c⟩, h⟩
      rfl
  rw [hbij, count_triples π hu D h1D, ZMod.card]
  -- count kernel of π
  have hM : (univ.filter (fun b : ZMod (p ^ k) => π b = 0)).card = p ^ (k - 1) := by
    have h := IK π.toAddMonoidHom
    have hsurj : univ.filter (fun t : ZMod p => ∃ c, π.toAddMonoidHom c = t) = univ := by
      ext t
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact ZMod.ringHom_surjective π t
    rw [hsurj, card_univ, ZMod.card, ZMod.card] at h
    have h' : p * (univ.filter (fun b : ZMod (p ^ k) => π b = 0)).card = p * p ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
      simpa using h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h'
  rw [hM]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  rw [show 2 * (1 + j) - 1 = 2 * j + 1 by omega]
  ring
