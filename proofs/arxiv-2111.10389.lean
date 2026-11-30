import OMAStatements.S_arxiv_2111_10389

-- Problem: Proposition prop:1eig of Munier and Shnidman (arXiv 2111.10389), case O = ℤ_p
-- Upstream: formal-conjectures statements/arxiv-2111.10389.lean (declaration OMA.S_arxiv_2111_10389.main)
-- Proof: with e = 1 - D, g = [[1 - e s, e b], [e c, D + e s]] identifies the matrices with the triples
-- (s, b, c) with b c = s (1 - s). Grouping by y = s (1 - s): a unit y has φ = p^m (p - 1)
-- factorizations b c = y, and a non-unit y has exactly two roots s, one in each residue class
-- 0 and 1 (s ↦ s (1 - s) is injective on each class, and finite). So the count is
-- φ (q - 2 p^m) + 2 (q^2 - φ^2) = p^(2m+1) (p + 1) with q = p^(m+1).

namespace OMA.P_arxiv_2111_10389

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ}

instance instNZ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

noncomputable def red : ZMod (p ^ (m + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (ZMod p)

theorem unit_iff (x : ZMod (p ^ (m + 1))) : IsUnit x ↔ red x ≠ 0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff m.succ_pos, red, ZMod.castHom_apply,
    ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

theorem card_units :
    (univ.filter (fun x : ZMod (p ^ (m + 1)) => IsUnit x)).card = p ^ m * (p - 1) := by
  have h : univ.filter (fun x : ZMod (p ^ (m + 1)) => IsUnit x) =
      (univ : Finset (ZMod (p ^ (m + 1)))ˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    rfl
  rw [h, card_map, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out m.succ_pos]
  simp

theorem q_eq : p ^ (m + 1) = p ^ m * (p - 1) + p ^ m := by
  obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  subst hr
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem card_N0 : (univ.filter (fun x : ZMod (p ^ (m + 1)) => red x = 0)).card = p ^ m := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p ^ (m + 1)))))
    (fun x => IsUnit x)
  have h2 : univ.filter (fun x : ZMod (p ^ (m + 1)) => ¬ IsUnit x) =
      univ.filter (fun x => red x = 0) := by
    ext x; simp [unit_iff]
  rw [h2, card_units, card_univ, ZMod.card] at h1
  have := q_eq (p := p) (m := m)
  linarith

theorem card_N1 : (univ.filter (fun x : ZMod (p ^ (m + 1)) => red x = 1)).card = p ^ m := by
  rw [← card_N0 (p := p) (m := m)]
  refine card_nbij' (fun x => 1 - x) (fun x => 1 - x) ?_ ?_ ?_ ?_
  · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [map_sub, map_one, hx, sub_self]
  · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [map_sub, map_one, hx, sub_zero]
  · intro x _; simp
  · intro x _; simp

theorem inj_cls (c : ZMod p) (hc : 1 - c - c ≠ 0) (s t : ZMod (p ^ (m + 1)))
    (hs : red s = c) (ht : red t = c) (h : s * (1 - s) = t * (1 - t)) : s = t := by
  have hu : IsUnit (1 - s - t) := by
    rw [unit_iff, map_sub, map_sub, map_one, hs, ht]; exact hc
  have : (s - t) * (1 - s - t) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 this)

theorem exists_root (c : ZMod p) (hc0 : c * (1 - c) = 0) (hc : 1 - c - c ≠ 0)
    (hcard : (univ.filter (fun x : ZMod (p ^ (m + 1)) => red x = c)).card = p ^ m)
    (y : ZMod (p ^ (m + 1))) (hy : red y = 0) :
    ∃ s, red s = c ∧ s * (1 - s) = y := by
  have := surj_on_of_inj_on_of_card_le
    (s := univ.filter (fun x : ZMod (p ^ (m + 1)) => red x = c))
    (t := univ.filter (fun x : ZMod (p ^ (m + 1)) => red x = 0))
    (fun s _ => s * (1 - s)) ?_ ?_ ?_ y (by simp [hy])
  · obtain ⟨s, hs, hsy⟩ := this
    exact ⟨s, (mem_filter.1 hs).2, hsy.symm⟩
  · intro s hs
    have hs' := (mem_filter.1 hs).2
    simp [map_mul, map_sub, hs', hc0]
  · intro s t hs ht h
    exact inj_cls c hc s t (mem_filter.1 hs).2 (mem_filter.1 ht).2 h
  · rw [hcard, card_N0]

theorem two_roots (y : ZMod (p ^ (m + 1))) (hy : red y = 0) :
    (univ.filter (fun s : ZMod (p ^ (m + 1)) => s * (1 - s) = y)).card = 2 := by
  obtain ⟨s0, h0, e0⟩ := exists_root (0 : ZMod p) (by ring) (by simp) card_N0 y hy
  obtain ⟨s1, h1, e1⟩ := exists_root (1 : ZMod p) (by ring) (by simp) card_N1 y hy
  have hne : s0 ≠ s1 := by
    intro h; rw [h, h1] at h0; exact one_ne_zero h0
  have : univ.filter (fun s : ZMod (p ^ (m + 1)) => s * (1 - s) = y) = {s0, s1} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hs
      have hr : red s * (1 - red s) = 0 := by
        rw [← map_one red, ← map_sub, ← map_mul, hs, hy]
      rcases mul_eq_zero.1 hr with h | h
      · left
        exact inj_cls 0 (by simp) s s0 h h0 (by rw [hs, e0])
      · right
        have h' : red s = 1 := by linear_combination -h
        exact inj_cls 1 (by simp) s s1 h' h1 (by rw [hs, e1])
    · rintro (rfl | rfl)
      · exact e0
      · exact e1
  rw [this, card_pair hne]

theorem unit_fiber (y : ZMod (p ^ (m + 1))) (hy : IsUnit y) :
    (univ.filter (fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => x.1 * x.2 = y)).card =
      p ^ m * (p - 1) := by
  rw [← card_units (p := p) (m := m)]
  refine card_nbij' (fun x => x.1) (fun b => (b, b⁻¹ * y)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact isUnit_of_mul_isUnit_left (hx ▸ hy)
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    rw [← mul_assoc, ZMod.mul_inv_of_unit b hb, one_mul]
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    have hu : IsUnit x.1 := isUnit_of_mul_isUnit_left (hx ▸ hy)
    ext
    · rfl
    · simp only
      rw [← hx, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro b _
    rfl

theorem card_T :
    (univ.filter (fun x : ZMod (p ^ (m + 1)) × (ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1))) =>
      x.2.1 * x.2.2 = x.1 * (1 - x.1))).card = p ^ (2 * m + 1) * (p + 1) := by
  classical
  let h : ZMod (p ^ (m + 1)) → ℕ := fun y => (univ.filter (fun s : ZMod (p ^ (m + 1)) => s * (1 - s) = y)).card
  let g : ZMod (p ^ (m + 1)) → ℕ := fun y => (univ.filter (fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => x.1 * x.2 = y)).card
  have hsplit : (univ.filter (fun x : ZMod (p ^ (m + 1)) × (ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1))) => x.2.1 * x.2.2 = x.1 * (1 - x.1))).card =
      ∑ y : ZMod (p ^ (m + 1)), h y * g y := by
    rw [card_eq_sum_card_fiberwise (f := fun x : ZMod (p ^ (m + 1)) × (ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1))) => x.1 * (1 - x.1)) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun y _ => ?_)
    rw [← card_product]
    congr 1
    ext ⟨s, b, c⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.trans h1.symm, h1⟩
  rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun y : ZMod (p ^ (m + 1)) => IsUnit y)]
  have hU : ∑ y ∈ univ.filter (fun y : ZMod (p ^ (m + 1)) => IsUnit y), h y * g y =
      p ^ m * (p - 1) * (univ.filter (fun s : ZMod (p ^ (m + 1)) => IsUnit (s * (1 - s)))).card := by
    rw [card_eq_sum_card_fiberwise (f := fun s : ZMod (p ^ (m + 1)) => s * (1 - s))
      (t := univ.filter (fun y : ZMod (p ^ (m + 1)) => IsUnit y)) (fun s hs => by simpa using hs), mul_sum]
    refine sum_congr rfl (fun y hy => ?_)
    simp only [h, g]
    rw [unit_fiber y (mem_filter.1 hy).2, mul_comm]
    congr 1
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hs; exact ⟨hs ▸ (mem_filter.1 hy).2, hs⟩
    · exact fun hs => hs.2
  have hN : ∑ y ∈ univ.filter (fun y : ZMod (p ^ (m + 1)) => ¬ IsUnit y), h y * g y =
      2 * (univ.filter (fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => ¬ IsUnit (x.1 * x.2))).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => x.1 * x.2)
      (t := univ.filter (fun y : ZMod (p ^ (m + 1)) => ¬ IsUnit y)) (fun s hs => by simpa using hs), mul_sum]
    refine sum_congr rfl (fun y hy => ?_)
    have hy' : red y = 0 := by
      have := (mem_filter.1 hy).2
      rw [unit_iff, not_not] at this
      exact this
    simp only [h, g]
    rw [two_roots y hy']
    congr 1
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact ⟨hx ▸ (mem_filter.1 hy).2, hx⟩
    · exact fun hx => hx.2
  rw [hU, hN]
  -- the two remaining counts
  have hS : (univ.filter (fun s : ZMod (p ^ (m + 1)) => IsUnit (s * (1 - s)))).card + 2 * p ^ m = p ^ (m + 1) := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p ^ (m + 1)))))
      (fun s => IsUnit (s * (1 - s)))
    have h2 : univ.filter (fun s : ZMod (p ^ (m + 1)) => ¬ IsUnit (s * (1 - s))) =
        univ.filter (fun s => red s = 0) ∪ univ.filter (fun s => red s = 1) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_union, unit_iff, not_not, map_mul, map_sub,
        map_one, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linear_combination -h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [h]; ring)
    have h3 : Disjoint (univ.filter (fun s : ZMod (p ^ (m + 1)) => red s = 0)) (univ.filter (fun s => red s = 1)) := by
      rw [disjoint_filter]; intro s _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
    rw [h2, card_union_of_disjoint h3, card_N0, card_N1, card_univ, ZMod.card] at h1
    omega
  have hP : (univ.filter (fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => ¬ IsUnit (x.1 * x.2))).card +
      (p ^ m * (p - 1)) ^ 2 = (p ^ (m + 1)) ^ 2 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)))))
      (fun x => ¬ IsUnit (x.1 * x.2))
    have h2 : univ.filter (fun x : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => ¬ ¬ IsUnit (x.1 * x.2)) =
        (univ.filter (fun x : ZMod (p ^ (m + 1)) => IsUnit x)) ×ˢ (univ.filter (fun x : ZMod (p ^ (m + 1)) => IsUnit x)) := by
      ext x
      simp [IsUnit.mul_iff]
    rw [h2, card_product, card_units, card_univ, Fintype.card_prod, ZMod.card] at h1
    rw [sq, sq]
    exact h1
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  simp only [Nat.add_sub_cancel] at hS hP ⊢
  zify at hS hP ⊢
  linear_combination ((r + 1 : ℤ) ^ m * r) * hS + 2 * hP

end OMA.P_arxiv_2111_10389

open OMA.P_arxiv_2111_10389 OMA.S_arxiv_2111_10389 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10389.main := by
  intro p hp k hk D hD hD1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  classical
  set ei : ZMod (p ^ (m + 1)) := (1 - D)⁻¹
  have he : (1 - D) * ei = 1 := ZMod.mul_inv_of_unit _ hD1
  let T := {x : ZMod (p ^ (m + 1)) × (ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1))) // x.2.1 * x.2.2 = x.1 * (1 - x.1)}
  have hdet : ∀ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1))), (g - 1).det =
      (g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0 := by
    intro g
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply]
  let F : {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1))) // g.det = D ∧ (g - 1).det = 0} ≃ T :=
    { toFun := fun g => ⟨((1 - g.1 0 0) * ei, g.1 0 1 * ei, g.1 1 0 * ei), by
        obtain ⟨h1, h2⟩ := g.2
        rw [Matrix.det_fin_two] at h1
        rw [hdet] at h2
        simp only
        linear_combination ei ^ 2 * ((g.1 0 0 - 1) * h1 - g.1 0 0 * h2) +
          (1 - g.1 0 0) * ei * he⟩
      invFun := fun x => ⟨!![1 - (1 - D) * x.1.1, (1 - D) * x.1.2.1;
          (1 - D) * x.1.2.2, D + (1 - D) * x.1.1], by
        have hx := x.2
        constructor
        · rw [Matrix.det_fin_two_of]
          linear_combination (-(1 - D) ^ 2) * hx
        · rw [hdet]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.empty_val', Matrix.cons_val_fin_one]
          linear_combination (-(1 - D) ^ 2) * hx⟩
      left_inv := fun g => by
        obtain ⟨h1, h2⟩ := g.2
        rw [Matrix.det_fin_two] at h1
        rw [hdet] at h2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        · linear_combination -(1 - g.1 0 0) * he
        · linear_combination g.1 0 1 * he
        · linear_combination g.1 1 0 * he
        · linear_combination (1 - g.1 0 0) * he - h1 + h2
      right_inv := fun x => by
        apply Subtype.ext
        simp only
        ext
        · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
          linear_combination x.1.1 * he
        · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
          linear_combination x.1.2.1 * he
        · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
          linear_combination x.1.2.2 * he }
  rw [Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_subtype, card_T,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
