import OMAReductions.R_arxiv_2606_03627_R1

-- Step arxiv-2606.03627.R1.H2: hypothesis H2 of reduction arxiv-2606.03627.R1
-- Credit: @semyonfox
-- H2: the global L^2 extension bound for spheres of nonzero radius in F_p^4, from Plancherel
-- and the lower bound |S_j| >= p^3 / 2 for p >= 7, counted through sums of two squares

namespace SphereL2

open OMA.S_arxiv_2606_03627 Finset

/-! ### Plancherel for the extension operator -/

section Plancherel

variable {p : ℕ} [NeZero p]

theorem character_eq (t : ZMod p) : character t = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem char_sum (g : Fin 4 → ZMod p) :
    ZMod.stdAddChar (∑ i, g i) = ∏ i, (ZMod.stdAddChar (g i) : ℂ) := by
  simp [Fin.sum_univ_four, Fin.prod_univ_four, AddChar.map_add_eq_mul]

theorem orth (z : VectorSpace p) :
    ∑ x : VectorSpace p, ZMod.stdAddChar (∑ i, x i * z i) =
      if z = 0 then ((p : ℂ) ^ 4) else 0 := by
  simp only [char_sum]
  rw [← Fintype.prod_sum (fun i a => ZMod.stdAddChar (a * z i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  split_ifs with h
  · simp [h, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h'
      push_neg at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem plancherelC (S : Finset (VectorSpace p)) (f : VectorSpace p → ℂ) :
    ∑ x : VectorSpace p, (∑ y ∈ S, f y * ZMod.stdAddChar (∑ i, x i * y i)) *
        (starRingEnd ℂ) (∑ y ∈ S, f y * ZMod.stdAddChar (∑ i, x i * y i)) =
      (p : ℂ) ^ 4 * ∑ y ∈ S, f y * (starRingEnd ℂ) (f y) := by
  have key : ∀ x y y' : VectorSpace p,
      (f y * ZMod.stdAddChar (∑ i, x i * y i)) *
          (starRingEnd ℂ) (f y' * ZMod.stdAddChar (∑ i, x i * y' i)) =
        f y * (starRingEnd ℂ) (f y') * ZMod.stdAddChar (∑ i, x i * (y - y') i) := by
    intro x y y'
    rw [map_mul, ← AddChar.map_neg_eq_conj]
    have : (∑ i, x i * (y - y') i) = (∑ i, x i * y i) + -(∑ i, x i * y' i) := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [this, AddChar.map_add_eq_mul]
    ring
  calc ∑ x : VectorSpace p, (∑ y ∈ S, f y * ZMod.stdAddChar (∑ i, x i * y i)) *
        (starRingEnd ℂ) (∑ y ∈ S, f y * ZMod.stdAddChar (∑ i, x i * y i))
      = ∑ x : VectorSpace p, ∑ y ∈ S, ∑ y' ∈ S,
          f y * (starRingEnd ℂ) (f y') * ZMod.stdAddChar (∑ i, x i * (y - y') i) := by
        refine sum_congr rfl fun x _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        simp_rw [key]
    _ = ∑ y ∈ S, ∑ y' ∈ S, f y * (starRingEnd ℂ) (f y') *
          ∑ x : VectorSpace p, ZMod.stdAddChar (∑ i, x i * (y - y') i) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ y ∈ S, ∑ y' ∈ S, f y * (starRingEnd ℂ) (f y') *
          (if y - y' = 0 then ((p : ℂ) ^ 4) else 0) := by
        simp_rw [orth]
    _ = (p : ℂ) ^ 4 * ∑ y ∈ S, f y * (starRingEnd ℂ) (f y) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y hy => ?_
        simp_rw [sub_eq_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp [hy, mul_comm]

theorem plancherel (S : Finset (VectorSpace p)) (f : VectorSpace p → ℂ) :
    ∑ x : VectorSpace p, ‖∑ y ∈ S, f y * ZMod.stdAddChar (∑ i, x i * y i)‖ ^ 2 =
      (p : ℝ) ^ 4 * ∑ y ∈ S, ‖f y‖ ^ 2 := by
  have hn : ∀ w : ℂ, ((‖w‖ : ℂ)) ^ 2 = w * (starRingEnd ℂ) w := by
    intro w
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  simp only [hn]
  exact plancherelC S f

theorem extension_sq (j : ZMod p) (f : VectorSpace p → ℂ) :
    ∑ x : VectorSpace p, ‖extension j f x‖ ^ 2 =
      (p : ℝ) ^ 4 * (∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ) ^ 2 := by
  have h := plancherel (sphere j) f
  simp only [extension, norm_div, Complex.norm_natCast, div_pow, character_eq]
  rw [← Finset.sum_div, h]

end Plancherel

/-! ### The size of a sphere -/

section Count

variable {p : ℕ} [hp : Fact p.Prime]

/-- the number of representations of `c` as a sum of two squares -/
def C (c : ZMod p) : ℕ := (univ.filter (fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = c)).card

theorem C_le (c k : ZMod p) (hk : k ≠ 0) : C c ≤ C (k * c) := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p k
  unfold C
  refine card_le_card_of_injOn (fun q => (a * q.1 - b * q.2, a * q.2 + b * q.1)) ?_ ?_
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_coe, mem_filter] at hq ⊢
    rw [← hab, ← hq]
    ring
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hk' : a ^ 2 + b ^ 2 ≠ 0 := hab ▸ hk
    have e1 : (a ^ 2 + b ^ 2) * (q.1 - q'.1) = 0 := by linear_combination a * h1 + b * h2
    have e2 : (a ^ 2 + b ^ 2) * (q.2 - q'.2) = 0 := by linear_combination a * h2 - b * h1
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hk'
    rcases mul_eq_zero.mp e2 with h' | h'
    · exact absurd h' hk'
    exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h')

theorem C_eq (c : ZMod p) (hc : c ≠ 0) : C c = C (1 : ZMod p) := by
  apply le_antisymm
  · have := C_le c c⁻¹ (inv_ne_zero hc)
    rwa [inv_mul_cancel₀ hc] at this
  · have := C_le (1 : ZMod p) c hc
    rwa [mul_one] at this

theorem C_zero : C (0 : ZMod p) ≤ 2 * p := by
  unfold C
  set s := univ.filter (fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 0)
  rw [card_eq_sum_card_fiberwise (f := fun q : ZMod p × ZMod p => q.1) (t := univ)
    (fun _ _ => mem_univ _)]
  have hfib : ∀ a : ZMod p, (s.filter (fun q => q.1 = a)).card ≤ 2 := by
    intro a
    by_cases hne : (s.filter (fun q => q.1 = a)).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      have hsub : s.filter (fun q => q.1 = a) ⊆ {q0, (q0.1, -q0.2)} := by
        intro q hq
        simp only [s, mem_filter, mem_univ, true_and] at hq hq0
        have h1 : q.1 = q0.1 := hq.2.trans hq0.2.symm
        have h2 : q.2 ^ 2 = q0.2 ^ 2 := by
          have e := hq.1
          rw [h1] at e
          linear_combination e - hq0.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
        · simp [Prod.ext_iff, h1, h]
        · simp [Prod.ext_iff, h1, h]
      calc (s.filter (fun q => q.1 = a)).card ≤ ({q0, (q0.1, -q0.2)} : Finset _).card :=
            card_le_card hsub
        _ ≤ 2 := card_le_two
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  calc ∑ a : ZMod p, (s.filter (fun q => q.1 = a)).card ≤ ∑ _a : ZMod p, 2 :=
        sum_le_sum fun a _ => hfib a
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem C_sum : C (0 : ZMod p) + (p - 1) * C (1 : ZMod p) = p ^ 2 := by
  have htot : ∑ c : ZMod p, C c = p ^ 2 := by
    unfold C
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    simp [ZMod.card, sq]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))] at htot
  rw [← htot]
  congr 1
  rw [sum_congr rfl fun c hc => C_eq c (ne_of_mem_erase hc)]
  simp [card_erase_of_mem, ZMod.card]

theorem sphere_ge (j : ZMod p) (hj : j ≠ 0) :
    C (1 : ZMod p) * (p ^ 2 - C (1 : ZMod p)) ≤ (sphere j).card := by
  set T := univ.filter (fun z : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    (z.1.1 ^ 2 + z.1.2 ^ 2) + (z.2.1 ^ 2 + z.2.2 ^ 2) = j)
  have hT : T.card ≤ (sphere j).card := by
    refine card_le_card_of_injOn (fun z => ![z.1.1, z.1.2, z.2.1, z.2.2]) ?_ ?_
    · intro z hz
      simp only [T, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
      simp only [sphere, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← hz]
      ring
    · intro z _ z' _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp at h0 h1 h2 h3
      exact Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3)
  have hfib : ∀ q : ZMod p × ZMod p,
      (T.filter (fun z => z.1 = q)).card = C (j - (q.1 ^ 2 + q.2 ^ 2)) := by
    intro q
    have : T.filter (fun z => z.1 = q) =
        ({q} : Finset _) ×ˢ (univ.filter (fun q' : ZMod p × ZMod p =>
          q'.1 ^ 2 + q'.2 ^ 2 = j - (q.1 ^ 2 + q.2 ^ 2))) := by
      ext z
      simp only [T, mem_filter, mem_univ, true_and, mem_product, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        subst h2
        exact ⟨rfl, by rw [← h1]; ring⟩
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨by rw [h2]; ring, rfl⟩
    rw [this, card_product, card_singleton, one_mul]
    rfl
  have hcount : T.card = ∑ q : ZMod p × ZMod p, C (j - (q.1 ^ 2 + q.2 ^ 2)) := by
    rw [card_eq_sum_card_fiberwise (f := fun z : (ZMod p × ZMod p) × (ZMod p × ZMod p) => z.1)
      (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun q _ => hfib q
  set U := univ.filter (fun q : ZMod p × ZMod p => ¬ (q.1 ^ 2 + q.2 ^ 2 = j))
  have hU0 : C j + U.card = p ^ 2 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p × ZMod p)))
      (fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = j)
    rw [card_univ, Fintype.card_prod, ZMod.card, ← sq] at h
    exact h
  have hU : U.card = p ^ 2 - C (1 : ZMod p) := by
    rw [← C_eq j hj]
    omega
  calc C (1 : ZMod p) * (p ^ 2 - C (1 : ZMod p)) = ∑ q ∈ U, C (1 : ZMod p) := by
        rw [sum_const, hU, smul_eq_mul, mul_comm]
    _ = ∑ q ∈ U, C (j - (q.1 ^ 2 + q.2 ^ 2)) := by
        refine sum_congr rfl fun q hq => ?_
        simp only [U, mem_filter, mem_univ, true_and] at hq
        exact (C_eq _ (sub_ne_zero.mpr (Ne.symm hq))).symm
    _ ≤ ∑ q : ZMod p × ZMod p, C (j - (q.1 ^ 2 + q.2 ^ 2)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = T.card := hcount.symm
    _ ≤ (sphere j).card := hT

theorem sphere_card_ge (hp7 : 7 ≤ p) (j : ZMod p) (hj : j ≠ 0) :
    (p : ℝ) ^ 3 ≤ 2 * ((sphere j).card : ℝ) := by
  have hs := C_sum (p := p)
  have hz := C_zero (p := p)
  have hge := sphere_ge j hj
  set K := C (1 : ZMod p)
  set Z := C (0 : ZMod p)
  have hKle : K ≤ p ^ 2 := by
    have : (p - 1) * K ≤ p ^ 2 := by omega
    have hp1 : 1 ≤ p - 1 := by omega
    nlinarith
  have hsR : (Z : ℝ) + ((p : ℝ) - 1) * K = (p : ℝ) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hs
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
    linarith
  have hzR : (Z : ℝ) ≤ 2 * p := by exact_mod_cast hz
  have hgeR : (K : ℝ) * ((p : ℝ) ^ 2 - K) ≤ (sphere j).card := by
    have := (Nat.cast_le (α := ℝ)).mpr hge
    push_cast [Nat.cast_sub hKle] at this
    linarith
  have hP : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hKlo : (p : ℝ) - 2 ≤ K := by nlinarith
  have hKhi : (K : ℝ) ≤ p + 2 := by nlinarith
  have hprod : 0 ≤ ((K : ℝ) - (p - 2)) * ((p : ℝ) ^ 2 - K - p + 2) := by
    apply mul_nonneg <;> nlinarith
  nlinarith

end Count

theorem main_bound : OMA.R_arxiv_2606_03627_R1.H2 := by
  intro e he
  obtain ⟨p₁, hp₁⟩ := OMA.R_arxiv_2606_03627_R1.exists_two_le_rpow (2 * e) (by linarith)
  refine ⟨max 7 p₁, fun p hp _ hp0 j hj f => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := le_of_max_le_left hp0
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (2 * e) := hp₁ p (le_of_max_le_right hp0)
  have hN := sphere_card_ge hp7 j hj
  set N : ℝ := ((sphere j).card : ℝ)
  set A : ℝ := ∑ y ∈ sphere j, ‖f y‖ ^ 2
  have hP : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hP0 : (0 : ℝ) < p := by linarith
  have hNpos : 0 < N := by nlinarith [pow_pos hP0 3]
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  rw [extension_sq j f]
  change Real.sqrt ((p : ℝ) ^ 4 * A / N ^ 2) ≤ (p : ℝ) ^ (1 / 2 + e) * Real.sqrt (A / N)
  have hsplit : (p : ℝ) ^ 4 * A / N ^ 2 = ((p : ℝ) ^ 4 / N) * (A / N) := by
    field_simp
  rw [hsplit, Real.sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  have hpow : ((p : ℝ) ^ (1 / 2 + e)) ^ 2 = (p : ℝ) * (p : ℝ) ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    rw [show (1 / 2 + e) * ((2 : ℕ) : ℝ) = 1 + 2 * e by push_cast; ring]
    rw [Real.rpow_add hP0, Real.rpow_one]
  rw [hpow, div_le_iff₀ hNpos]
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ (2 * e) := by positivity
  calc (p : ℝ) ^ 4 = p * p ^ 3 := by ring
    _ ≤ p * (2 * N) := by gcongr
    _ ≤ p * ((p : ℝ) ^ (2 * e) * N) := by gcongr
    _ = (p : ℝ) * (p : ℝ) ^ (2 * e) * N := by ring

end SphereL2

theorem OMA.solution : OMA.R_arxiv_2606_03627_R1.H2 := SphereL2.main_bound
