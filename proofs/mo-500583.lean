import OMAStatements.S_mo_500583

namespace OMA.X_mo_500583
open Polynomial OMA.S_mo_500583

variable {F : Type} [Field F] {n : ℕ}

theorem conj_charpoly {a x : Matrix (Fin n) (Fin n) F} (h : x ∈ conjClass a) :
    x.charpoly = a.charpoly := by
  obtain ⟨P, rfl⟩ := h
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj P a

theorem conj_trace {a x : Matrix (Fin n) (Fin n) F} (h : x ∈ conjClass a) :
    x.trace = a.trace := by
  obtain ⟨P, rfl⟩ := h
  exact Matrix.trace_units_conj P a

theorem self_mem (a : Matrix (Fin n) (Fin n) F) : a ∈ conjClass a :=
  ⟨1, by simp⟩

theorem no_root (hn : 2 ≤ n) {x : Matrix (Fin n) (Fin n) F} (hx : Irreducible x.charpoly)
    (r : F) : x.charpoly.eval r ≠ 0 := by
  intro h
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hx (show IsRoot _ r from h)
  have h2 := Matrix.charpoly_natDegree_eq_dim x
  have h3 : x.charpoly.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
  rw [h3, Fintype.card_fin] at h2
  omega

theorem scalar_zero (hn : 2 ≤ n) (x0 y0 : Matrix (Fin n) (Fin n) F)
    (hx0 : Irreducible x0.charpoly) (lam : F) (g : F[X])
    (hy0 : y0.charpoly = (X - C lam) * g) (c : F) :
    N x0 y0 (Matrix.scalar (Fin n) c) = 0 := by
  unfold N
  convert Set.ncard_empty (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hy, hxy⟩
  have hyc := conj_charpoly hy
  have hxc := conj_charpoly hx
  have e1 : y.charpoly.eval lam = 0 := by rw [hyc, hy0]; simp
  rw [Matrix.eval_charpoly] at e1
  apply no_root hn hx0 (c - lam)
  rw [← hxc, Matrix.eval_charpoly]
  have : Matrix.scalar (Fin n) (c - lam) - x = -(Matrix.scalar (Fin n) lam - y) := by
    have hx' : x = Matrix.scalar (Fin n) c - y := by rw [← hxy]; abel
    rw [hx', map_sub]; abel
  rw [this, Matrix.det_neg, e1, mul_zero]


theorem fiber_eq [Fintype F] [DecidableEq F] (hn : 1 ≤ n) (t : F) :
    (Finset.univ.filter (fun z : Matrix (Fin n) (Fin n) F => z.trace = t)).card =
    (Finset.univ.filter (fun z : Matrix (Fin n) (Fin n) F => z.trace = 0)).card := by
  set i0 : Fin n := ⟨0, hn⟩
  symm
  apply Finset.card_nbij' (fun z => z + Matrix.single i0 i0 t) (fun z => z - Matrix.single i0 i0 t)
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rw [Matrix.trace_add, hz, Matrix.trace_single_eq_same, zero_add]
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rw [Matrix.trace_sub, hz, Matrix.trace_single_eq_same, sub_self]
  · intro z _
    simp
  · intro z _
    simp

theorem card_fiber [Fintype F] [DecidableEq F] (hn : 1 ≤ n) (t : F) :
    (Finset.univ.filter (fun z : Matrix (Fin n) (Fin n) F => z.trace = t)).card =
    Fintype.card F ^ (n ^ 2 - 1) := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Matrix (Fin n) (Fin n) F)))
    (t := (Finset.univ : Finset F)) (f := Matrix.trace) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simp only [fiber_eq hn, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hc : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
    rw [Fintype.card_congr (Matrix.of (m := Fin n) (n := Fin n) (α := F)).symm,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]
  rw [hc] at hsum
  rw [fiber_eq hn]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hn2 : n ^ 2 = (n ^ 2 - 1) + 1 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  rw [hn2, pow_succ, mul_comm] at hsum
  exact (Nat.eq_of_mul_eq_mul_left hq hsum).symm


theorem final_thm :
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 2 ≤ n → (n : F) ≠ 0 →
    ∀ (x0 y0 : Matrix (Fin n) (Fin n) F), Irreducible x0.charpoly →
    ∀ (lam : F) (g : F[X]), y0.charpoly = (X - C lam) * g → Irreducible g → g.eval lam ≠ 0 →
    ∃ z1 z2 : Matrix (Fin n) (Fin n) F,
      z1.trace = x0.trace + y0.trace ∧ z2.trace = x0.trace + y0.trace ∧
      N x0 y0 z1 = 0 ∧ 1 ≤ N x0 y0 z2 ∧
      (conjClass x0).ncard * (conjClass y0).ncard ≤ Fintype.card F ^ (n ^ 2 - 1) * N x0 y0 z2 := by
  intro F _ _ n hn hchar x0 y0 hx0 lam g hy0 _ _
  classical
  set T := x0.trace + y0.trace with hT
  let P : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :=
    Finset.univ.filter (fun p => p.1 ∈ conjClass x0 ∧ p.2 ∈ conjClass y0)
  let S : Finset (Matrix (Fin n) (Fin n) F) := Finset.univ.filter (fun z => z.trace = T)
  have hN : ∀ z, N x0 y0 z = (P.filter (fun p => p.1 + p.2 = z)).card := by
    intro z
    unfold N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [P, and_assoc]
  have hP : P.card = (conjClass x0).ncard * (conjClass y0).ncard := by
    have e : P = (Finset.univ.filter (· ∈ conjClass x0)) ×ˢ (Finset.univ.filter (· ∈ conjClass y0)) := by
      ext p
      simp [P]
    rw [e, Finset.card_product, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset (Finset.univ.filter _)]
    congr 2 <;> ext <;> simp
  have hsum : P.card = ∑ z ∈ S, (P.filter (fun p => p.1 + p.2 = z)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S]
    rw [Matrix.trace_add, conj_trace hp.1, conj_trace hp.2]
  have hS : S.card = Fintype.card F ^ (n ^ 2 - 1) := card_fiber (by omega) T
  obtain ⟨z2, hz2S, hz2⟩ : ∃ z ∈ S, P.card ≤ S.card * (P.filter (fun p => p.1 + p.2 = z)).card := by
    by_contra hcon
    push Not at hcon
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hS]
      exact Nat.pow_pos Fintype.card_pos
    have hlt := Finset.sum_lt_sum_of_nonempty hSne hcon
    rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 ⟨(x0, y0), by simp [P, self_mem]⟩
  refine ⟨Matrix.scalar (Fin n) (T / n), z2, ?_, ?_, scalar_zero hn x0 y0 hx0 lam g hy0 _, ?_, ?_⟩
  · rw [Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hchar]
  · simpa [S] using hz2S
  · rw [hN]
    rcases Nat.eq_zero_or_pos (P.filter (fun p => p.1 + p.2 = z2)).card with h0 | h0
    · rw [h0, mul_zero] at hz2
      omega
    · exact h0
  · rw [hN, ← hP, ← hS]
    exact hz2

end OMA.X_mo_500583

theorem OMA.solution : type_of% @OMA.S_mo_500583.main := OMA.X_mo_500583.final_thm
