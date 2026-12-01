import OMAStatements.S_mo_283649
import Mathlib

/-!
`⇒`: the coefficient of the trivial path at a vertex `v` is a multiplicative functional `φ_v`;
if `φ_v x = c ≠ 0`, then `z = e_v · (-c⁻¹) · x` has `φ_v z = -1`, so `z + y + z y = 0` is impossible.
Hence `x` is supported on paths of positive length, each of which is an arrow times a path.
`⇐`: elements of the arrow ideal are supported on positive-length paths; for such `z`, every path in
the support of `z^(k+1)` passes through `k + 2` successive vertices of the finite set of endpoints
of the support of `z`, joined by positive-length paths, so acyclicity forces `z^(k+1) = 0` for large
`k`, and `y = ∑ (-1)^(k+1) z^(k+1)` is a quasi-inverse.
-/

open OMA.S_mo_283649

namespace MO283649Proof

variable {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}

theorem length_castStart {u₁ u₂ v : V} (h : u₁ = u₂) (p : Path Arrow u₂ v) :
    (p.castStart h).length = p.length := by
  subst h; rfl

theorem length_comp {u v w : V} (p : Path Arrow u v) (q : Path Arrow v w) :
    (p.comp q).length = p.length + q.length := by
  induction p with
  | nil => simp [Path.comp, Path.length]
  | cons a p ih => simp only [Path.comp, Path.length, ih]; omega

theorem eq_nil_of_length (P : AnyPath Arrow) (h : P.2.2.length = 0) :
    P = ⟨P.1, P.1, Path.nil P.1⟩ := by
  obtain ⟨u, w, p⟩ := P
  cases p with
  | nil => rfl
  | cons a q => simp [Path.length] at h

theorem pathMul_single_of_eq (P Q : AnyPath Arrow) (a b : K) (h : P.2.1 = Q.1) :
    pathMul (Finsupp.single P a) (Finsupp.single Q b) =
      Finsupp.single ⟨P.1, Q.2.1, P.2.2.comp (Q.2.2.castStart h)⟩ (a * b) := by
  unfold pathMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [dif_pos h]
  · simp
  · simp

theorem pathMul_single_of_ne (P Q : AnyPath Arrow) (a b : K) (h : P.2.1 ≠ Q.1) :
    pathMul (Finsupp.single P a) (Finsupp.single Q b) = 0 := by
  unfold pathMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [dif_neg h]
  · simp
  · simp

theorem pathMul_zero_left (g : PathAlg K Arrow) : pathMul 0 g = 0 := by
  unfold pathMul; simp

theorem pathMul_zero_right (f : PathAlg K Arrow) : pathMul f 0 = 0 := by
  unfold pathMul; simp

theorem pathMul_add_left (f₁ f₂ g : PathAlg K Arrow) :
    pathMul (f₁ + f₂) g = pathMul f₁ g + pathMul f₂ g := by
  unfold pathMul
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a₁ a₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro Q _
    split_ifs <;> simp [add_mul]

theorem pathMul_add_right (f g₁ g₂ : PathAlg K Arrow) :
    pathMul f (g₁ + g₂) = pathMul f g₁ + pathMul f g₂ := by
  unfold pathMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro P _
  rw [Finsupp.sum_add_index']
  · intro Q; simp
  · intro Q b₁ b₂
    split_ifs <;> simp [mul_add]

/-- Right multiplication by `f` as an additive map. -/
noncomputable def mulL (f : PathAlg K Arrow) : PathAlg K Arrow →+ PathAlg K Arrow :=
  AddMonoidHom.mk' (pathMul f) (pathMul_add_right f)

theorem pathMul_zsmul_right (f g : PathAlg K Arrow) (n : ℤ) :
    pathMul f (n • g) = n • pathMul f g :=
  map_zsmul (mulL f) n g

theorem mem_support_pathMul {f g : PathAlg K Arrow} {R : AnyPath Arrow}
    (hR : R ∈ (pathMul f g).support) :
    ∃ P ∈ f.support, ∃ Q ∈ g.support, P.2.1 = Q.1 ∧ R.1 = P.1 ∧
      R.2.2.length = P.2.2.length + Q.2.2.length := by
  classical
  unfold pathMul at hR
  obtain ⟨P, hP, hR⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hR)
  obtain ⟨Q, hQ, hR⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hR)
  refine ⟨P, hP, Q, hQ, ?_⟩
  dsimp only at hR
  by_cases h : P.2.1 = Q.1
  · rw [dif_pos h] at hR
    have := Finsupp.support_single_subset hR
    rw [Finset.mem_singleton] at this
    subst this
    exact ⟨h, rfl, by simp only; rw [length_comp, length_castStart]⟩
  · rw [dif_neg h] at hR
    simp at hR

/-- The coefficient of the trivial path at `v`; it is multiplicative. -/
def phi (v : V) (f : PathAlg K Arrow) : K := f ⟨v, v, Path.nil v⟩

theorem phi_add (v : V) (f g : PathAlg K Arrow) : phi v (f + g) = phi v f + phi v g :=
  Finsupp.add_apply f g _

theorem phi_zero (v : V) : phi v (0 : PathAlg K Arrow) = 0 := rfl

theorem phi_single_self (v : V) (a : K) :
    phi v (Finsupp.single (⟨v, v, Path.nil v⟩ : AnyPath Arrow) a) = a := by
  unfold phi; simp

theorem phi_single_ne (v : V) (P : AnyPath Arrow) (a : K) (h : P ≠ ⟨v, v, Path.nil v⟩) :
    phi v (Finsupp.single P a) = 0 := by
  classical
  unfold phi
  rw [Finsupp.single_apply, if_neg h]

theorem phi_mul_single (v : V) (P Q : AnyPath Arrow) (a b : K) :
    phi v (pathMul (Finsupp.single P a) (Finsupp.single Q b)) =
      phi v (Finsupp.single P a) * phi v (Finsupp.single Q b) := by
  by_cases hPQ : P = ⟨v, v, Path.nil v⟩ ∧ Q = ⟨v, v, Path.nil v⟩
  · obtain ⟨rfl, rfl⟩ := hPQ
    rw [pathMul_single_of_eq _ _ _ _ rfl]
    exact (phi_single_self v (a * b)).trans (by rw [phi_single_self, phi_single_self])
  · have hR : phi v (Finsupp.single P a) * phi v (Finsupp.single Q b) = 0 := by
      by_cases hP : P = ⟨v, v, Path.nil v⟩
      · have hQ : Q ≠ ⟨v, v, Path.nil v⟩ := fun hQ => hPQ ⟨hP, hQ⟩
        rw [phi_single_ne v Q b hQ, mul_zero]
      · rw [phi_single_ne v P a hP, zero_mul]
    rw [hR]
    by_cases h : P.2.1 = Q.1
    · rw [pathMul_single_of_eq _ _ _ _ h]
      apply phi_single_ne
      intro hE
      have h1 := congrArg Sigma.fst hE
      have h2 := congrArg (fun R : AnyPath Arrow => R.2.2.length) hE
      simp only [length_comp, length_castStart, Path.length] at h1 h2
      have hP0 := eq_nil_of_length P (by omega)
      have hQ0 := eq_nil_of_length Q (by omega)
      apply hPQ
      constructor
      · rw [hP0, h1]
      · rw [hQ0]
        have : Q.1 = v := by
          rw [← h, hP0]; simp only; exact h1
        rw [this]
    · rw [pathMul_single_of_ne _ _ _ _ h]; rfl

theorem phi_pathMul (v : V) (f g : PathAlg K Arrow) :
    phi v (pathMul f g) = phi v f * phi v g := by
  induction f using Finsupp.induction_linear with
  | zero => rw [pathMul_zero_left, phi_zero, zero_mul]
  | add f₁ f₂ h₁ h₂ => rw [pathMul_add_left, phi_add, h₁, h₂, phi_add, add_mul]
  | single P a =>
    induction g using Finsupp.induction_linear with
    | zero => rw [pathMul_zero_right, phi_zero, mul_zero]
    | add g₁ g₂ h₁ h₂ => rw [pathMul_add_right, phi_add, h₁, h₂, phi_add, mul_add]
    | single Q b => exact phi_mul_single v P Q a b

theorem phi_eq_zero {x : PathAlg K Arrow} (hx : InJacobsonRadical x) (v : V) : phi v x = 0 := by
  by_contra hc
  obtain ⟨y, hy⟩ := hx 0 (Finsupp.single ⟨v, v, Path.nil v⟩ (-(phi v x)⁻¹))
  have hz : phi v ((0 : ℤ) • x + pathMul (Finsupp.single ⟨v, v, Path.nil v⟩ (-(phi v x)⁻¹)) x)
      = -1 := by
    rw [zero_smul, zero_add, phi_pathMul, phi_single_self, neg_mul, inv_mul_cancel₀ hc]
  have := congrArg (phi v) hy
  rw [phi_add, phi_add, phi_pathMul, hz, phi_zero] at this
  have h2 : (1 : K) = 0 := by linear_combination -this
  exact one_ne_zero h2

theorem arrowIdeal_of_phi (x : PathAlg K Arrow) (h : ∀ v, phi v x = 0) : InArrowIdeal x := by
  rw [← Finsupp.sum_single x]
  unfold Finsupp.sum
  refine Finset.sum_induction _ InArrowIdeal (fun a b ha hb => InArrowIdeal.add ha hb)
    InArrowIdeal.zero ?_
  intro P hP
  have hx : x P ≠ 0 := Finsupp.mem_support_iff.1 hP
  obtain ⟨u, w, p⟩ := P
  cases p with
  | nil => exact absurd (h u) hx
  | @cons _ w' _ a q =>
    have e : Finsupp.single (⟨u, w, Path.cons a q⟩ : AnyPath Arrow) (x ⟨u, w, Path.cons a q⟩) =
        pathMul (Finsupp.single (⟨u, w', Path.cons a (Path.nil w')⟩ : AnyPath Arrow) 1)
          (Finsupp.single ⟨w', w, q⟩ (x ⟨u, w, Path.cons a q⟩)) := by
      rw [pathMul_single_of_eq _ _ _ _ rfl, one_mul]; rfl
    rw [e]
    exact InArrowIdeal.mul_right _ (InArrowIdeal.of_arrow a)

/-- Every path in the support has positive length. -/
def Pos (f : PathAlg K Arrow) : Prop := ∀ P ∈ f.support, 0 < P.2.2.length

theorem pos_of_arrowIdeal {x : PathAlg K Arrow} (h : InArrowIdeal x) : Pos x := by
  classical
  induction h with
  | of_arrow a =>
    intro P hP
    have := Finsupp.support_single_subset hP
    rw [Finset.mem_singleton] at this
    subst this
    simp [Path.length]
  | zero => intro P hP; simp at hP
  | add _ _ ih1 ih2 =>
    intro P hP
    rcases Finset.mem_union.1 (Finsupp.support_add hP) with h | h
    · exact ih1 P h
    · exact ih2 P h
  | neg _ ih => intro P hP; rw [Finsupp.support_neg] at hP; exact ih P hP
  | mul_left r _ ih =>
    intro P hP
    obtain ⟨A, -, B, hB, -, -, hl⟩ := mem_support_pathMul hP
    have := ih B hB; omega
  | mul_right r _ ih =>
    intro P hP
    obtain ⟨A, hA, B, -, -, -, hl⟩ := mem_support_pathMul hP
    have := ih A hA; omega

theorem pos_add {f g : PathAlg K Arrow} (hf : Pos f) (hg : Pos g) : Pos (f + g) := by
  classical
  intro P hP
  rcases Finset.mem_union.1 (Finsupp.support_add hP) with h | h
  · exact hf P h
  · exact hg P h

theorem pos_zsmul {f : PathAlg K Arrow} (n : ℤ) (hf : Pos f) : Pos (n • f) :=
  fun P hP => hf P (Finsupp.support_smul hP)

theorem pos_pathMul {f g : PathAlg K Arrow} (hg : Pos g) : Pos (pathMul f g) := by
  intro P hP
  obtain ⟨A, -, B, hB, -, -, hl⟩ := mem_support_pathMul hP
  have := hg B hB; omega

/-- `pw z k = z^(k+1)`. -/
noncomputable def pw (z : PathAlg K Arrow) : ℕ → PathAlg K Arrow
  | 0 => z
  | k + 1 => pathMul z (pw z k)

/-- The candidate quasi-inverse `∑_{k<N} (-1)^(k+1) z^(k+1)`. -/
noncomputable def qinv (z : PathAlg K Arrow) (N : ℕ) : PathAlg K Arrow :=
  ∑ k ∈ Finset.range N, ((-1 : ℤ) ^ (k + 1)) • pw z k

theorem telescope (z : PathAlg K Arrow) (N : ℕ) :
    z + qinv z N + pathMul z (qinv z N) = ((-1 : ℤ) ^ N) • pw z N := by
  induction N with
  | zero => simp [qinv, pathMul_zero_right, pw]
  | succ N ih =>
    have e1 : qinv z (N + 1) = qinv z N + ((-1 : ℤ) ^ (N + 1)) • pw z N := by
      unfold qinv; rw [Finset.sum_range_succ]
    rw [e1, pathMul_add_right, pathMul_zsmul_right]
    have e2 : pathMul z (pw z N) = pw z (N + 1) := rfl
    rw [e2]
    rw [show z + (qinv z N + ((-1 : ℤ) ^ (N + 1)) • pw z N) +
        (pathMul z (qinv z N) + ((-1 : ℤ) ^ (N + 1)) • pw z (N + 1)) =
        (z + qinv z N + pathMul z (qinv z N)) + ((-1 : ℤ) ^ (N + 1)) • pw z N +
          ((-1 : ℤ) ^ (N + 1)) • pw z (N + 1) by abel, ih]
    rw [pow_succ, mul_neg_one, neg_smul]
    abel

/-- A path of positive length from `u` to `v`. -/
def Reach (Arrow : V → V → Type) (u v : V) : Prop := ∃ p : Path Arrow u v, 0 < p.length

theorem reach_trans {u v w : V} (h1 : Reach Arrow u v) (h2 : Reach Arrow v w) :
    Reach Arrow u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.comp q, by rw [length_comp]; omega⟩

theorem chain_pw (z : PathAlg K Arrow) (hz : Pos z) (W : Finset V)
    (hW : ∀ P ∈ z.support, P.1 ∈ W ∧ P.2.1 ∈ W) :
    ∀ k, ∀ R ∈ (pw z k).support, ∃ l : List V, l.length = k + 2 ∧ l.head? = some R.1 ∧
      (∀ x ∈ l, x ∈ W) ∧ l.IsChain (Reach Arrow) := by
  intro k
  induction k with
  | zero =>
    intro R hR
    change R ∈ z.support at hR
    refine ⟨[R.1, R.2.1], rfl, rfl, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [(hW R hR).1, (hW R hR).2]
    · rw [List.isChain_pair]
      exact ⟨R.2.2, hz R hR⟩
  | succ k ih =>
    intro R hR
    change R ∈ (pathMul z (pw z k)).support at hR
    obtain ⟨P, hP, Q, hQ, hPQ, hR1, -⟩ := mem_support_pathMul hR
    obtain ⟨l, hl, hh, hW', hc⟩ := ih Q hQ
    refine ⟨P.1 :: l, by simp [hl], by simp [hR1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [(hW P hP).1, hW' x hx]
    · rw [List.isChain_cons]
      refine ⟨?_, hc⟩
      intro y hy
      rw [hh, Option.mem_some_iff] at hy
      subst hy
      rw [← hPQ]
      exact ⟨P.2.2, hz P hP⟩

theorem pw_eventually_zero (hA : Acyclic Arrow) (z : PathAlg K Arrow) (hz : Pos z) :
    ∃ N, pw z N = 0 := by
  classical
  let W : Finset V := z.support.image Sigma.fst ∪ z.support.image (fun P => P.2.1)
  have hW : ∀ P ∈ z.support, P.1 ∈ W ∧ P.2.1 ∈ W := fun P hP =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP),
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun P : AnyPath Arrow => P.2.1) hP)⟩
  refine ⟨W.card, ?_⟩
  ext R
  by_contra hne
  have hR : R ∈ (pw z W.card).support := Finsupp.mem_support_iff.2 hne
  obtain ⟨l, hl, -, hlW, hc⟩ := chain_pw z hz W hW _ R hR
  letI : Trans (Reach Arrow) (Reach Arrow) (Reach Arrow) := ⟨reach_trans⟩
  have hpw : l.Pairwise (Reach Arrow) := List.isChain_iff_pairwise.1 hc
  have hnd : ¬ l.Nodup := by
    intro hnd
    have h1 := List.toFinset_card_of_nodup hnd
    have hsub : l.toFinset ⊆ W := fun x hx => hlW x (List.mem_toFinset.1 hx)
    have h2 := Finset.card_le_card hsub
    omega
  apply hnd
  refine hpw.imp ?_
  intro a b hab heq
  subst heq
  obtain ⟨p, hp⟩ := hab
  have := hA a p
  omega

end MO283649Proof

open MO283649Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283649.main := by
  intro K _ V Arrow hA x
  constructor
  · intro hx
    exact arrowIdeal_of_phi x (phi_eq_zero hx)
  · intro hx n r
    have hz : Pos (n • x + pathMul r x) :=
      pos_add (pos_zsmul n (pos_of_arrowIdeal hx)) (pos_pathMul (pos_of_arrowIdeal hx))
    obtain ⟨N, hN⟩ := pw_eventually_zero hA _ hz
    refine ⟨qinv (n • x + pathMul r x) N, ?_⟩
    have := telescope (n • x + pathMul r x) N
    rw [hN, smul_zero] at this
    exact this
