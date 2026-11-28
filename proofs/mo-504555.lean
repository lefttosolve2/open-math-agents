import OMAStatements.S_mo_504555

open Polynomial Matrix Finset Set

namespace OMA.P_mo_504555

open OMA.S_mo_504555

private noncomputable def antiPoly (k : ℕ) : ℝ[X] :=
  C (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) * (Polynomial.bernoulli (k + 2)).map (algebraMap ℚ ℝ)

private lemma derivative_antiPoly (k : ℕ) :
    Polynomial.derivative (antiPoly k) = momentPoly k := by
  unfold antiPoly momentPoly
  rw [derivative_C_mul, derivative_map, Polynomial.derivative_bernoulli_add_one (k + 1)]
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one]
  rw [← mul_assoc]
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hC : C (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) * ((↑(k + 1) : ℝ[X]) + 1) = C ((k + 1 : ℝ)⁻¹) := by
    have hadd : ((↑(k + 1) : ℝ[X]) + 1) = C ((k + 2 : ℝ)) := by
      simp only [map_add, map_natCast, map_ofNat]
      push_cast; ring
    rw [hadd, ← map_mul]
    congr 1
    field_simp
  rw [hC]

private lemma bernoulli_map_eval_add_one (n : ℕ) (x : ℝ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval (x + 1) =
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x + (n : ℝ) * x ^ (n - 1) := by
  have hcomp := Polynomial.bernoulli_comp_one_add_X n
  have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℝ)) hcomp
  rw [nsmul_eq_mul] at hmap
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X] at hmap
  have hev := congr_arg (Polynomial.eval x) hmap
  simp only [eval_comp, eval_add, eval_one, eval_X, eval_mul, eval_pow, eval_natCast,
    nsmul_eq_mul] at hev
  rw [add_comm] at hev
  exact hev

private lemma momentPoly_eval_add_one (k : ℕ) (x : ℝ) :
    (momentPoly k).eval (x + 1) - (momentPoly k).eval x = x ^ k := by
  unfold momentPoly
  simp only [eval_mul, eval_C]
  rw [bernoulli_map_eval_add_one (k + 1) x]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma antiPoly_eval_one (k : ℕ) : (antiPoly k).eval 1 = (antiPoly k).eval 0 := by
  unfold antiPoly
  simp only [eval_mul, eval_C]
  have h := bernoulli_map_eval_add_one (k + 2) 0
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub, zero_add, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero] at h
  rw [h]

private lemma natDegree_bernoulli_le (n : ℕ) : (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [Polynomial.bernoulli_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private lemma natDegree_momentPoly_le (k : ℕ) : (momentPoly k).natDegree ≤ k + 1 := by
  unfold momentPoly
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_map_le.trans (natDegree_bernoulli_le (k + 1)))

private lemma hankel_isHermitian (d m : ℕ) : (hankel d m).IsHermitian := by
  ext i j
  simp [hankel, add_comm]

end OMA.P_mo_504555

open OMA.P_mo_504555 OMA.S_mo_504555 in
theorem OMA.solution : type_of% @OMA.S_mo_504555.main := by
  intro d m hdm
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hankel_isHermitian d m, ?_⟩
  intro c hc
  set P : ℝ[X] := ∑ i : Fin (d + 1), C (c i) * X ^ (i.val)
  set Q : ℝ[X] := P ^ 2
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hc
    ext i
    have hcoeff : P.coeff i.val = 0 := by rw [h0, coeff_zero]
    rw [finsetSum_coeff] at hcoeff
    have hsum : (∑ j : Fin (d + 1), (C (c j) * X ^ j.val).coeff i.val) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hcoeff
    exact hcoeff
  have hQ_ne : Q ≠ 0 := pow_ne_zero 2 hP_ne
  have hP_deg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ i.isLt)
  have hQ_deg : Q.natDegree ≤ 2 * d := by
    calc
      (P ^ 2).natDegree ≤ 2 * P.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 hP_deg
  have hQ_nonneg : ∀ x : ℝ, 0 ≤ Q.eval x := by
    intro x; simp [Q, sq_nonneg]
  set F : ℝ[X] := ∑ k ∈ Finset.range (2 * d + 1), C (Q.coeff k) * momentPoly k
  set H : ℝ[X] := ∑ k ∈ Finset.range (2 * d + 1), C (Q.coeff k) * antiPoly k
  have hF_deg : F.natDegree ≤ 2 * d + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_momentPoly_le k).trans (by omega))
  have hH_deriv : Polynomial.derivative H = F := by
    simp only [H, F, derivative_sum, derivative_C_mul, derivative_antiPoly]
  have hH_01 : H.eval 1 = H.eval 0 := by
    simp only [H, eval_finsetSum, eval_mul, eval_C, antiPoly_eval_one]
  have hF_diff : ∀ x : ℝ, F.eval (x + 1) - F.eval x = Q.eval x := by
    intro x
    have h1 : F.eval (x + 1) - F.eval x =
        ∑ k ∈ Finset.range (2 * d + 1), Q.coeff k * ((momentPoly k).eval (x + 1) - (momentPoly k).eval x) := by
      simp only [F, eval_finsetSum, eval_mul, eval_C, ← Finset.sum_sub_distrib, mul_sub]
    rw [h1]
    simp_rw [momentPoly_eval_add_one]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
  have hquad : star c ⬝ᵥ (hankel d m *ᵥ c) = F.eval (m : ℝ) := by
    have hQ_eq : Q = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), C (c i * c j) * X ^ (i.val + j.val) := by
      dsimp only [Q, P]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_add]; ring
    have hcoeffQ : ∀ k : ℕ, Q.coeff k =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if i.val + j.val = k then c i * c j else 0 := by
      intro k
      rw [hQ_eq, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : i.val + j.val = k
      · simp [h]
      · simp [h, Ne.symm h]
    have hFm : F.eval (m : ℝ) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i * c j * (momentPoly (i.val + j.val)).eval (m : ℝ) := by
      simp only [F, eval_finsetSum, eval_mul, eval_C, hcoeffQ]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : i.val + j.val ∈ Finset.range (2 * d + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (i.val + j.val)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd hij h
    rw [hFm]
    simp only [dotProduct, Matrix.mulVec, hankel, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hF_nat_le : ∀ r : ℕ, r ≤ m → F.eval (r : ℝ) ≤ 0 := by
    intro r hr
    suffices hmono : ∀ k : ℕ, F.eval (r : ℝ) ≤ F.eval ((r + k : ℕ) : ℝ) by
      have hm_eq : r + (m - r) = m := Nat.add_sub_of_le hr
      have h1 := hmono (m - r)
      rw [hm_eq] at h1
      linarith
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hF_diff ((r + k : ℕ) : ℝ)
      have hnn := hQ_nonneg ((r + k : ℕ) : ℝ)
      have hcast : ((r + (k + 1) : ℕ) : ℝ) = ((r + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hc0_exists : ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < F.eval c₀ := by
    by_contra hall
    have hnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, F.eval x ≤ 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simpa using hF_nat_le 0 (Nat.zero_le m)
      · by_cases hx1 : x = 1
        · subst hx1
          have h1le : 1 ≤ m := by omega
          simpa using hF_nat_le 1 h1le
        · have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
          by_contra hpos
          push Not at hpos
          exact hall ⟨x, hxoo, hpos⟩
    have hanti : AntitoneOn (fun x => H.eval x) (Set.Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact H.continuous.continuousOn
      · exact H.differentiable.differentiableOn
      · intro x hx
        rw [interior_Icc] at hx
        rw [Polynomial.deriv, hH_deriv]
        exact hnonpos x (Set.Ioo_subset_Icc_self hx)
    have hH_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, H.eval x = H.eval 0 := by
      intro x hx
      have h1 : H.eval x ≤ H.eval 0 := hanti (left_mem_Icc.mpr zero_le_one) hx hx.1
      have h2 : H.eval 1 ≤ H.eval x := hanti hx (right_mem_Icc.mpr zero_le_one) hx.2
      linarith [hH_01]
    have hH_eq_C : H = C (H.eval 0) := by
      by_contra hne
      have hsub_ne : H - C (H.eval 0) ≠ 0 := sub_ne_zero.mpr hne
      have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
      have hsub_sub : Set.Icc (0 : ℝ) 1 ⊆ (H - C (H.eval 0)).roots.toFinset := by
        intro x hx
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def,
          eval_sub, eval_C, hH_const x hx, sub_self]
      exact hinf ((H - C (H.eval 0)).roots.toFinset.finite_toSet.subset hsub_sub)
    have hF_zero : F = 0 := by
      rw [← hH_deriv, hH_eq_C, derivative_C]
    have hQ_zero : Q = 0 := by
      apply Polynomial.funext
      intro x
      have := hF_diff x
      rw [hF_zero, eval_zero, eval_zero, sub_self] at this
      simpa using this.symm
    exact hQ_ne hQ_zero
  obtain ⟨c₀, hc₀_mem, hc₀_pos⟩ := hc0_exists
  have hF_shift_ge : ∀ r : ℕ, F.eval c₀ ≤ F.eval (c₀ + (r : ℝ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep := hF_diff (c₀ + (r : ℝ))
      have hnn := hQ_nonneg (c₀ + (r : ℝ))
      have hcast : c₀ + ((r + 1 : ℕ) : ℝ) = (c₀ + (r : ℝ)) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  set ε : ℝ := F.eval c₀ / 2
  have hε_pos : 0 < ε := by positivity
  set G : ℝ[X] := F - C ε
  have hG_ne : G ≠ 0 := by
    intro h0
    have h1 := congr_arg (Polynomial.eval c₀) h0
    simp only [G, eval_sub, eval_C, eval_zero] at h1
    dsimp only [ε] at h1
    linarith
  have hG_deg : G.natDegree ≤ 2 * d + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [hF_deg]
  have hG_neg : ∀ r : ℕ, r ≤ m → G.eval (r : ℝ) < 0 := by
    intro r hr
    simp only [G, eval_sub, eval_C]
    linarith [hF_nat_le r hr]
  have hG_pos : ∀ r : ℕ, 0 < G.eval (c₀ + (r : ℝ)) := by
    intro r
    simp only [G, eval_sub, eval_C]
    dsimp only [ε]
    linarith [hF_shift_ge r]
  have hroot_left : ∀ r : Fin m, ∃ x ∈ Set.Ioo (r.val : ℝ) (c₀ + (r.val : ℝ)), G.eval x = 0 := by
    intro r
    have hlt : (r.val : ℝ) < c₀ + (r.val : ℝ) := by linarith [hc₀_mem.1]
    have hmem : (0 : ℝ) ∈ Set.Ioo (G.eval (r.val : ℝ)) (G.eval (c₀ + (r.val : ℝ))) :=
      ⟨hG_neg r.val (Nat.le_of_lt r.isLt), hG_pos r.val⟩
    exact intermediate_value_Ioo hlt.le G.continuous.continuousOn hmem
  have hroot_right : ∀ r : Fin m, ∃ x ∈ Set.Ioo (c₀ + (r.val : ℝ)) ((r.val + 1 : ℕ) : ℝ), G.eval x = 0 := by
    intro r
    have hlt : c₀ + (r.val : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by push_cast; linarith [hc₀_mem.2]
    have hmem : (0 : ℝ) ∈ Set.Ioo (G.eval ((r.val + 1 : ℕ) : ℝ)) (G.eval (c₀ + (r.val : ℝ))) :=
      ⟨hG_neg (r.val + 1) (Nat.succ_le_of_lt r.isLt), hG_pos r.val⟩
    exact intermediate_value_Ioo' hlt.le G.continuous.continuousOn hmem
  choose a ha_mem ha_root using hroot_left
  choose b hb_mem hb_root using hroot_right
  let φ : Fin m ⊕ Fin m → ℝ := Sum.elim a b
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    cases x with
    | inl r₁ =>
      cases y with
      | inl r₂ =>
        congr 1
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := (ha_mem r₁).2
          have h2 := (ha_mem r₂).1
          have h3 : (r₁.val : ℝ) + 1 ≤ (r₂.val : ℝ) := by exact_mod_cast hlt
          dsimp [φ] at hxy; linarith [hc₀_mem.2]
        · have h1 := (ha_mem r₂).2
          have h2 := (ha_mem r₁).1
          have h3 : (r₂.val : ℝ) + 1 ≤ (r₁.val : ℝ) := by exact_mod_cast hgt
          dsimp [φ] at hxy; linarith [hc₀_mem.2]
      | inr r₂ =>
        exfalso
        dsimp [φ] at hxy
        rcases le_or_gt r₁.val r₂.val with hle | hgt
        · have h1 := (ha_mem r₁).2
          have h2 := (hb_mem r₂).1
          have h3 : (r₁.val : ℝ) ≤ (r₂.val : ℝ) := by exact_mod_cast hle
          linarith
        · have h1 := (hb_mem r₂).2
          have h2 := (ha_mem r₁).1
          have h3 : ((r₂.val + 1 : ℕ) : ℝ) ≤ (r₁.val : ℝ) := by exact_mod_cast hgt
          linarith
    | inr r₁ =>
      cases y with
      | inl r₂ =>
        exfalso
        dsimp [φ] at hxy
        rcases le_or_gt r₂.val r₁.val with hle | hgt
        · have h1 := (ha_mem r₂).2
          have h2 := (hb_mem r₁).1
          have h3 : (r₂.val : ℝ) ≤ (r₁.val : ℝ) := by exact_mod_cast hle
          linarith
        · have h1 := (hb_mem r₁).2
          have h2 := (ha_mem r₂).1
          have h3 : ((r₁.val + 1 : ℕ) : ℝ) ≤ (r₂.val : ℝ) := by exact_mod_cast hgt
          linarith
      | inr r₂ =>
        congr 1
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := (hb_mem r₁).2
          have h2 := (hb_mem r₂).1
          have h3 : ((r₁.val + 1 : ℕ) : ℝ) ≤ (r₂.val : ℝ) := by exact_mod_cast hlt
          dsimp [φ] at hxy; linarith [hc₀_mem.1]
        · have h1 := (hb_mem r₂).2
          have h2 := (hb_mem r₁).1
          have h3 : ((r₂.val + 1 : ℕ) : ℝ) ≤ (r₁.val : ℝ) := by exact_mod_cast hgt
          dsimp [φ] at hxy; linarith [hc₀_mem.1]
  have hφ_mem : ∀ x : Fin m ⊕ Fin m, φ x ∈ G.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, mem_roots hG_ne, IsRoot.def]
    cases x with
    | inl r => exact ha_root r
    | inr r => exact hb_root r
  have hcard : 2 * m ≤ G.natDegree := by
    have h1 : (Finset.univ.image φ).card = Fintype.card (Fin m ⊕ Fin m) := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    have h2 : Finset.univ.image φ ⊆ G.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact hφ_mem x
    have h3 : Fintype.card (Fin m ⊕ Fin m) ≤ G.roots.toFinset.card := by
      rw [← h1]; exact Finset.card_le_card h2
    have h4 : G.roots.toFinset.card ≤ G.roots.card := Multiset.toFinset_card_le G.roots
    have h5 : G.roots.card ≤ G.natDegree := Polynomial.card_roots' G
    simp only [Fintype.card_sum, Fintype.card_fin] at h3
    omega
  omega
