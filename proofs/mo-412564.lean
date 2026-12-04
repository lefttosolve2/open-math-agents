import OMAStatements.S_mo_412564

namespace OMA.S_mo_412564

open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {n d m : ℕ}

private theorem selectLargest_spec {E : Type} (f : E → ℝ) (xs : List E) :
    match selectLargest f xs with
    | none => xs = []
    | some x => x ∈ xs ∧ ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : selectLargest f xs with
    | none =>
      rw [h] at ih
      subst xs
      simp [selectLargest]
    | some b =>
      rw [h] at ih
      simp only [selectLargest, h]
      split
      · rename_i hab
        exact ⟨by simp, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact (ih.2 z hz).trans hab⟩
      · rename_i hab
        exact ⟨List.mem_cons_of_mem a ih.1, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_of_lt (lt_of_not_ge hab)
          · exact ih.2 z hz⟩

private theorem inner_add_left (B C E : Residual d m) :
    inner (B + C) E = inner B E + inner C E := by
  simp [inner, add_mul, Finset.sum_add_distrib]

private theorem inner_add_right (B C E : Residual d m) :
    inner B (C + E) = inner B C + inner B E := by
  simp [inner, mul_add, Finset.sum_add_distrib]

private theorem inner_smul_left (c : ℝ) (B C : Residual d m) :
    inner (c • B) C = c * inner B C := by
  simp [inner, mul_assoc, Finset.mul_sum]

private theorem inner_smul_right (c : ℝ) (B C : Residual d m) :
    inner B (c • C) = c * inner B C := by
  simp [inner, mul_left_comm, Finset.mul_sum]

private theorem inner_symm (B C : Residual d m) : inner B C = inner C B := by
  simp [inner, mul_comm]

private theorem inner_sum_left {ι : Type} (s : Finset ι) (B : ι → Residual d m)
    (C : Residual d m) : inner (∑ i ∈ s, B i) C = ∑ i ∈ s, inner (B i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert a s ha ih => simp [sum_insert ha, inner_add_left, ih]

private theorem inner_sum_right {ι : Type} (s : Finset ι) (C : Residual d m)
    (B : ι → Residual d m) : inner C (∑ i ∈ s, B i) = ∑ i ∈ s, inner C (B i) := by
  rw [inner_symm, inner_sum_left]
  exact sum_congr rfl fun _ _ => inner_symm _ _

private theorem coordinate_inner (A : Input n d m) (i j : Fin n)
    (P Q : Rotation d) :
    inner (P * block A i) (Q * block A j) =
      ∑ r, ∑ a, ∑ b, (P r a * Q r b) * rowInner A i j a b := by
  unfold inner
  congr 1
  funext r
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [rowInner, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [block]
  ring

private theorem preserves_square (A : Input n d m) (i : Fin n) (P : Rotation d)
    (hP : Orthogonal P) :
    inner (P * block A i) (P * block A i) = inner (block A i) (block A i) := by
  rw [coordinate_inner, Finset.sum_comm]
  unfold Orthogonal at hP
  trans ∑ a, ∑ b, ((P.transpose * P) a b) * rowInner A i i a b
  · apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    simp [Matrix.mul_apply, Finset.sum_mul]
  · rw [hP]
    simp [Matrix.one_apply, rowInner, inner, block]

private theorem entries_le_one (P : Rotation d) (hP : Orthogonal P)
    (r a : Fin d) : |P r a| ≤ 1 := by
  have hs := congrFun (congrFun hP a) a
  change (∑ k, P k a * P k a) = (1 : Rotation d) a a at hs
  have hle : P r a * P r a ≤ ∑ k, P k a * P k a :=
    single_le_sum (fun k _ => mul_self_nonneg (P k a)) (mem_univ r)
  rw [hs] at hle
  have hc : (P r a)^2 ≤ (1 : ℝ)^2 := by simpa [pow_two] using hle
  simpa using (sq_le_sq.mp hc)

private theorem sign_square (x : ℝ) : negativeSign x * negativeSign x = 1 := by
  unfold negativeSign
  split <;> norm_num

private theorem sign_mul (x : ℝ) : negativeSign x * x = -|x| := by
  unfold negativeSign
  split
  · rename_i hx
    simp [abs_of_nonneg hx]
  · rename_i hx
    simp [abs_of_neg (lt_of_not_ge hx)]

private theorem signedPermutation_orthogonal (p : Equiv.Perm (Fin d))
    (s : Fin d → ℝ) (hs : ∀ r, s r * s r = 1) :
    Orthogonal (signedPermutation p s) := by
  ext a b
  change (∑ r, signedPermutation p s r a * signedPermutation p s r b) =
    (1 : Rotation d) a b
  rw [Finset.sum_eq_single (p.symm a)]
  · by_cases hab : a = b
    · subst b
      simp [signedPermutation, hs]
    · simp [signedPermutation, hab, Ne.symm hab]
  · intro r _ hr
    have ha : a ≠ p r := by
      intro he
      exact hr (p.symm_apply_eq.mpr he |>.symm)
    simp [signedPermutation, ha]
  · simp

private theorem orthogonal_identity : Orthogonal (1 : Rotation d) := by
  simp [Orthogonal]

private theorem signed_apply (p : Equiv.Perm (Fin d)) (s : Fin d → ℝ)
    (B : Residual d m) (r : Fin d) (t : Fin m) :
    (signedPermutation p s * B) r t = s r * B (p r) t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p r)]
  · simp [signedPermutation]
  · intro a _ ha
    simp [signedPermutation, ha]
  · simp

private theorem second_orthogonal (A : Input n d m) (e : Pair n d) :
    Orthogonal (secondRotation A e) := by
  exact signedPermutation_orthogonal _ _ (fun _ => sign_square _)

private theorem pair_improves (A : Input n d m) (e : Pair n d) :
    inner (block A e.1.1) (secondRotation A e * block A e.1.2) ≤ -score A e := by
  let p := Equiv.swap e.2.1 e.2.2
  have hsum : inner (block A e.1.1) (secondRotation A e * block A e.1.2) =
      ∑ r, -( |rowInner A e.1.1 e.1.2 r (p r)| ) := by
    unfold inner
    apply sum_congr rfl
    intro r _
    simp only [secondRotation, signed_apply, block]
    change (∑ t, A (e.1.1, r) t *
        (negativeSign (rowInner A e.1.1 e.1.2 r (p r)) * A (e.1.2, p r) t)) = _
    rw [← sign_mul, rowInner, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  rw [hsum, Finset.sum_neg_distrib]
  apply neg_le_neg
  unfold score
  have hh := single_le_sum
    (f := fun r => |rowInner A e.1.1 e.1.2 r (p r)|)
    (fun r _ => abs_nonneg (rowInner A e.1.1 e.1.2 r (p r))) (mem_univ e.2.1)
  simpa [p] using hh

private theorem inner_expand (B C : Residual d m) :
    inner (B + C) (B + C) = inner B B + inner C C + 2 * inner B C := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_symm C B]
  ring

private theorem put_sign (x : ℝ) (B : Residual d m) :
    signedPermutation (Equiv.refl (Fin d)) (fun _ => negativeSign x) * B =
      negativeSign x • B := by
  ext r t
  exact signed_apply _ _ _ _ _

private theorem greedy_square (B C : Residual d m) :
    inner (B + negativeSign (inner B C) • C) (B + negativeSign (inner B C) • C) ≤
      inner B B + inner C C := by
  rw [inner_expand, inner_smul_left, inner_smul_right, inner_smul_right,
    ← mul_assoc, sign_square, one_mul, sign_mul]
  linarith [abs_nonneg (inner B C)]

private theorem concatenate_mul (A : Input n d m) (R : Fin n → Rotation d) :
    concatenate R * A = subtotal A R univ := by
  ext r t
  simp [Matrix.mul_apply, concatenate, block, subtotal, Fintype.sum_prod_type,
    Matrix.sum_apply]

private theorem objective_sum (A : Input n d m) (R : Fin n → Rotation d) :
    objective A R = ∑ i, ∑ j, inner (R i * block A i) (R j * block A j) := by
  rw [objective, concatenate_mul, subtotal, inner_sum_left]
  exact sum_congr rfl fun _ _ => inner_sum_right _ _ _

private theorem fill_bound (A : Input n d m) (todo : List (Fin n)) (hnd : todo.Nodup)
    (R : Fin n → Rotation d) (hR : ∀ i ∈ remaining todo, Orthogonal (R i)) :
    (∀ i, Orthogonal (fill A todo R i)) ∧
    objective A (fill A todo R) ≤
      inner (subtotal A R (remaining todo)) (subtotal A R (remaining todo)) +
        ∑ i ∈ todo.toFinset, inner (block A i) (block A i) := by
  induction todo generalizing R with
  | nil =>
    exact ⟨fun i => hR i (by simp [remaining]), by
      simp [fill, remaining, objective, concatenate_mul]⟩
  | cons i todo ih =>
    have hi : i ∉ todo := (List.nodup_cons.mp hnd).1
    have hno : i ∉ remaining (i :: todo) := by simp [remaining]
    have hset : remaining todo = insert i (remaining (i :: todo)) := by
      ext k
      simp [remaining]
      by_cases hk : k = i <;> simp_all
    let B := subtotal A R (remaining (i :: todo))
    let x := inner B (block A i)
    let S : Rotation d := signedPermutation (Equiv.refl (Fin d)) fun _ => negativeSign x
    let R' := Function.update R i S
    have hR' : ∀ j ∈ remaining todo, Orthogonal (R' j) := by
      intro j hj
      rw [hset, mem_insert] at hj
      rcases hj with rfl | hj
      · simp only [R', Function.update_self]
        exact signedPermutation_orthogonal _ _ (fun _ => sign_square x)
      · have hji : j ≠ i := fun heq => hno (heq ▸ hj)
        simpa [R', Function.update_of_ne hji] using hR j hj
    have hsubtotal : subtotal A R' (remaining todo) =
        B + negativeSign x • block A i := by
      rw [hset, subtotal, sum_insert hno]
      have he : ∑ j ∈ remaining (i :: todo), R' j * block A j = B := by
        apply sum_congr rfl
        intro j hj
        have hji : j ≠ i := fun heq => hno (heq ▸ hj)
        simp [R', hji]
      rw [he]
      simp only [R', Function.update_self, S, add_comm]
      rw [put_sign]
    obtain ⟨horth, hcost⟩ := ih (List.nodup_cons.mp hnd).2 R' hR'
    rw [hsubtotal] at hcost
    have hx := greedy_square B (block A i)
    constructor
    · exact horth
    · change objective A (fill A todo R') ≤ _
      rw [List.toFinset_cons, sum_insert (by simpa using hi)]
      dsimp [x] at hcost
      linarith only [hcost, hx]

private theorem lower_bounded (A : Input n d m) (R : Fin n → Rotation d)
    (hR : ∀ i, Orthogonal (R i)) (W : ℝ) (hW : 0 ≤ W)
    (h : ∀ i j a b, i ≠ j → |rowInner A i j a b| ≤ W) :
    baseline A - objective A R ≤ (n : ℝ)^2 * (d : ℝ)^3 * W := by
  have hpair (i j : Fin n) :
      (if i = j then inner (block A i) (block A i) else 0) -
          (d : ℝ)^3 * W ≤ inner (R i * block A i) (R j * block A j) := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, preserves_square A i _ (hR i)]
      exact sub_le_self _ (by positivity)
    · rw [if_neg hij, coordinate_inner]
      have htriple : (∑ _r : Fin d, ∑ _a : Fin d, ∑ _b : Fin d, -W) =
          0 - (d : ℝ)^3 * W := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [← htriple]
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      have hcoef : |R i r a| * |R j r b| ≤ 1 := by
        simpa using mul_le_mul (entries_le_one (R i) (hR i) r a)
          (entries_le_one (R j) (hR j) r b) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have htotal : |(R i r a * R j r b) * rowInner A i j a b| ≤ W := by
        rw [abs_mul, abs_mul]
        simpa using mul_le_mul hcoef (h i j a b hij) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      exact (abs_le.mp htotal).1
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin n))) fun j _ => hpair i j
  rw [← objective_sum] at hs
  simp [baseline, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs ⊢
  nlinarith only [hs]

private theorem approximation_solution : BlockApproximation := by
  intro n d m A
  have hnonneg : 0 ≤ (n : ℝ)^2 * (d : ℝ)^3 := by positivity
  unfold approximate
  have hp := selectLargest_spec (score A) (possible n d).toList
  cases h : selectLargest (score A) (possible n d).toList with
  | none =>
    rw [h] at hp
    have hallowed : ∀ i j a b, i ≠ j → |rowInner A i j a b| ≤ 0 := by
      intro i j a b hij
      have he : ((i,j),(a,b)) ∈ (possible n d).toList := by simp [possible, hij]
      rw [hp] at he
      simp at he
    have hrem : remaining (univ : Finset (Fin n)).toList = ∅ := by simp [remaining]
    obtain ⟨horth, hcost⟩ := fill_bound A univ.toList (Finset.nodup_toList _) (fun _ => 1)
      (fun _ _ => orthogonal_identity)
    rw [hrem] at hcost
    have hcost' : objective A (fill A univ.toList (fun _ => 1)) ≤ baseline A := by
      simpa [subtotal, inner, baseline] using hcost
    refine ⟨horth, fun S hS => ?_⟩
    have hl : baseline A - objective A S ≤ 0 := by
      simpa only [mul_zero] using lower_bounded A S hS 0 le_rfl hallowed
    unfold denominator
    exact hl.trans (mul_nonneg (by positivity) (sub_nonneg.mpr hcost'))
  | some e =>
    rw [h] at hp
    have hij : e.1.1 ≠ e.1.2 := by simpa [possible] using hp.1
    have hallowed : ∀ i j a b, i ≠ j → |rowInner A i j a b| ≤ score A e := by
      intro i j a b hij
      exact hp.2 ((i,j),(a,b)) (by simp [possible, hij])
    let R : Fin n → Rotation d := fun k =>
      if k = e.1.2 then secondRotation A e else 1
    have hR : ∀ k, Orthogonal (R k) := by
      intro k
      dsimp [R]
      split
      · exact second_orthogonal A e
      · exact orthogonal_identity
    let todo := (univ \ {e.1.1, e.1.2}).toList
    have hrem : remaining todo = {e.1.1, e.1.2} := by
      ext k
      simp [todo, remaining]
    have hsplit : baseline A =
        inner (block A e.1.1) (block A e.1.1) +
        inner (block A e.1.2) (block A e.1.2) +
        ∑ k ∈ todo.toFinset, inner (block A k) (block A k) := by
      rw [baseline, show todo.toFinset = univ \ {e.1.1, e.1.2} by simp [todo]]
      rw [← Finset.sum_sdiff (Finset.subset_univ {e.1.1, e.1.2})]
      rw [Finset.sum_pair hij]
      ring
    obtain ⟨horth, hcost⟩ := fill_bound A todo (Finset.nodup_toList _) R (fun k _ => hR k)
    have hsum : subtotal A R (remaining todo) =
        block A e.1.1 + secondRotation A e * block A e.1.2 := by
      rw [hrem, subtotal, Finset.sum_pair hij]
      simp [R, hij]
    rw [hsum, inner_expand, preserves_square A _ _ (second_orthogonal A e)] at hcost
    have hbetter : 2 * score A e ≤ baseline A - objective A (fill A todo R) := by
      linarith only [hcost, hsplit, pair_improves A e]
    refine ⟨horth, fun S hS => ?_⟩
    have hw : 0 ≤ score A e := abs_nonneg _
    have hl := lower_bounded A S hS (score A e) hw hallowed
    have hg : score A e ≤ baseline A - objective A (fill A todo R) := by linarith
    unfold denominator
    change baseline A - objective A S ≤
      (1 + (n:ℝ)^2 * (d:ℝ)^3) * (baseline A - objective A (fill A todo R))
    calc
      _ ≤ (n:ℝ)^2 * (d:ℝ)^3 * score A e := hl
      _ ≤ (n:ℝ)^2 * (d:ℝ)^3 * (baseline A - objective A (fill A todo R)) :=
        mul_le_mul_of_nonneg_left hg hnonneg
      _ ≤ _ := by
        rw [add_mul, one_mul]
        linarith

private theorem frobenius_sq_entries {X Y : Type} [Fintype X] [Fintype Y]
    (B : Matrix X Y ℝ) : ‖B‖ ^ 2 = ∑ r, ∑ t, B r t * B r t := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, Real.rpow_two, sq_abs, pow_two]

private theorem original_product (A : Matrix (Fin (n*d)) (Fin m) ℝ)
    (R : Fin n → Rotation d) :
    concatenate R * fromOriginal A = originalConcatenation R * A := by
  ext r t
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  change (∑ q, R q.1 r q.2 * A (e q) t) =
    ∑ k, R (e.symm k).1 r (e.symm k).2 * A k t
  simpa only [Equiv.symm_apply_apply] using
    (e.sum_comp fun k => R (e.symm k).1 r (e.symm k).2 * A k t)

private theorem originalCost_eq (A : Matrix (Fin (n*d)) (Fin m) ℝ) (R : Fin n → Rotation d) :
    originalCost A R = objective (fromOriginal A) R := by
  rw [originalCost, ← original_product, frobenius_sq_entries]
  rfl

private theorem baseline_eq (A : Matrix (Fin (n*d)) (Fin m) ℝ) :
    baseline (fromOriginal A) = ‖A‖ ^ 2 := by
  rw [frobenius_sq_entries]
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

end
end OMA.S_mo_412564

open OMA.S_mo_412564
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_412564.main := by
  intro n d m A
  obtain ⟨hR, h⟩ := approximation_solution n d m (fromOriginal A)
  refine ⟨hR, fun S hS => ?_⟩
  simpa only [originalCost_eq, ← baseline_eq, approximateOriginal] using h S hS

