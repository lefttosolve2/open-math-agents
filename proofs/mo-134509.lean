import OMAStatements.S_mo_134509

namespace OMA.P_mo_134509

open OMA.S_mo_134509

section FieldLemmas

variable {K : Type} (F : BaseField K)

private lemma f_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma f_add_neg_cancel (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private lemma f_add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private lemma f_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma f_right_distrib (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, f_add_zero]
  exact f_add_left_cancel F h

private lemma f_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, f_add_neg_cancel, f_mul_zero, f_add_neg_cancel]
  exact f_add_left_cancel F h

private lemma f_inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private lemma f_eq_zero_of_mul_eq_zero_left {a b : K} (ha : a ≠ F.zero)
    (h : F.mul a b = F.zero) : b = F.zero := by
  calc
    b = F.mul F.one b := (F.one_mul b).symm
    _ = F.mul (F.mul (F.inv a) a) b := by rw [f_inv_mul_cancel F ha]
    _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
    _ = F.mul (F.inv a) F.zero := by rw [h]
    _ = F.zero := f_mul_zero F _

private lemma f_eq_of_add_neg_eq_zero {a b : K} (h : F.add a (F.neg b) = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.add_assoc, F.neg_add_cancel, f_add_zero, F.zero_add] at h1
  exact h1

private lemma f_add_four (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

end FieldLemmas

section PolyLemmas

variable {K : Type} (F : BaseField K)

private def polyConst (c : K) : Poly1 K
  | 0 => c
  | _ + 1 => F.zero

private def polyLin (c0 c1 : K) : Poly1 K
  | 0 => c0
  | 1 => c1
  | _ + 2 => F.zero

private lemma finSupp_zero : FinSupp F (polyZero F) :=
  ⟨0, fun _ _ => rfl⟩

private lemma finSupp_const (c : K) : FinSupp F (polyConst F c) :=
  ⟨1, fun n hn => by
    cases n with
    | zero => omega
    | succ _ => rfl⟩

private lemma finSupp_lin (c0 c1 : K) : FinSupp F (polyLin F c0 c1) :=
  ⟨2, fun n hn => by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ _ => rfl⟩

private lemma finSupp_add {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyAdd F p q) := by
  rcases hp with ⟨Np, hNp⟩
  rcases hq with ⟨Nq, hNq⟩
  refine ⟨Nat.max Np Nq, fun n hn => ?_⟩
  have h1 : Np ≤ n := Nat.le_trans (Nat.le_max_left Np Nq) hn
  have h2 : Nq ≤ n := Nat.le_trans (Nat.le_max_right Np Nq) hn
  simp only [polyAdd, hNp n h1, hNq n h2, F.zero_add]

private lemma finSupp_scale (c : K) {p : Poly1 K} (hp : FinSupp F p) :
    FinSupp F (polyScale F c p) := by
  rcases hp with ⟨Np, hNp⟩
  refine ⟨Np, fun n hn => ?_⟩
  simp only [polyScale, hNp n hn, f_mul_zero]

private lemma cauchySumAux_eq_zero {p q : Poly1 K} {n m : Nat}
    (h : ∀ k : Nat, k ≤ m → p k = F.zero ∨ q (n - k) = F.zero) :
    cauchySumAux F p q n m = F.zero := by
  induction m with
  | zero =>
    simp only [cauchySumAux]
    rcases h 0 (Nat.le_refl 0) with h0 | h0
    · rw [h0, f_zero_mul]
    · rw [Nat.sub_zero] at h0; rw [h0, f_mul_zero]
  | succ k ih =>
    simp only [cauchySumAux]
    have hprev : cauchySumAux F p q n k = F.zero :=
      ih (fun j hj => h j (Nat.le_succ_of_le hj))
    rw [hprev, F.zero_add]
    rcases h (k + 1) (Nat.le_refl (k + 1)) with hk | hk
    · rw [hk, f_zero_mul]
    · rw [hk, f_mul_zero]

private lemma finSupp_mul {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyMul F p q) := by
  rcases hp with ⟨Np, hNp⟩
  rcases hq with ⟨Nq, hNq⟩
  refine ⟨Np + Nq, fun n hn => ?_⟩
  apply cauchySumAux_eq_zero
  intro k _
  rcases Decidable.em (Np ≤ k) with hk | hk
  · exact Or.inl (hNp k hk)
  · right
    apply hNq
    omega

private lemma polyMul_zero_left (p : Poly1 K) :
    polyMul F (polyZero F) p = polyZero F := by
  funext n
  apply cauchySumAux_eq_zero
  intro _ _
  exact Or.inl rfl

private lemma polyMul_zero_right (p : Poly1 K) :
    polyMul F p (polyZero F) = polyZero F := by
  funext n
  apply cauchySumAux_eq_zero
  intro _ _
  exact Or.inr rfl

private lemma polyAdd_zero_right (p : Poly1 K) :
    polyAdd F p (polyZero F) = p := by
  funext n
  exact f_add_zero F (p n)

private lemma polyMul_const_one (p : Poly1 K) :
    polyMul F p (polyConst F F.one) = p := by
  funext n
  cases n with
  | zero =>
    simp only [polyMul, cauchySumAux, polyConst, f_mul_one]
  | succ m =>
    simp only [polyMul, cauchySumAux]
    have hprev : cauchySumAux F p (polyConst F F.one) (m + 1) m = F.zero := by
      apply cauchySumAux_eq_zero
      intro k hk
      right
      have hpos : 1 ≤ m + 1 - k := by omega
      cases hsub : m + 1 - k with
      | zero => omega
      | succ _ => rfl
    rw [hprev, F.zero_add, Nat.sub_self]
    exact f_mul_one F (p (m + 1))

private lemma polyMul_lin_eval (p : Poly1 K) (c0 c1 : K) (m : Nat) :
    polyMul F p (polyLin F c0 c1) (m + 1) = F.add (F.mul (p m) c1) (F.mul (p (m + 1)) c0) := by
  cases m with
  | zero => rfl
  | succ r =>
    simp only [polyMul, cauchySumAux]
    have hprev : cauchySumAux F p (polyLin F c0 c1) (r + 2) r = F.zero := by
      apply cauchySumAux_eq_zero
      intro k hk
      right
      cases h1 : r + 2 - k with
      | zero => omega
      | succ t =>
        cases t with
        | zero => omega
        | succ _ => rfl
    rw [hprev, F.zero_add]
    have hsub1 : r + 2 - (r + 1) = 1 := by omega
    have hsub2 : r + 2 - (r + 2) = 0 := by omega
    rw [hsub1, hsub2]
    rfl

private lemma polyMul_t_eval (p : Poly1 K) :
    (polyMul F p (polyLin F F.zero F.one) 0 = F.zero) ∧
    (∀ m : Nat, polyMul F p (polyLin F F.zero F.one) (m + 1) = p m) := by
  constructor
  · simp only [polyMul, cauchySumAux, polyLin, f_mul_zero]
  · intro m
    rw [polyMul_lin_eval, f_mul_one, f_mul_zero, f_add_zero]

private lemma poly_decomp_third (α : K) (p : Poly1 K) :
    polyAdd F (polyMul F p (polyLin F F.one (F.neg α)))
      (polyMul F (polyScale F α p) (polyLin F F.zero F.one)) = p := by
  funext n
  cases n with
  | zero =>
    simp only [polyAdd, polyMul, cauchySumAux, polyLin, f_mul_one, f_mul_zero, f_add_zero]
  | succ m =>
    simp only [polyAdd]
    rw [polyMul_lin_eval, (polyMul_t_eval F (polyScale F α p)).2 m]
    simp only [polyScale]
    rw [f_mul_one, f_mul_neg, F.mul_comm (p m) α]
    rw [F.add_comm (F.neg (F.mul α (p m))) (p (m + 1)), F.add_assoc, F.neg_add_cancel, f_add_zero]

end PolyLemmas

section Part1

variable {K : Type} (F : BaseField K)

private lemma part1_add (α : K) (p q : TriplePoly K)
    (hp : inLineBundle F α p) (hq : inLineBundle F α q) :
    inLineBundle F α (tripleAdd F p q) := by
  rcases hp with ⟨hp1, hp2, hp3, h01, h02, htan⟩
  rcases hq with ⟨hq1, hq2, hq3, g01, g02, gtan⟩
  refine ⟨finSupp_add F hp1 hq1, finSupp_add F hp2 hq2, finSupp_add F hp3 hq3, ?_, ?_, ?_⟩
  · simp only [tripleAdd, polyAdd, h01, g01]
  · simp only [tripleAdd, polyAdd, h02, g02]
  · simp only [tripleAdd, polyAdd]
    rw [F.left_distrib, f_add_four, htan, gtan, f_add_four]

private lemma part1_mul (α : K) (f p : TriplePoly K)
    (hf : inCoordRing F f) (hp : inLineBundle F α p) :
    inLineBundle F α (tripleMul F f p) := by
  rcases hf with ⟨hf1, hf2, hf3, hf01, hf02, hftan⟩
  rcases hp with ⟨hp1, hp2, hp3, hp01, hp02, hptan⟩
  refine ⟨finSupp_mul F hf1 hp1, finSupp_mul F hf2 hp2, finSupp_mul F hf3 hp3, ?_, ?_, ?_⟩
  · simp only [tripleMul, polyMul, cauchySumAux, hf01, hp01]
  · simp only [tripleMul, polyMul, cauchySumAux, hf02, hp02]
  · simp only [tripleMul, polyMul, cauchySumAux]
    have h0 : f.p3 0 = f.p1 0 := (hf01.trans hf02).symm
    have h0b : f.p2 0 = f.p1 0 := hf01.symm
    have hp0 : p.p3 0 = p.p1 0 := (hp01.trans hp02).symm
    have hp0b : p.p2 0 = p.p1 0 := hp01.symm
    calc
      F.add (F.add (F.mul (f.p3 0) (p.p3 1)) (F.mul (f.p3 1) (p.p3 0)))
            (F.mul α (F.mul (f.p3 0) (p.p3 0)))
        = F.add (F.mul (f.p3 0) (F.add (p.p3 1) (F.mul α (p.p3 0))))
                (F.mul (f.p3 1) (p.p3 0)) := by
            rw [F.left_distrib, F.add_assoc, F.add_comm (F.mul (f.p3 1) (p.p3 0)),
                ← F.add_assoc, ← F.mul_assoc, F.mul_comm α (f.p3 0), F.mul_assoc]
      _ = F.add (F.mul (f.p1 0) (F.add (p.p1 1) (p.p2 1)))
                (F.mul (F.add (f.p1 1) (f.p2 1)) (p.p1 0)) := by
            rw [hptan, hftan, h0, hp0]
      _ = F.add (F.add (F.mul (f.p1 0) (p.p1 1)) (F.mul (f.p1 1) (p.p1 0)))
                (F.add (F.mul (f.p2 0) (p.p2 1)) (F.mul (f.p2 1) (p.p2 0))) := by
            rw [F.left_distrib, f_right_distrib, f_add_four, h0b, hp0b]

private def baseGen1 (α : K) : TriplePoly K :=
  ⟨polyConst F F.one, polyConst F F.one, polyLin F F.one (F.neg α)⟩

private lemma baseGen1_mem (α : K) : inLineBundle F α (baseGen1 F α) := by
  refine ⟨finSupp_const F F.one, finSupp_const F F.one, finSupp_lin F F.one (F.neg α),
    rfl, rfl, ?_⟩
  simp only [baseGen1, polyConst, polyLin, f_mul_one, F.neg_add_cancel, F.zero_add]

private def baseGen2_0 : TriplePoly K :=
  ⟨polyLin F F.zero F.one, polyZero F, polyLin F F.zero F.one⟩

private lemma baseGen2_0_mem (α : K) : inLineBundle F α (baseGen2_0 F) := by
  refine ⟨finSupp_lin F F.zero F.one, finSupp_zero F, finSupp_lin F F.zero F.one,
    rfl, rfl, ?_⟩
  simp only [baseGen2_0, polyLin, polyZero, f_mul_zero, f_add_zero]

private def baseGen2_1 : TriplePoly K :=
  ⟨polyZero F, polyLin F F.zero F.one, polyLin F F.zero F.one⟩

private lemma baseGen2_1_mem (α : K) : inLineBundle F α (baseGen2_1 F) := by
  refine ⟨finSupp_zero F, finSupp_lin F F.zero F.one, finSupp_lin F F.zero F.one,
    rfl, rfl, ?_⟩
  simp only [baseGen2_1, polyLin, polyZero, f_mul_zero, f_add_zero, F.zero_add]

private lemma part1_branch_surj (α : K) (i : Fin 3) (q : Poly1 K) (hq : FinSupp F q) :
    ∃ p : TriplePoly K, inLineBundle F α p ∧ resBranch i p = q := by
  match i with
  | ⟨0, _⟩ =>
    refine ⟨⟨q, polyConst F (q 0), polyLin F (q 0) (F.add (q 1) (F.neg (F.mul α (q 0))))⟩, ?_, rfl⟩
    refine ⟨hq, finSupp_const F (q 0), finSupp_lin F _ _, rfl, rfl, ?_⟩
    simp only [polyConst, polyLin, F.add_assoc, F.neg_add_cancel, f_add_zero]
  | ⟨1, _⟩ =>
    refine ⟨⟨polyConst F (q 0), q, polyLin F (q 0) (F.add (q 1) (F.neg (F.mul α (q 0))))⟩, ?_, rfl⟩
    refine ⟨finSupp_const F (q 0), hq, finSupp_lin F _ _, rfl, rfl, ?_⟩
    simp only [polyConst, polyLin, F.add_assoc, F.neg_add_cancel, f_add_zero, F.zero_add]
  | ⟨2, _⟩ =>
    refine ⟨⟨polyLin F (q 0) (F.add (q 1) (F.mul α (q 0))), polyConst F (q 0), q⟩, ?_, rfl⟩
    refine ⟨finSupp_lin F _ _, finSupp_const F (q 0), hq, rfl, rfl, ?_⟩
    simp only [polyConst, polyLin, f_add_zero]

private lemma part1_branch_ker (α : K) (i : Fin 3) (p : TriplePoly K)
    (hp : inLineBundle F α p) :
    resBranch i p = polyZero F ↔
      ∃ f1 f2 q1 q2 : TriplePoly K,
        inBranchIdeal F i f1 ∧ inBranchIdeal F i f2 ∧
        inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
        p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2) := by
  constructor
  · intro hres
    rcases hp with ⟨hp1, hp2, hp3, h01, h02, htan⟩
    match i with
    | ⟨0, _⟩ =>
      have hp1z : p.p1 = polyZero F := hres
      have hp20 : p.p2 0 = F.zero := by rw [← h01, hp1z]; rfl
      have hp30 : p.p3 0 = F.zero := by rw [← h02, hp20]
      have htan0 : p.p3 1 = p.p2 1 := by
        rw [hp30, f_mul_zero, f_add_zero, hp1z] at htan
        simp only [polyZero, F.zero_add] at htan
        exact htan
      let f1 : TriplePoly K := ⟨polyZero F, p.p2, p.p3⟩
      let f2 : TriplePoly K := ⟨polyZero F, polyScale F α p.p3, polyScale F α p.p3⟩
      refine ⟨f1, f2, baseGen1 F α, baseGen2_0 F, ?_, ?_, baseGen1_mem F α, baseGen2_0_mem F α, ?_⟩
      · refine ⟨⟨finSupp_zero F, hp2, hp3, hp20.symm, h02, ?_⟩, rfl⟩
        simp only [f1, polyZero, F.zero_add, htan0]
      · refine ⟨⟨finSupp_zero F, finSupp_scale F α hp3, finSupp_scale F α hp3, ?_, rfl, ?_⟩, rfl⟩
        · simp only [f2, polyZero, polyScale, hp30, f_mul_zero]
        · simp only [f2, polyZero, polyScale, F.zero_add]
      · cases p with
        | mk p1 p2 p3 =>
          dsimp only at hp1z
          subst hp1z
          simp only [tripleAdd, tripleMul, f1, f2, baseGen1, baseGen2_0]
          congr 1
          · rw [polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]
          · rw [polyMul_const_one, polyMul_zero_right, polyAdd_zero_right]
          · exact (poly_decomp_third F α p3).symm
    | ⟨1, _⟩ =>
      have hp2z : p.p2 = polyZero F := hres
      have hp10 : p.p1 0 = F.zero := by rw [h01, hp2z]; rfl
      have hp30 : p.p3 0 = F.zero := by rw [← h02, hp2z]; rfl
      have htan0 : p.p3 1 = p.p1 1 := by
        rw [hp30, f_mul_zero, f_add_zero, hp2z] at htan
        simp only [polyZero, f_add_zero] at htan
        exact htan
      let f1 : TriplePoly K := ⟨p.p1, polyZero F, p.p3⟩
      let f2 : TriplePoly K := ⟨polyScale F α p.p3, polyZero F, polyScale F α p.p3⟩
      refine ⟨f1, f2, baseGen1 F α, baseGen2_1 F, ?_, ?_, baseGen1_mem F α, baseGen2_1_mem F α, ?_⟩
      · refine ⟨⟨hp1, finSupp_zero F, hp3, hp10, hp30.symm, ?_⟩, rfl⟩
        simp only [f1, polyZero, f_add_zero, htan0]
      · refine ⟨⟨finSupp_scale F α hp3, finSupp_zero F, finSupp_scale F α hp3, ?_, ?_, ?_⟩, rfl⟩
        · simp only [f2, polyZero, polyScale, hp30, f_mul_zero]
        · simp only [f2, polyZero, polyScale, hp30, f_mul_zero]
        · simp only [f2, polyZero, polyScale, f_add_zero]
      · cases p with
        | mk p1 p2 p3 =>
          dsimp only at hp2z
          subst hp2z
          simp only [tripleAdd, tripleMul, f1, f2, baseGen1, baseGen2_1]
          congr 1
          · rw [polyMul_const_one, polyMul_zero_right, polyAdd_zero_right]
          · rw [polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]
          · exact (poly_decomp_third F α p3).symm
    | ⟨2, _⟩ =>
      have hp3z : p.p3 = polyZero F := hres
      have hp20 : p.p2 0 = F.zero := by rw [h02, hp3z]; rfl
      have hp10 : p.p1 0 = F.zero := by rw [h01, hp20]
      have htan0 : F.zero = F.add (p.p1 1) (p.p2 1) := by
        rw [hp3z] at htan
        simp only [polyZero, f_mul_zero, f_add_zero] at htan
        exact htan
      let f1 : TriplePoly K := ⟨p.p1, p.p2, polyZero F⟩
      let z : TriplePoly K := ⟨polyZero F, polyZero F, polyZero F⟩
      refine ⟨f1, z, baseGen1 F α, z, ?_, ?_, baseGen1_mem F α, ?_, ?_⟩
      · refine ⟨⟨hp1, hp2, finSupp_zero F, h01, hp20, htan0⟩, rfl⟩
      · refine ⟨⟨finSupp_zero F, finSupp_zero F, finSupp_zero F, rfl, rfl, ?_⟩, rfl⟩
        simp only [z, polyZero, F.zero_add]
      · refine ⟨finSupp_zero F, finSupp_zero F, finSupp_zero F, rfl, rfl, ?_⟩
        simp only [z, polyZero, f_mul_zero, F.zero_add]
      · cases p with
        | mk p1 p2 p3 =>
          dsimp only at hp3z
          subst hp3z
          simp only [tripleAdd, tripleMul, f1, z, baseGen1]
          congr 1
          · rw [polyMul_const_one, polyMul_zero_left, polyAdd_zero_right]
          · rw [polyMul_const_one, polyMul_zero_left, polyAdd_zero_right]
          · rw [polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]
  · rintro ⟨f1, f2, q1, q2, ⟨_, hf1⟩, ⟨_, hf2⟩, _, _, rfl⟩
    match i with
    | ⟨0, _⟩ =>
      simp only [resBranch, tripleAdd, tripleMul] at hf1 hf2 ⊢
      rw [hf1, hf2, polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]
    | ⟨1, _⟩ =>
      simp only [resBranch, tripleAdd, tripleMul] at hf1 hf2 ⊢
      rw [hf1, hf2, polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]
    | ⟨2, _⟩ =>
      simp only [resBranch, tripleAdd, tripleMul] at hf1 hf2 ⊢
      rw [hf1, hf2, polyMul_zero_left, polyMul_zero_left, polyAdd_zero_right]

private lemma part1_point_stratum (α : K) :
    (∀ c : K, ∃ p : TriplePoly K, inLineBundle F α p ∧ p.p1 0 = c) ∧
    (∀ i : Fin 3, ∀ p : TriplePoly K, inLineBundle F α p → (resBranch i p) 0 = p.p1 0) ∧
    (∀ p : TriplePoly K, inLineBundle F α p →
      (p.p1 0 = F.zero ↔
        ∃ f1 f2 q1 q2 : TriplePoly K,
          inPointIdeal F f1 ∧ inPointIdeal F f2 ∧
          inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
          p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    refine ⟨⟨polyConst F c, polyConst F c, polyLin F c (F.neg (F.mul α c))⟩, ?_, rfl⟩
    refine ⟨finSupp_const F c, finSupp_const F c, finSupp_lin F _ _, rfl, rfl, ?_⟩
    simp only [polyConst, polyLin, F.neg_add_cancel, F.zero_add]
  · intro i p hp
    rcases hp with ⟨_, _, _, h01, h02, _⟩
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h01.symm
    | ⟨2, _⟩ => exact (h01.trans h02).symm
  · intro p hp
    constructor
    · intro hp0
      rcases hp with ⟨hp1, hp2, hp3, h01, h02, htan⟩
      have hp20 : p.p2 0 = F.zero := h01.symm.trans hp0
      have hp30 : p.p3 0 = F.zero := h02.symm.trans hp20
      have htan0 : p.p3 1 = F.add (p.p1 1) (p.p2 1) := by
        rw [hp30, f_mul_zero, f_add_zero] at htan
        exact htan
      let f2 : TriplePoly K := ⟨polyZero F, polyScale F α p.p3, polyScale F α p.p3⟩
      refine ⟨p, f2, baseGen1 F α, baseGen2_0 F, ?_, ?_, baseGen1_mem F α, baseGen2_0_mem F α, ?_⟩
      · exact ⟨⟨hp1, hp2, hp3, h01, h02, htan0⟩, hp0⟩
      · refine ⟨⟨finSupp_zero F, finSupp_scale F α hp3, finSupp_scale F α hp3, ?_, rfl, ?_⟩, rfl⟩
        · simp only [f2, polyZero, polyScale, hp30, f_mul_zero]
        · simp only [f2, polyZero, polyScale, F.zero_add]
      · cases p with
        | mk p1 p2 p3 =>
          simp only [tripleAdd, tripleMul, f2, baseGen1, baseGen2_0]
          congr 1
          · rw [polyMul_const_one, polyMul_zero_left, polyAdd_zero_right]
          · rw [polyMul_const_one, polyMul_zero_right, polyAdd_zero_right]
          · exact (poly_decomp_third F α p3).symm
    · rintro ⟨f1, f2, q1, q2, ⟨_, hf10⟩, ⟨_, hf20⟩, _, _, rfl⟩
      simp only [tripleAdd, tripleMul, polyAdd, polyMul, cauchySumAux, hf10, hf20,
        f_zero_mul, F.zero_add]

private lemma part1_iso_iff (α β : K) : Nonempty (BundleIso F α β) ↔ α = β := by
  constructor
  · rintro ⟨iso⟩
    have hmem := iso.maps_to (baseGen1 F α) (baseGen1_mem F α)
    rcases hmem with ⟨_, _, _, _, _, htan⟩
    simp only [baseGen1, polyScale, polyConst, polyLin, f_mul_one, f_mul_zero, F.zero_add] at htan
    rw [f_mul_neg, F.mul_comm β iso.u3, ← f_mul_neg, ← F.left_distrib] at htan
    have hzero : F.add (F.neg α) β = F.zero :=
      f_eq_zero_of_mul_eq_zero_left F iso.hu3 htan
    rw [F.add_comm] at hzero
    exact (f_eq_of_add_neg_eq_zero F hzero).symm
  · rintro rfl
    refine ⟨⟨F.one, F.one, F.one, F.zero_ne_one.symm, F.zero_ne_one.symm, F.zero_ne_one.symm, ?_, ?_⟩⟩
    · intro p hp
      have hscale : ∀ q : Poly1 K, polyScale F F.one q = q := fun q => by
        funext n; exact F.one_mul (q n)
      simpa only [hscale] using hp
    · intro q hq
      have hinv1 : F.inv F.one = F.one := by
        have h := F.mul_inv_cancel F.one F.zero_ne_one.symm
        rw [F.one_mul] at h
        exact h
      have hscale : ∀ r : Poly1 K, polyScale F (F.inv F.one) r = r := fun r => by
        funext n; rw [hinv1]; exact F.one_mul (r n)
      simpa only [hscale] using hq

private lemma part1_global_zero :
    ∃ p : TriplePoly K, isGlobalSection F F.zero p ∧ p.p1 0 ≠ F.zero := by
  refine ⟨⟨polyConst F F.one, polyConst F F.one, polyConst F F.one⟩, ?_, F.zero_ne_one.symm⟩
  refine ⟨⟨finSupp_const F F.one, finSupp_const F F.one, finSupp_const F F.one, rfl, rfl, ?_⟩,
    ?_, ?_, ?_⟩
  · simp only [polyConst, f_zero_mul, F.zero_add]
  · intro n hn; cases n with | zero => omega | succ _ => rfl
  · intro n hn; cases n with | zero => omega | succ _ => rfl
  · intro n hn; cases n with | zero => omega | succ _ => rfl

private lemma part1_global_nonzero (α : K) (hα : α ≠ F.zero) (p : TriplePoly K)
    (hp : isGlobalSection F α p) :
    p.p1 = polyZero F ∧ p.p2 = polyZero F ∧ p.p3 = polyZero F := by
  rcases hp with ⟨⟨_, _, _, h01, h02, htan⟩, hc1, hc2, hc3⟩
  rw [hc1 1 (Nat.le_refl 1), hc2 1 (Nat.le_refl 1), hc3 1 (Nat.le_refl 1),
    F.zero_add, F.zero_add] at htan
  have hp30 : p.p3 0 = F.zero := f_eq_zero_of_mul_eq_zero_left F hα htan
  have hp20 : p.p2 0 = F.zero := h02.trans hp30
  have hp10 : p.p1 0 = F.zero := h01.trans hp20
  refine ⟨?_, ?_, ?_⟩
  · funext n; cases n with | zero => exact hp10 | succ m => exact hc1 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  · funext n; cases n with | zero => exact hp20 | succ m => exact hc2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  · funext n; cases n with | zero => exact hp30 | succ m => exact hc3 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

private lemma part2_pairwise_inter (i j : Fin 3) (hij : i ≠ j) (x y z : K) :
    (lineA F i x y z ∧ lineA F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) ∧
    (lineB F i x y z ∧ lineB F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) := by
  constructor
  · constructor
    · rintro ⟨hi, hj⟩
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨hj.1, hi.1, hi.2⟩
      | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨hj.1, hi.1, hi.2⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨hi.1, hj.1, hi.2⟩
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨hi.1, hj.2, hi.2⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨hi.1, hi.2, hj.2⟩
      | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨hi.1, hi.2, hj.2⟩
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    · rintro ⟨rfl, rfl, rfl⟩
      constructor
      · match i with | ⟨0, _⟩ => exact ⟨rfl, rfl⟩ | ⟨1, _⟩ => exact ⟨rfl, rfl⟩ | ⟨2, _⟩ => exact ⟨rfl, rfl⟩
      · match j with | ⟨0, _⟩ => exact ⟨rfl, rfl⟩ | ⟨1, _⟩ => exact ⟨rfl, rfl⟩ | ⟨2, _⟩ => exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨hi, hj⟩
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨hi.2, hj.2, hi.1⟩
      | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨hi.2, hj.2.symm.trans hi.2, hi.1⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨hj.2, hi.2, hi.1⟩
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨hj.2.trans hi.2, hi.2, hi.1⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨hj.2, hi.2.symm.trans hj.2, hi.1⟩
      | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨hi.2.trans hj.2, hj.2, hi.1⟩
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    · rintro ⟨rfl, rfl, rfl⟩
      constructor
      · match i with | ⟨0, _⟩ => exact ⟨rfl, rfl⟩ | ⟨1, _⟩ => exact ⟨rfl, rfl⟩ | ⟨2, _⟩ => exact ⟨rfl, rfl⟩
      · match j with | ⟨0, _⟩ => exact ⟨rfl, rfl⟩ | ⟨1, _⟩ => exact ⟨rfl, rfl⟩ | ⟨2, _⟩ => exact ⟨rfl, rfl⟩

end Part1

section Part2

private lemma sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ k : Nat, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private lemma sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private lemma sumRange_const (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Nat.succ_mul]

private lemma sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    clear f
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumRange, ← ih]
  | succ r ih =>
    simp only [sumRange, ih, ← sumRange_add]

private lemma sumRange_id_twice (n : Nat) :
    2 * sumRange n (fun k => k + 1) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have hmul : 2 * (sumRange m (fun k => k + 1) + (m + 1)) =
        2 * sumRange m (fun k => k + 1) + 2 * (m + 1) := by omega
    rw [hmul, ih]
    have h1 : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by
      calc
        m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := (Nat.add_mul m 2 (m + 1)).symm
        _ = (m + 1) * (m + 2) := Nat.mul_comm _ _
    exact h1

private lemma sumRange_rev_id_twice (n : Nat) :
    2 * sumRange n (fun k => n - k) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : sumRange (m + 1) (fun k => m + 1 - k) =
        sumRange m (fun k => (m - k) + 1) + 1 := by
      simp only [sumRange]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      congr 1
      apply sumRange_congr
      intro k hk
      omega
    rw [hsplit, sumRange_add, sumRange_const]
    have h1 : 2 * (sumRange m (fun k => m - k) + m * 1 + 1) =
        2 * sumRange m (fun k => m - k) + 2 * (m + 1) := by omega
    rw [h1, ih]
    calc
      m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := (Nat.add_mul m 2 (m + 1)).symm
      _ = (m + 1) * (m + 2) := Nat.mul_comm _ _

private lemma natMin_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  simp only [Nat.min_def]; split <;> omega

private lemma natMin_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  simp only [Nat.min_def]; split <;> omega

private lemma even_mul_succ (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      calc
        (m + 1) * (m + 2) = (m + 2) * (m + 1) := Nat.mul_comm _ _
        _ = m * (m + 1) + 2 * (m + 1) := Nat.add_mul m 2 (m + 1)
    rw [h1]
    have h2 : (m * (m + 1) + 2 * (m + 1)) / 2 = m * (m + 1) / 2 + (m + 1) := by omega
    rw [h2]
    omega

private lemma sumRange_tri_six (n : Nat) :
    6 * sumRange n (fun d => (d + 1) * (d + 2) / 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have hev : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := even_mul_succ (m + 1)
    have hmul : 6 * (sumRange m (fun d => (d + 1) * (d + 2) / 2) + (m + 1) * (m + 2) / 2) =
        6 * sumRange m (fun d => (d + 1) * (d + 2) / 2) + 3 * ((m + 1) * (m + 2)) := by omega
    rw [hmul, ih]
    calc
      m * (m + 1) * (m + 2) + 3 * ((m + 1) * (m + 2))
        = m * ((m + 1) * (m + 2)) + 3 * ((m + 1) * (m + 2)) := by rw [Nat.mul_assoc]
      _ = (m + 3) * ((m + 1) * (m + 2)) := (Nat.add_mul m 3 _).symm
      _ = (m + 1) * (m + 2) * (m + 3) := by rw [Nat.mul_comm]

private lemma sumRange_count_lt (m k : Nat) :
    sumRange m (fun b => if b < k then 1 else 0) = Nat.min m k := by
  induction m with
  | zero => simp [sumRange]
  | succ r ih =>
    simp only [sumRange, ih, Nat.min_def]
    split <;> split <;> split <;> omega

private lemma sumRange_count_ge (m k : Nat) :
    sumRange m (fun b => if k ≤ b then 1 else 0) = m - k := by
  induction m with
  | zero => simp [sumRange]
  | succ r ih =>
    simp only [sumRange, ih]
    split <;> omega

private lemma nonCoplanarPow_iff (n a b c : Nat) :
    inNonCoplanarPow n a b c ↔ nonCoplanarDec n a b c = true := by
  simp only [inNonCoplanarPow, nonCoplanarDec, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, k, hsum, ha, hb, hc⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨n - c, n - b, n - (n - c) - (n - b), ?_, ?_, ?_, ?_⟩ <;> omega

private lemma dimSingleLine_formula (n d : Nat) :
    dimSingleLine n d = if d < n then (d + 1) * (d + 2) / 2 else n * (n + 1) / 2 := by
  unfold dimSingleLine
  have hinner : ∀ a : Nat, a < d + 1 →
      sumRange (d - a + 1) (fun b => if a + b < n then 1 else 0) =
      Nat.min (d - a + 1) (n - a) := by
    intro a _
    have h1 : sumRange (d - a + 1) (fun b => if a + b < n then 1 else 0) =
        sumRange (d - a + 1) (fun b => if b < n - a then 1 else 0) := by
      apply sumRange_congr
      intro b _
      rcases Decidable.em (a + b < n) with h | h
      · have h' : b < n - a := by omega
        simp [h, h']
      · have h' : ¬ b < n - a := by omega
        simp [h, h']
    rw [h1, sumRange_count_lt]
  rw [sumRange_congr hinner]
  split
  · rename_i hdn
    have hcongr : sumRange (d + 1) (fun a => Nat.min (d - a + 1) (n - a)) =
        sumRange (d + 1) (fun a => d + 1 - a) := by
      apply sumRange_congr
      intro a ha
      rw [natMin_eq_left (by omega)]
      omega
    rw [hcongr]
    have h2 : 2 * sumRange (d + 1) (fun k => d + 1 - k) = (d + 1) * (d + 2) := sumRange_rev_id_twice (d + 1)
    have hev : 2 * ((d + 1) * (d + 2) / 2) = (d + 1) * (d + 2) := even_mul_succ (d + 1)
    omega
  · rename_i hdn
    have hle : n ≤ d + 1 := by omega
    have hsplit : ∀ m : Nat, n ≤ m →
        sumRange m (fun a => Nat.min (d - a + 1) (n - a)) =
        sumRange n (fun a => n - a) := by
      intro m hm
      induction m with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; rfl
      | succ r ih =>
        rcases Decidable.em (n ≤ r) with hr | hr
        · simp only [sumRange, ih hr]
          have h0 : Nat.min (d - r + 1) (n - r) = 0 := by rw [natMin_eq_right (by omega)]; omega
          rw [h0, Nat.add_zero]
        · have hrn : r + 1 = n := by omega
          subst hrn
          apply sumRange_congr
          intro a ha
          rw [natMin_eq_right (by omega)]
    rw [hsplit (d + 1) hle]
    have h2 := sumRange_rev_id_twice n
    have hev := even_mul_succ n
    omega

private lemma hilbSingleLine_formula (n D : Nat) (h : n ≤ D) :
    (6 : Int) * (hilbSingleLine n D : Int) =
      3 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-2) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 5 * (n : Int)) := by
  induction D with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [hilbSingleLine, sumRange, dimSingleLine]
  | succ m ih =>
    rcases Decidable.em (n ≤ m) with hm | hm
    · have hstep : hilbSingleLine n (m + 1) = hilbSingleLine n m + dimSingleLine n (m + 1) := rfl
      rw [hstep, dimSingleLine_formula]
      have hnotlt : ¬ m + 1 < n := by omega
      simp only [hnotlt, ↓reduceIte]
      have hdiv2 := even_mul_succ n
      have hih := ih hm
      simp only [Int.natCast_add]
      have hdiv2z : (2 : Int) * ((n * (n + 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) + 1) := by
        have h := congrArg (fun k : Nat => (k : Int)) hdiv2
        simpa [Int.natCast_add, Int.natCast_mul] using h
      have hstepz : (6 : Int) * ((n * (n + 1) / 2 : Nat) : Int) = 3 * (n : Int) * ((n : Int) + 1) := by
        have h3 : 3 * ((n : Int) * ((n : Int) + 1)) = 3 * (n : Int) * ((n : Int) + 1) :=
          (Int.mul_assoc 3 (n : Int) ((n : Int) + 1)).symm
        omega
      calc
        (6 : Int) * ((hilbSingleLine n m : Int) + ((n * (n + 1) / 2 : Nat) : Int))
          = (6 : Int) * (hilbSingleLine n m : Int) + (6 : Int) * ((n * (n + 1) / 2 : Nat) : Int) := by
              rw [Int.mul_add]
        _ = (3 * (n : Int) * ((n : Int) + 1) * (m : Int) +
              ((-2) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 5 * (n : Int))) +
            3 * (n : Int) * ((n : Int) + 1) := by rw [hih, hstepz]
        _ = 3 * (n : Int) * ((n : Int) + 1) * ((m : Int) + 1) +
              ((-2) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 5 * (n : Int)) := by
              rw [Int.mul_add (3 * (n : Int) * ((n : Int) + 1)), Int.mul_one, Int.add_right_comm]
    · have hmn : m + 1 = n := by omega
      subst hmn
      have hstep : hilbSingleLine (m + 1) (m + 1) =
          sumRange (m + 1) (fun d => (d + 1) * (d + 2) / 2) + (m + 1) * (m + 2) / 2 := by
        change sumRange (m + 1) (fun d => dimSingleLine (m + 1) d) + dimSingleLine (m + 1) (m + 1) = _
        congr 1
        · apply sumRange_congr
          intro d hd
          rw [dimSingleLine_formula]
          simp [hd]
        · rw [dimSingleLine_formula]
          have hnotlt : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
          simp [hnotlt]
      rw [hstep]
      have htri : 6 * sumRange (m + 1) (fun d => (d + 1) * (d + 2) / 2) = (m + 1) * (m + 2) * (m + 3) :=
        sumRange_tri_six (m + 1)
      have hev : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := even_mul_succ (m + 1)
      have hnat : 6 * (sumRange (m + 1) (fun d => (d + 1) * (d + 2) / 2) + (m + 1) * (m + 2) / 2) =
          (m + 1) * (m + 2) * (m + 3) + 3 * ((m + 1) * (m + 2)) := by omega
      have hz : (6 : Int) * ((sumRange (m + 1) (fun d => (d + 1) * (d + 2) / 2) +
          (m + 1) * (m + 2) / 2 : Nat) : Int) =
          ((m + 1 : Int) * (m + 2 : Int) * (m + 3 : Int) + 3 * ((m + 1 : Int) * (m + 2 : Int))) := by
        have h := congrArg (fun k : Nat => (k : Int)) hnat
        simpa [Int.natCast_add, Int.natCast_mul] using h
      rw [hz]
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by simp [Int.natCast_add]
      have hm2 : (m : Int) + 2 = ((m : Int) + 1) + 1 := by omega
      have hm3 : (m : Int) + 3 = ((m : Int) + 1) + 2 := by omega
      rw [hm1, hm2, hm3]
      generalize ((m : Int) + 1) = t
      have hpow2 : t ^ 2 = t * t := by simp [Int.pow_succ]
      have hpow3 : t ^ 3 = t * t * t := by simp [Int.pow_succ, Int.mul_assoc]
      rw [hpow2, hpow3]
      have hlhs : t * (t + 1) * (t + 2) + 3 * (t * (t + 1)) =
          t * t * t + 6 * (t * t) + 5 * t := by
        have h1 : t * (t + 1) = t * t + t := by rw [Int.mul_add, Int.mul_one]
        rw [h1, Int.mul_add (t * t + t), Int.add_mul (t * t) t t, Int.add_mul (t * t) t 2,
            Int.mul_comm (t * t) 2, Int.mul_comm t 2, Int.mul_add 3]
        omega
      have hrhs : 3 * t * (t + 1) * t + ((-2) * (t * t * t) + 3 * (t * t) + 5 * t) =
          t * t * t + 6 * (t * t) + 5 * t := by
        have h3 : 3 * t * (t + 1) * t = 3 * (t * t * t) + 3 * (t * t) := by
          rw [Int.mul_add, Int.mul_one, Int.add_mul]
          have ha : 3 * t * t * t = 3 * (t * t * t) := by
            rw [Int.mul_assoc 3, Int.mul_assoc 3]
          have hb : 3 * t * t = 3 * (t * t) := by rw [Int.mul_assoc]
          rw [ha, hb]
        rw [h3]
        omega
      rw [hlhs, hrhs]

private lemma dimNonCoplanar_lt (n d : Nat) (h : d < 2 * n) :
    dimNonCoplanar n d = (d + 1) * (d + 2) / 2 := by
  unfold dimNonCoplanar
  have hcongr : sumRange (d + 1) (fun a => sumRange (d - a + 1) (fun b =>
      if nonCoplanarDec n a b (d - a - b) then 0 else 1)) =
      sumRange (d + 1) (fun a => d + 1 - a) := by
    apply sumRange_congr
    intro a ha
    have hinner : sumRange (d - a + 1) (fun b =>
        if nonCoplanarDec n a b (d - a - b) then 0 else 1) =
        sumRange (d - a + 1) (fun _ => 1) := by
      apply sumRange_congr
      intro b hb
      have hfalse : nonCoplanarDec n a b (d - a - b) = false := by
        simp only [nonCoplanarDec, decide_eq_false_iff_not]
        omega
      simp [hfalse]
    rw [hinner, sumRange_const]
    omega
  rw [hcongr]
  have h2 : 2 * sumRange (d + 1) (fun k => d + 1 - k) = (d + 1) * (d + 2) := sumRange_rev_id_twice (d + 1)
  have hev : 2 * ((d + 1) * (d + 2) / 2) = (d + 1) * (d + 2) := even_mul_succ (d + 1)
  omega

private lemma dimNonCoplanar_ge (n d : Nat) (h : 2 * n ≤ d) :
    dimNonCoplanar n d = 3 * (n * (n + 1) / 2) := by
  unfold dimNonCoplanar
  have hsplit_inner : ∀ a : Nat, a < d + 1 →
      sumRange (d - a + 1) (fun b =>
        if nonCoplanarDec n a b (d - a - b) then 0 else 1) =
      (if d - n < a then d - a + 1 else 0) +
      (if a < n then n - a else 0) +
      (if a < n then n - a else 0) := by
    intro a ha
    rcases Decidable.em (d - n < a) with ha1 | ha1
    · have h1 : sumRange (d - a + 1) (fun b =>
          if nonCoplanarDec n a b (d - a - b) then 0 else 1) =
          sumRange (d - a + 1) (fun _ => 1) := by
        apply sumRange_congr
        intro b hb
        have hfalse : nonCoplanarDec n a b (d - a - b) = false := by
          simp only [nonCoplanarDec, decide_eq_false_iff_not]
          omega
        simp [hfalse]
      rw [h1, sumRange_const]
      have hnotlt : ¬ a < n := by omega
      simp [ha1, hnotlt]
    · have h1 : sumRange (d - a + 1) (fun b =>
          if nonCoplanarDec n a b (d - a - b) then 0 else 1) =
          sumRange (d - a + 1) (fun b =>
            (if b < n - a then 1 else 0) + (if d - n + 1 ≤ b then 1 else 0)) := by
        apply sumRange_congr
        intro b hb
        rcases Decidable.em (nonCoplanarDec n a b (d - a - b) = true) with hmem | hmem
        · have hmem' := hmem
          simp only [nonCoplanarDec, decide_eq_true_eq] at hmem'
          have hb1 : ¬ b < n - a := by omega
          have hb2 : ¬ d - n + 1 ≤ b := by omega
          simp [hmem, hb1, hb2]
        · have hfalse : nonCoplanarDec n a b (d - a - b) = false := by
            cases hdec : nonCoplanarDec n a b (d - a - b)
            · rfl
            · exact absurd hdec hmem
          have hfalse' := hfalse
          simp only [nonCoplanarDec, decide_eq_false_iff_not] at hfalse'
          rcases Decidable.em (b < n - a) with hb1 | hb1
          · have hb2 : ¬ d - n + 1 ≤ b := by omega
            simp [hfalse, hb1, hb2]
          · have hb2 : d - n + 1 ≤ b := by omega
            simp [hfalse, hb1, hb2]
      rw [h1, sumRange_add, sumRange_count_lt, sumRange_count_ge]
      rw [natMin_eq_right (by omega)]
      rcases Decidable.em (a < n) with ha2 | ha2
      · simp [ha1, ha2]
        omega
      · simp [ha1, ha2]
        omega
  rw [sumRange_congr hsplit_inner, sumRange_add, sumRange_add]
  have hpart1 : sumRange (d + 1) (fun a => if d - n < a then d - a + 1 else 0) =
      n * (n + 1) / 2 := by
    have haux : ∀ m : Nat, m ≤ d + 1 →
        sumRange m (fun a => if d - n < a then d - a + 1 else 0) =
        if m ≤ d - n + 1 then 0 else sumRange (m - (d - n + 1)) (fun k => n - k) := by
      intro m hm
      induction m with
      | zero => simp [sumRange]
      | succ r ih =>
        simp only [sumRange, ih (by omega)]
        rcases Decidable.em (r + 1 ≤ d - n + 1) with hr1 | hr1
        · have hr0 : r ≤ d - n + 1 := by omega
          have hnotgt : ¬ d - n < r := by omega
          simp [hr1, hr0, hnotgt]
        · have hgt : d - n < r := by omega
          rcases Decidable.em (r ≤ d - n + 1) with hr0 | hr0
          · have hsub1 : r + 1 - (d - n + 1) = 1 := by omega
            simp [hr1, hr0, hgt, hsub1, sumRange]
            omega
          · have hsub : r + 1 - (d - n + 1) = (r - (d - n + 1)) + 1 := by omega
            simp [hr1, hr0, hgt, hsub, sumRange]
            omega
    rw [haux (d + 1) (Nat.le_refl _)]
    rcases Decidable.em (n = 0) with hn0 | hn0
    · subst hn0; simp
    · have hnotle : ¬ d + 1 ≤ d - n + 1 := by omega
      have hsub : d + 1 - (d - n + 1) = n := by omega
      simp [hnotle, hsub]
      have h2 := sumRange_rev_id_twice n
      have hev := even_mul_succ n
      omega
  have hpart2 : sumRange (d + 1) (fun a => if a < n then n - a else 0) =
      n * (n + 1) / 2 := by
    have haux : ∀ m : Nat, n ≤ m →
        sumRange m (fun a => if a < n then n - a else 0) =
        sumRange n (fun a => n - a) := by
      intro m hm
      induction m with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; rfl
      | succ r ih =>
        rcases Decidable.em (n ≤ r) with hr | hr
        · simp only [sumRange, ih hr]
          have hnotlt : ¬ r < n := by omega
          simp [hnotlt]
        · have hrn : r + 1 = n := by omega
          subst hrn
          apply sumRange_congr
          intro a ha
          simp [ha]
    rw [haux (d + 1) (by omega)]
    have h2 := sumRange_rev_id_twice n
    have hev := even_mul_succ n
    omega
  rw [hpart1, hpart2]
  omega

private lemma hilbNonCoplanar_formula (n D : Nat) (h : 2 * n ≤ D) :
    (6 : Int) * (hilbNonCoplanar n D : Int) =
      9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-10) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 13 * (n : Int)) := by
  induction D with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [hilbNonCoplanar, sumRange, dimNonCoplanar, nonCoplanarDec]
  | succ m ih =>
    rcases Decidable.em (2 * n ≤ m) with hm | hm
    · have hstep : hilbNonCoplanar n (m + 1) = hilbNonCoplanar n m + dimNonCoplanar n (m + 1) := rfl
      rw [hstep, dimNonCoplanar_ge n (m + 1) (by omega)]
      have hev := even_mul_succ n
      have hstepz : (6 : Int) * ((3 * (n * (n + 1) / 2) : Nat) : Int) =
          9 * (n : Int) * ((n : Int) + 1) := by
        have hnat : 6 * (3 * (n * (n + 1) / 2)) = 9 * (n * (n + 1)) := by omega
        have hz : (6 : Int) * ((3 * (n * (n + 1) / 2) : Nat) : Int) =
            9 * ((n : Int) * ((n : Int) + 1)) := by
          have h := congrArg (fun k : Nat => (k : Int)) hnat
          simpa [Int.natCast_add, Int.natCast_mul] using h
        rw [hz, Int.mul_assoc]
      have hih := ih hm
      simp only [Int.natCast_add]
      calc
        (6 : Int) * ((hilbNonCoplanar n m : Int) + ((3 * (n * (n + 1) / 2) : Nat) : Int))
          = (6 : Int) * (hilbNonCoplanar n m : Int) +
            (6 : Int) * ((3 * (n * (n + 1) / 2) : Nat) : Int) := by rw [Int.mul_add]
        _ = (9 * (n : Int) * ((n : Int) + 1) * (m : Int) +
              ((-10) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 13 * (n : Int))) +
            9 * (n : Int) * ((n : Int) + 1) := by rw [hih, hstepz]
        _ = 9 * (n : Int) * ((n : Int) + 1) * ((m : Int) + 1) +
              ((-10) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 13 * (n : Int)) := by
              rw [Int.mul_add (9 * (n : Int) * ((n : Int) + 1)), Int.mul_one, Int.add_right_comm]
    · have hmn : m + 1 = 2 * n := by omega
      rw [hmn]
      have hbase : hilbNonCoplanar n (2 * n) =
          sumRange (2 * n) (fun d => (d + 1) * (d + 2) / 2) + 3 * (n * (n + 1) / 2) := by
        unfold hilbNonCoplanar
        simp only [sumRange]
        congr 1
        · apply sumRange_congr
          intro d hd
          exact dimNonCoplanar_lt n d hd
        · exact dimNonCoplanar_ge n (2 * n) (Nat.le_refl _)
      rw [hbase]
      have htri := sumRange_tri_six (2 * n)
      have hev := even_mul_succ n
      have hnat : 6 * (sumRange (2 * n) (fun d => (d + 1) * (d + 2) / 2) + 3 * (n * (n + 1) / 2)) =
          (2 * n) * (2 * n + 1) * (2 * n + 2) + 9 * (n * (n + 1)) := by omega
      have hz : (6 : Int) * ((sumRange (2 * n) (fun d => (d + 1) * (d + 2) / 2) +
          3 * (n * (n + 1) / 2) : Nat) : Int) =
          (2 * (n : Int)) * (2 * (n : Int) + 1) * (2 * (n : Int) + 2) +
            9 * ((n : Int) * ((n : Int) + 1)) := by
        have h := congrArg (fun k : Nat => (k : Int)) hnat
        simpa [Int.natCast_add, Int.natCast_mul] using h
      rw [hz]
      have h2n : ((2 * n : Nat) : Int) = 2 * (n : Int) := by simp [Int.natCast_mul]
      rw [h2n]
      generalize (n : Int) = t
      have hpow2 : t ^ 2 = t * t := by simp [Int.pow_succ]
      have hpow3 : t ^ 3 = t * t * t := by simp [Int.pow_succ, Int.mul_assoc]
      rw [hpow2, hpow3]
      have hlhs : (2 * t) * (2 * t + 1) * (2 * t + 2) + 9 * (t * (t + 1)) =
          8 * (t * t * t) + 21 * (t * t) + 13 * t := by
        have h1 : (2 * t) * (2 * t + 1) = 4 * (t * t) + 2 * t := by
          rw [Int.mul_add, Int.mul_one]
          have h2 : 2 * t * (2 * t) = 4 * (t * t) := by
            rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2]; rfl
          rw [h2]
        rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
        have h3 : 4 * (t * t) * (2 * t) = 8 * (t * t * t) := by
          rw [Int.mul_assoc, Int.mul_left_comm (t * t) 2 t, ← Int.mul_assoc 4 2, ← Int.mul_assoc]
          change 8 * (t * t) * t = 8 * (t * t * t)
          exact Int.mul_assoc 8 (t * t) t
        have h4 : 4 * (t * t) * 2 = 8 * (t * t) := by
          rw [Int.mul_comm _ 2, ← Int.mul_assoc]; rfl
        have h5 : 2 * t * (2 * t) = 4 * (t * t) := by
          rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2]; rfl
        have h6 : 9 * (t * (t + 1)) = 9 * (t * t) + 9 * t := by
          rw [Int.mul_add, Int.mul_one, Int.mul_add]
        rw [h3, h4, h5, h6]
        omega
      have hrhs : 9 * t * (t + 1) * (2 * t) +
          ((-10) * (t * t * t) + 3 * (t * t) + 13 * t) =
          8 * (t * t * t) + 21 * (t * t) + 13 * t := by
        have h9 : 9 * t * (t + 1) * (2 * t) = 18 * (t * t * t) + 18 * (t * t) := by
          rw [Int.mul_add, Int.mul_one, Int.add_mul]
          have ha : 9 * t * t * (2 * t) = 18 * (t * t * t) := by
            rw [Int.mul_assoc 9 t t, Int.mul_assoc, Int.mul_left_comm (t * t) 2 t,
                ← Int.mul_assoc 9 2, ← Int.mul_assoc]
            change 18 * (t * t) * t = 18 * (t * t * t)
            exact Int.mul_assoc 18 (t * t) t
          have hb : 9 * t * (2 * t) = 18 * (t * t) := by
            rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 9 2]
            rfl
          rw [ha, hb]
        rw [h9]
        omega
      rw [hlhs, hrhs]

private lemma sumRange_coplanar_inner (D k m : Nat) (hkm : k + m ≤ D + 1) :
    2 * sumRange (D + 1) (fun d => if k ≤ d then Nat.min (d - k + 1) m else 0) =
    m * (2 * D + 3 - 2 * k - m) := by
  have haux : ∀ r : Nat,
      2 * sumRange r (fun d => if k ≤ d then Nat.min (d - k + 1) m else 0) =
      if r ≤ k then 0
      else if r ≤ k + m then (r - k) * (r - k + 1)
      else m * (2 * r + 1 - 2 * k - m) := by
    intro r
    induction r with
    | zero => simp [sumRange]
    | succ t ih =>
      simp only [sumRange]
      have hmul : 2 * (sumRange t (fun d => if k ≤ d then Nat.min (d - k + 1) m else 0) +
          (if k ≤ t then Nat.min (t - k + 1) m else 0)) =
          2 * sumRange t (fun d => if k ≤ d then Nat.min (d - k + 1) m else 0) +
          2 * (if k ≤ t then Nat.min (t - k + 1) m else 0) := by omega
      rw [hmul, ih]
      rcases Decidable.em (t + 1 ≤ k) with ht1 | ht1
      · have ht0 : t ≤ k := by omega
        have hnotle : ¬ k ≤ t := by omega
        simp [ht1, ht0, hnotle]
      · have hle : k ≤ t := by omega
        rcases Decidable.em (t + 1 ≤ k + m) with ht2 | ht2
        · have hmin : Nat.min (t - k + 1) m = t - k + 1 := natMin_eq_left (by omega)
          rcases Decidable.em (t ≤ k) with ht0 | ht0
          · have htk : t = k := by omega
            subst htk
            simp [ht1, ht2]
            have hm1 : Nat.min 1 m = 1 := by simp only [Nat.min_def]; split <;> omega
            rw [hm1]
          · have ht0' : t ≤ k + m := by omega
            simp only [ht1, ht2, ht0, ht0', hle, hmin, ↓reduceIte]
            have hsub : t + 1 - k = (t - k) + 1 := by omega
            rw [hsub]
            generalize t - k = s
            have hs2 : s + 1 + 1 = s + 2 := by omega
            rw [hs2]
            calc
              s * (s + 1) + 2 * (s + 1) = (s + 2) * (s + 1) := (Nat.add_mul s 2 (s + 1)).symm
              _ = (s + 1) * (s + 2) := Nat.mul_comm _ _
        · have hmin : Nat.min (t - k + 1) m = m := natMin_eq_right (by omega)
          rcases Decidable.em (t ≤ k) with ht0 | ht0
          · have hm0 : m = 0 := by omega
            subst hm0
            simp [ht1, ht0, hle]
          · by_cases ht0' : t ≤ k + m
            · simp only [ht1, ht2, ht0, ht0', hle, hmin, ↓reduceIte]
              have hsub1 : t - k = m := by omega
              have hsub2 : 2 * (t + 1) + 1 - 2 * k - m = m + 3 := by omega
              rw [hsub1, hsub2]
              calc
                m * (m + 1) + 2 * m = m * (m + 1) + m * 2 := by rw [Nat.mul_comm 2 m]
                _ = m * (m + 3) := (Nat.mul_add m (m + 1) 2).symm
            · simp only [ht1, ht2, ht0, ht0', hle, hmin, ↓reduceIte]
              have hsub : 2 * (t + 1) + 1 - 2 * k - m = (2 * t + 1 - 2 * k - m) + 2 := by omega
              rw [hsub, Nat.mul_add, Nat.mul_comm m 2]
  rw [haux (D + 1)]
  rcases Decidable.em (m = 0) with hm0 | hm0
  · subst hm0
    split
    · simp
    · split
      · omega
      · simp
  · have h1 : ¬ D + 1 ≤ k := by omega
    rcases Decidable.em (D + 1 ≤ k + m) with h2 | h2
    · have heq : D + 1 = k + m := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub1 : D + 1 - k = m := by omega
      have hsub2 : 2 * D + 3 - 2 * k - m = m + 1 := by omega
      rw [hsub1, hsub2]
    · simp only [h1, h2, ↓reduceIte]
      have hsub : 2 * (D + 1) + 1 - 2 * k - m = 2 * D + 3 - 2 * k - m := by omega
      rw [hsub]

private lemma hilbCoplanar_formula (n D : Nat) (h : 3 * n ≤ D) :
    (6 : Int) * (hilbCoplanar n D : Int) =
      9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-12) * (n : Int) ^ 3 + 12 * (n : Int)) := by
  have hswap : hilbCoplanar n D =
      sumRange n (fun k => sumRange (D + 1)
        (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)) := by
    unfold hilbCoplanar dimCoplanar
    exact sumRange_swap (D + 1) n _
  rw [hswap]
  have h2sum : 2 * sumRange n (fun k => sumRange (D + 1)
      (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)) =
      sumRange n (fun k => 3 * (n - k) * (2 * D + 3 - 3 * n + k)) := by
    have hmul_sum : ∀ m : Nat, ∀ f : Nat → Nat,
        2 * sumRange m f = sumRange m (fun k => 2 * f k) := by
      intro m f
      induction m with
      | zero => rfl
      | succ r ih => simp only [sumRange]; omega
    rw [hmul_sum]
    apply sumRange_congr
    intro k hk
    rw [sumRange_coplanar_inner D k (3 * (n - k)) (by omega)]
    have heq : 2 * D + 3 - 2 * k - 3 * (n - k) = 2 * D + 3 - 3 * n + k := by omega
    rw [heq]
  have hrev : ∀ m : Nat, ∀ c : Nat, 3 * m ≤ c →
      3 * sumRange m (fun k => 3 * (m - k) * (c - 3 * m + k)) =
      sumRange m (fun j => 9 * (j + 1) * (c - 2 * m - (j + 1))) := by
    intro m c hmc
    have hstep_sum : ∀ r : Nat, ∀ f : Nat → Nat,
        3 * sumRange r f = sumRange r (fun k => 3 * f k) := by
      intro r f
      induction r with
      | zero => rfl
      | succ t ih => simp only [sumRange]; omega
    rw [hstep_sum]
    have hrev_idx : ∀ r : Nat, ∀ g : Nat → Nat,
        sumRange r (fun k => g (r - 1 - k)) = sumRange r g := by
      intro r
      induction r with
      | zero => intro g; rfl
      | succ t ih =>
        intro g
        have h1 : sumRange (t + 1) (fun k => g (t - k)) =
            sumRange t (fun k => g (t - k)) + g 0 := by
          simp only [sumRange, Nat.sub_self]
        have h2 : sumRange (t + 1) g = g 0 + sumRange t (fun k => g (k + 1)) := by
          clear ih h1
          induction t with
          | zero => simp [sumRange]
          | succ s ihs =>
            simp only [sumRange] at ihs ⊢
            omega
        simp only [Nat.add_sub_cancel]
        rw [h1, h2, Nat.add_comm]
        congr 1
        have h3 : sumRange t (fun k => g (t - k)) =
            sumRange t (fun k => g ((t - 1 - k) + 1)) := by
          apply sumRange_congr
          intro k hk
          congr 1
          omega
        rw [h3]
        exact ih (fun k => g (k + 1))
    have hcongr : sumRange m (fun k => 3 * (3 * (m - k) * (c - 3 * m + k))) =
        sumRange m (fun k => 9 * ((m - 1 - k) + 1) * (c - 2 * m - ((m - 1 - k) + 1))) := by
      apply sumRange_congr
      intro k hk
      have h1 : m - k = (m - 1 - k) + 1 := by omega
      have h2 : c - 3 * m + k = c - 2 * m - ((m - 1 - k) + 1) := by omega
      rw [h1, h2]
      have h3 : 3 * (3 * ((m - 1 - k) + 1) * (c - 2 * m - ((m - 1 - k) + 1))) =
          9 * ((m - 1 - k) + 1) * (c - 2 * m - ((m - 1 - k) + 1)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact h3
    rw [hcongr]
    exact hrev_idx m (fun j => 9 * (j + 1) * (c - 2 * m - (j + 1)))
  have h6nat : 6 * sumRange n (fun k => sumRange (D + 1)
      (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)) =
      sumRange n (fun j => 9 * (j + 1) * (2 * D + 3 - 2 * n - (j + 1))) := by
    have h62 : 6 * sumRange n (fun k => sumRange (D + 1)
        (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)) =
        3 * (2 * sumRange n (fun k => sumRange (D + 1)
        (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0))) := by omega
    rw [h62, h2sum]
    exact hrev n (2 * D + 3) (by omega)
  have hclosed2 : ∀ m : Nat, ∀ B : Nat, m ≤ B →
      (2 : Int) * ((sumRange m (fun j => 9 * (j + 1) * (B - (j + 1))) : Nat) : Int) =
      9 * (m : Int) * ((m : Int) + 1) * (B : Int) -
        3 * (m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) := by
    intro m B hmB
    induction m with
    | zero => simp [sumRange]
    | succ r ih =>
      simp only [sumRange]
      have hih := ih (by omega)
      have hsub : ((B - (r + 1) : Nat) : Int) = (B : Int) - ((r : Int) + 1) := by omega
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_add, hih, hsub]
      change 9 * (r : Int) * ((r : Int) + 1) * (B : Int) -
          3 * (r : Int) * ((r : Int) + 1) * (2 * (r : Int) + 1) +
          2 * (9 * ((r : Int) + 1) * ((B : Int) - ((r : Int) + 1))) =
        9 * ((r : Int) + 1) * ((r : Int) + 1 + 1) * (B : Int) -
          3 * ((r : Int) + 1) * ((r : Int) + 1 + 1) * (2 * ((r : Int) + 1) + 1)
      generalize (r : Int) = t
      generalize (B : Int) = b
      have hterm : 2 * (9 * (t + 1) * (b - (t + 1))) =
          18 * (t + 1) * b - 18 * ((t + 1) * (t + 1)) := by
        rw [Int.mul_sub, Int.mul_sub]
        have hL : 2 * (9 * (t + 1) * b) = 18 * (t + 1) * b := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
        have hR : 2 * (9 * (t + 1) * (t + 1)) = 18 * ((t + 1) * (t + 1)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (2 * 9) (t + 1) (t + 1)]; rfl
        rw [hL, hR]
      rw [hterm]
      have h1 : 9 * t * (t + 1) * b + 18 * (t + 1) * b = 9 * (t + 1) * (t + 2) * b := by
        have ha : 9 * t * (t + 1) * b + 18 * (t + 1) * b = (9 * t + 18) * ((t + 1) * b) := by
          rw [Int.add_mul, Int.mul_assoc (9 * t), Int.mul_assoc 18]
        have hb : 9 * (t + 1) * (t + 2) * b = (9 * (t + 2)) * ((t + 1) * b) := by
          rw [Int.mul_right_comm 9 (t + 1) (t + 2), Int.mul_assoc (9 * (t + 2))]
        rw [ha, hb]
        congr 1
        omega
      have h2 : 3 * t * (t + 1) * (2 * t + 1) + 18 * ((t + 1) * (t + 1)) =
          3 * (t + 1) * (t + 1 + 1) * (2 * (t + 1) + 1) := by
        have ha : 3 * t * (t + 1) * (2 * t + 1) + 18 * ((t + 1) * (t + 1)) =
            (3 * t * (2 * t + 1) + 18 * (t + 1)) * (t + 1) := by
          rw [Int.add_mul (3 * t * (2 * t + 1)), Int.mul_right_comm (3 * t) (t + 1) (2 * t + 1), ← Int.mul_assoc 18]
        have hb : 3 * (t + 1) * (t + 1 + 1) * (2 * (t + 1) + 1) =
            (3 * (t + 2) * (2 * t + 3)) * (t + 1) := by
          have hc1 : t + 1 + 1 = t + 2 := by omega
          have hc2 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
          rw [hc1, hc2, Int.mul_right_comm 3 (t + 1) (t + 2),
              Int.mul_right_comm (3 * (t + 2)) (t + 1) (2 * t + 3)]
        rw [ha, hb]
        congr 1
        have hL : 3 * t * (2 * t + 1) + 18 * (t + 1) = 6 * (t * t) + 21 * t + 18 := by
          rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
          have h6 : 3 * t * (2 * t) = 6 * (t * t) := by
            rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 3 2]; rfl
          rw [h6]; omega
        have hR : 3 * (t + 2) * (2 * t + 3) = 6 * (t * t) + 21 * t + 18 := by
          rw [Int.mul_add 3 t 2, Int.add_mul, Int.mul_add, Int.mul_add]
          have h6 : 3 * t * (2 * t) = 6 * (t * t) := by
            rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc 3 2]; rfl
          rw [h6]; omega
        rw [hL, hR]
      have hcomb : 9 * t * (t + 1) * b - 3 * t * (t + 1) * (2 * t + 1) +
          (18 * (t + 1) * b - 18 * ((t + 1) * (t + 1))) =
          (9 * t * (t + 1) * b + 18 * (t + 1) * b) -
          (3 * t * (t + 1) * (2 * t + 1) + 18 * ((t + 1) * (t + 1))) := by omega
      rw [hcomb, h1, h2]
      have ht2 : t + 1 + 1 = t + 2 := by omega
      rw [ht2]
  have hspec := hclosed2 n (2 * D + 3 - 2 * n) (by omega)
  have h6z : (6 : Int) * ((sumRange n (fun k => sumRange (D + 1)
      (fun d => if k ≤ d then Nat.min (d - k + 1) (3 * (n - k)) else 0)) : Nat) : Int) =
      ((sumRange n (fun j => 9 * (j + 1) * (2 * D + 3 - 2 * n - (j + 1))) : Nat) : Int) := by
    have h := congrArg Int.ofNat h6nat
    simpa [Int.natCast_mul] using h
  rw [h6z]
  have hB : ((2 * D + 3 - 2 * n : Nat) : Int) = 2 * (D : Int) + 3 - 2 * (n : Int) := by omega
  rw [hB] at hspec
  generalize (n : Int) = t at hspec ⊢
  generalize (D : Int) = d at hspec ⊢
  have hpow3 : t ^ 3 = t * t * t := by simp [Int.pow_succ, Int.mul_assoc]
  rw [hpow3]
  have hrhs2 : 9 * t * (t + 1) * (2 * d + 3 - 2 * t) - 3 * t * (t + 1) * (2 * t + 1) =
      2 * (9 * t * (t + 1) * d + ((-12) * (t * t * t) + 12 * t)) := by
    have h1 : 9 * t * (t + 1) * (2 * d + 3 - 2 * t) =
        18 * t * (t + 1) * d + 27 * (t * (t + 1)) - 18 * (t * t * (t + 1)) := by
      have ha : 9 * t * (t + 1) * (2 * d + 3 - 2 * t) =
          9 * t * (t + 1) * (2 * d) + 9 * t * (t + 1) * 3 - 9 * t * (t + 1) * (2 * t) := by
        rw [Int.mul_sub, Int.mul_add]
      rw [ha]
      have hA : 9 * t * (t + 1) * (2 * d) = 18 * t * (t + 1) * d := by
        rw [← Int.mul_assoc, Int.mul_right_comm (9 * t) (t + 1) 2,
            Int.mul_right_comm 9 t 2]; rfl
      have hB' : 9 * t * (t + 1) * 3 = 27 * (t * (t + 1)) := by
        rw [Int.mul_comm _ 3, ← Int.mul_assoc, ← Int.mul_assoc]
        change 27 * t * (t + 1) = 27 * (t * (t + 1))
        exact Int.mul_assoc 27 t (t + 1)
      have hC : 9 * t * (t + 1) * (2 * t) = 18 * (t * t * (t + 1)) := by
        rw [Int.mul_right_comm (9 * t) (t + 1) (2 * t), Int.mul_assoc 9 t (2 * t),
            Int.mul_left_comm t 2 t, ← Int.mul_assoc 9 2]
        change 18 * (t * t) * (t + 1) = 18 * (t * t * (t + 1))
        exact Int.mul_assoc 18 (t * t) (t + 1)
      rw [hA, hB', hC]
    have h2 : 3 * t * (t + 1) * (2 * t + 1) = 6 * (t * t * (t + 1)) + 3 * (t * (t + 1)) := by
      rw [Int.mul_add, Int.mul_one]
      have hA : 3 * t * (t + 1) * (2 * t) = 6 * (t * t * (t + 1)) := by
        rw [Int.mul_right_comm (3 * t) (t + 1) (2 * t), Int.mul_assoc 3 t (2 * t),
            Int.mul_left_comm t 2 t, ← Int.mul_assoc 3 2]
        change 6 * (t * t) * (t + 1) = 6 * (t * t * (t + 1))
        exact Int.mul_assoc 6 (t * t) (t + 1)
      have hB' : 3 * t * (t + 1) = 3 * (t * (t + 1)) := Int.mul_assoc 3 t (t + 1)
      rw [hA, hB']
    have h3 : t * t * (t + 1) = t * t * t + t * t := by rw [Int.mul_add, Int.mul_one]
    have h4 : t * (t + 1) = t * t + t := by rw [Int.mul_add, Int.mul_one]
    have h5 : 2 * (9 * t * (t + 1) * d) = 18 * t * (t + 1) * d := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [h1, h2, h3, h4, Int.mul_add 2, h5]
    omega
  omega

end Part2

end OMA.P_mo_134509

open OMA.S_mo_134509 OMA.P_mo_134509 in
theorem OMA.solution : type_of% @OMA.S_mo_134509.main := by
  refine ⟨?_, nonCoplanarPow_iff, hilbSingleLine_formula, hilbNonCoplanar_formula,
    hilbCoplanar_formula, ?_, ?_⟩
  · intro K F
    exact ⟨part1_add F, part1_mul F,
      fun α i => ⟨part1_branch_surj F α i, part1_branch_ker F α i⟩,
      part1_point_stratum F,
      part1_iso_iff F, part1_global_zero F, part1_global_nonzero F,
      part2_pairwise_inter F⟩
  · intro n D hD
    have hA := hilbNonCoplanar_formula n D (by omega)
    have hB := hilbCoplanar_formula n D hD
    rw [Int.mul_sub, hA, hB]
    omega
  · intro n D hn hD heq
    have hA := hilbNonCoplanar_formula n D (by omega)
    have hB := hilbCoplanar_formula n D hD
    have hdiff : (2 : Int) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + (n : Int) = 0 := by
      have h0 : (6 : Int) * ((hilbNonCoplanar n D : Int) - (hilbCoplanar n D : Int)) = 0 := by
        rw [heq]; omega
      rw [Int.mul_sub, hA, hB] at h0
      omega
    have hn1 : (1 : Int) ≤ (n : Int) := by omega
    have hpos2 : (1 : Int) ≤ (n : Int) ^ 2 := by
      have hmul : (1 : Int) * 1 ≤ (n : Int) * (n : Int) :=
        Int.mul_le_mul hn1 hn1 (by decide) (by omega)
      simpa [Int.pow_succ] using hmul
    have hpos3 : (1 : Int) ≤ (n : Int) ^ 3 := by
      have hmul : (1 : Int) * 1 ≤ (n : Int) ^ 2 * (n : Int) :=
        Int.mul_le_mul hpos2 hn1 (by decide) (by omega)
      simpa [Int.pow_succ] using hmul
    omega

