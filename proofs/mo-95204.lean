import OMAStatements.S_mo_95204
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

open OMA.S_mo_95204 Finset Polynomial
open scoped BigOperators

namespace OMA.P_mo_95204

variable {d n : Nat}

local instance totalGroup (S : ProjectiveChowSystem d) : AddCommGroup (TotalCycle S) :=
  inferInstanceAs (AddCommGroup (∀ k : Fin (d + 1), S.A k.val))

lemma scale_eq {G : Type} [AddCommGroup G] (m : Int) (x : G) : intScale m x = m • x := by
  have h (a : Nat) : natScale a x = a • x := by
    induction a with
    | zero => simp [natScale]
    | succ a ih => rw [natScale, ih, succ_nsmul]
  cases m <;> simp [intScale, h]

lemma c1_zero (S : ProjectiveChowSystem d) (k : Nat) : S.c1 k 0 = 0 := by
  simpa using (S.c1_add k 0 0).symm

def lower (S : ProjectiveChowSystem d) : AddMonoid.End (TotalCycle S) :=
  { toFun := hMap S
    map_zero' := by
      funext k
      change (if hk : k.val + 1 < d + 1 then S.c1 k.val 0 else 0) = 0
      split <;> first | exact c1_zero S _ | rfl
    map_add' := by
      intro x y
      funext k
      change hMap S (totalAdd S x y) k = hMap S x k + hMap S y k
      by_cases hk : k.val + 1 < d + 1
      · simpa only [hMap, dif_pos hk, totalAdd] using
          S.c1_add k.val (x ⟨k.val + 1, hk⟩) (y ⟨k.val + 1, hk⟩)
      · simp only [hMap, dif_neg hk, add_zero] }

@[local simp] lemma lower_pow (S : ProjectiveChowSystem d) (j : Nat) (x : TotalCycle S) :
    (lower S ^ j) x = hPow S j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    change hMap S ((lower S ^ j) x) = _
    rw [ih, hPow]

lemma pow_above (S : ProjectiveChowSystem d) (j : Nat) (x : TotalCycle S)
    (k : Fin (d + 1)) (hk : d < k.val + j) : hPow S j x k = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    simp only [hPow, hMap]
    split
    · rw [ih _ (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)]
      exact c1_zero S k.val
    · rfl

lemma nil (S : ProjectiveChowSystem d) : lower S ^ (d + 1) = 0 := by
  apply AddMonoidHom.ext
  intro x
  funext k
  exact (congrFun (lower_pow S (d + 1) x) k).trans (pow_above S _ x k (by omega))

lemma off_diag (S : ProjectiveChowSystem d) (j : Nat) (k : Fin (d + 1))
    (hk : k.val + j ≠ d) : hPow S j (fundTotal S) k = 0 := by
  induction j generalizing k with
  | zero => simp [hPow, fundTotal, show k.val ≠ d by simpa using hk]
  | succ j ih =>
    simp only [hPow, hMap]
    split
    · rw [ih _ (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)]
      exact c1_zero S k.val
    · rfl

lemma coord_cast (S : ProjectiveChowSystem d) (x : TotalCycle S)
    {a b : Nat} (e : a = b) (ha : a < d + 1) (hb : b < d + 1) :
    (e ▸ x ⟨a, ha⟩ : S.A b) = x ⟨b, hb⟩ := by subst b; rfl

lemma diagonal (S : ProjectiveChowSystem d) (j : Nat) (hj : j ≤ d) :
    hPow S j (fundTotal S) ⟨d - j, by omega⟩ = S.iterC1Fund j hj := by
  induction j with
  | zero => simp [hPow, fundTotal, S.iterC1Fund_zero]
  | succ j ih =>
    have e : d - j = d - (j + 1) + 1 := by omega
    have hb : d - (j + 1) + 1 < d + 1 := by omega
    rw [hPow, hMap, dif_pos hb, S.iterC1Fund_succ]
    rw [← coord_cast S (hPow S j (fundTotal S)) e (by omega) hb, ih (by omega)]

def degreeZero (S : ProjectiveChowSystem d) : TotalCycle S →+ Int :=
  { toFun := fun x => S.deg (x ⟨0, by omega⟩)
    map_add' := fun x y => S.deg_add _ _
    map_zero' := by
      change S.deg 0 = 0
      simpa using (S.deg_add 0 0).symm }

lemma degree_zero (S : ProjectiveChowSystem d) : degreeZero S (totalZero S) = 0 :=
  (degreeZero S).map_zero

lemma degree_top (S : ProjectiveChowSystem d) :
    degreeZero S (hPow S d (fundTotal S)) =
      S.deg (Nat.sub_self d ▸ S.iterC1Fund d (Nat.le_refl d)) := by
  change S.deg (hPow S d (fundTotal S) ⟨0, _⟩) = _
  rw [← coord_cast S (hPow S d (fundTotal S)) (Nat.sub_self d) (by omega) (by omega),
    diagonal]

lemma torsion (S : ProjectiveChowSystem d) (j : Nat) (hj : j ≤ d) (m : Int)
    (he : m • hPow S j (fundTotal S) = 0) : m = 0 := by
  have h := congrArg (fun x => degreeZero S ((lower S ^ (d - j)) x)) he
  change degreeZero S ((lower S ^ (d - j)) (m • hPow S j (fundTotal S))) =
    degreeZero S ((lower S ^ (d - j)) 0) at h
  rw [map_zsmul, map_zsmul, map_zero, map_zero, ← lower_pow S j] at h
  change m • degreeZero S ((lower S ^ (d - j) * lower S ^ j) (fundTotal S)) = 0 at h
  rw [← pow_add, Nat.sub_add_cancel hj, lower_pow, zsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt ((degree_top S).trans_gt S.deg_pos))

lemma int_sum (m : Nat) (f : Nat → Int) : sumInt m f = ∑ i ∈ range m, f i := by
  induction m <;> simp_all [sumInt, sum_range_succ]

lemma total_sum (S : ProjectiveChowSystem d) (m : Nat) (f : Nat → TotalCycle S) :
    sumTotal S m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTotal, sum_range_succ, ih]; rfl

noncomputable def poly (P : TruncPoly d) : Polynomial Int := ofFn (d + 1) P

lemma poly_coeff (P : TruncPoly d) {i : Nat} (hi : i < d + 1) :
    (poly P).coeff i = P ⟨i, hi⟩ := ofFn_coeff_eq_val_of_lt _ hi

def evaluate (S : ProjectiveChowSystem d) : Polynomial Int →+* AddMonoid.End (TotalCycle S) :=
  eval₂RingHom' (Int.castRingHom _) (lower S) (fun a => Int.cast_commute a _)

lemma eval_sum (S : ProjectiveChowSystem d) (p : Polynomial Int) :
    evaluate S p = ∑ j ∈ range (d + 1), (p.coeff j : AddMonoid.End (TotalCycle S)) * lower S ^ j := by
  let b := max (d + 1) (p.natDegree + 1)
  change p.eval₂ (Int.castRingHom _) (lower S) = _
  rw [eval₂_eq_sum_range' _ (n := b) (by dsimp [b]; omega)]
  symm
  apply sum_subset (range_mono (by dsimp [b]; omega))
  intro j _ hj
  rw [pow_eq_zero_of_le (Nat.le_of_not_lt (fun h => hj (mem_range.mpr h))) (nil S), mul_zero]

lemma eval_apply (S : ProjectiveChowSystem d) (p : Polynomial Int) (x : TotalCycle S) :
    evaluate S p x = ∑ j ∈ range (d + 1), p.coeff j • hPow S j x := by
  rw [eval_sum]
  refine (AddMonoidHom.finsetSum_apply (fun j =>
    (p.coeff j : AddMonoid.End (TotalCycle S)) * lower S ^ j) (range (d + 1)) x).trans ?_
  apply sum_congr rfl
  intro i _
  change (↑(p.coeff i) : AddMonoid.End (TotalCycle S)) ((lower S ^ i) x) = _
  rw [AddMonoid.End.intCast_apply, lower_pow]

lemma eval_eq (S : ProjectiveChowSystem d) (P : TruncPoly d) (x : TotalCycle S) :
    evalOp S P x = evaluate S (poly P) x := by
  rw [evalOp, total_sum, eval_apply]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [dif_pos h, poly_coeff P h]
  funext k
  exact scale_eq _ _

lemma eval_ext (S : ProjectiveChowSystem d) {p q : Polynomial Int}
    (h : ∀ k < d + 1, p.coeff k = q.coeff k) : evaluate S p = evaluate S q := by
  rw [eval_sum, eval_sum]
  exact sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

lemma eval_inj (S : ProjectiveChowSystem d) (P Q : TruncPoly d)
    (he : evalOp S P (fundTotal S) = evalOp S Q (fundTotal S)) : P = Q := by
  rw [eval_eq, eval_eq, eval_apply, eval_apply] at he
  funext j
  apply sub_eq_zero.mp
  apply torsion S j.val (by omega)
  funext k
  by_cases hk : k.val + j.val = d
  · have only_j (R : TruncPoly d) :
        (∑ i ∈ range (d + 1), (poly R).coeff i • hPow S i (fundTotal S)) k =
          R j • hPow S j.val (fundTotal S) k := by
      let coord : TotalCycle S →+ S.A k.val :=
        { toFun := fun v => v k, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change coord (∑ i ∈ range (d + 1), (poly R).coeff i • hPow S i (fundTotal S)) = _
      rw [map_sum]
      change (∑ i ∈ range (d + 1), (poly R).coeff i • hPow S i (fundTotal S) k) = _
      rw [sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
      · rw [poly_coeff R j.isLt]
      · intro i _ hi
        rw [off_diag S i k (by omega), smul_zero]
    have hh := congrFun he k
    rw [only_j P, only_j Q] at hh
    change (P j - Q j) • hPow S j.val (fundTotal S) k = 0
    rw [sub_smul, hh, sub_self]
  · change (P j - Q j) • hPow S j.val (fundTotal S) k = 0
    rw [off_diag S j.val k hk, smul_zero]

lemma eval_one (S : ProjectiveChowSystem d) (x : TotalCycle S) : evalOp S tpOne x = x := by
  rw [eval_eq, eval_ext S (q := 1), map_one]
  · rfl
  · intro k hk
    rw [poly_coeff _ hk]; simp [tpOne, coeff_one, eq_comm]

lemma eval_t (S : ProjectiveChowSystem d) (x : TotalCycle S) : evalOp S tpT x = hMap S x := by
  rw [eval_eq, eval_ext S (q := X)]
  · change eval₂ (Int.castRingHom _) (lower S) X x = _
    rw [eval₂_X]
    rfl
  · intro k hk
    rw [poly_coeff _ hk]; simp [tpT, coeff_X, eq_comm]

lemma eval_add (S : ProjectiveChowSystem d) (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpAdd P Q) x = totalAdd S (evalOp S P x) (evalOp S Q x) := by
  simp only [eval_eq]
  rw [eval_ext S (q := poly P + poly Q), map_add]
  · rfl
  · intro i hi
    rw [poly_coeff _ hi, coeff_add, poly_coeff P hi, poly_coeff Q hi]
    rfl

lemma eval_mul (S : ProjectiveChowSystem d) (P Q : TruncPoly d) (x : TotalCycle S) :
    evalOp S (tpMul P Q) x = evalOp S P (evalOp S Q x) := by
  simp only [eval_eq]
  rw [eval_ext S (q := poly P * poly Q), map_mul]
  · rfl
  · intro k hk
    rw [poly_coeff _ hk, coeff_mul]
    change sumInt (k + 1) (fun i =>
      if hi : i < d + 1 then if hki : k - i < d + 1 then P ⟨i, hi⟩ * Q ⟨k - i, hki⟩ else 0 else 0) = _
    rw [int_sum, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (poly P).coeff i * (poly Q).coeff j)]
    apply sum_congr rfl
    intro i hi
    have hi' : i < d + 1 := by have := mem_range.mp hi; omega
    have hki : k - i < d + 1 := by omega
    rw [poly_coeff P hi', poly_coeff Q hki, dif_pos hi', dif_pos hki]

variable {S : ProjectiveChowSystem d} {T : ProjectiveChowSystem n} {hdn : d ≤ n}

lemma push_zero (F : ProperPushforward hdn S T) (k : Nat) : F.push k 0 = 0 := by
  simpa using (F.push_add k 0 0).symm

def pushHom (F : ProperPushforward hdn S T) : TotalCycle S →+ TotalCycle T :=
  { toFun := pushTotal F
    map_zero' := by
      funext k
      change (if hh : k.val < d + 1 then F.push k.val 0 else 0) = 0
      split <;> first | exact push_zero F _ | rfl
    map_add' := by
      intro x y
      funext k
      change pushTotal F (totalAdd S x y) k = pushTotal F x k + pushTotal F y k
      by_cases hh : k.val < d + 1
      · simpa only [pushTotal, dif_pos hh, totalAdd] using
          F.push_add k.val (x ⟨k.val, hh⟩) (y ⟨k.val, hh⟩)
      · simp only [pushTotal, dif_neg hh, add_zero] }

lemma push_at (F : ProperPushforward hdn S T) (x : TotalCycle S) (k : Fin (n + 1)) :
    pushHom F x k = if hk : k.val < d + 1 then F.push k.val (x ⟨k.val, hk⟩) else 0 := rfl

lemma push_power (F : ProperPushforward hdn S T) (j : Nat) (x : TotalCycle S) :
    pushHom F (hPow S j x) = hPow T j (pushHom F x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh (y : TotalCycle S) : pushHom F (hMap S y) = hMap T (pushHom F y) := by
      funext k
      simp only [push_at, hMap]
      split_ifs <;> try omega
      all_goals first | exact F.push_c1 _ _ | simp only [push_zero, c1_zero] | rfl
    rw [hPow, hPow, hh, ih]

lemma push_eval (F : ProperPushforward hdn S T) (P : TruncPoly d) (x : TotalCycle S) :
    pushTotal F (evalOp S P x) = evalOp T (padPoly P) (pushTotal F x) := by
  change pushHom F (evalOp S P x) = evalOp T (padPoly P) (pushHom F x)
  simp only [eval_eq, eval_apply, map_sum, map_zsmul, push_power]
  symm
  calc
    _ = ∑ i ∈ range (d + 1), (poly (padPoly (n := n) P)).coeff i • hPow T i (pushHom F x) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hn
      rw [poly_coeff _ (mem_range.mp hi)]
      simp [padPoly, show ¬ i < d + 1 from fun h => hn (mem_range.mpr h)]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      have h' : i < n + 1 := by omega
      rw [poly_coeff _ h', poly_coeff _ h]
      simp [padPoly, h]

lemma cast_constant {G : Type} {i j : Nat} (a : G) (e : i = j) :
    Eq.ndrec (motive := fun _ => G) a e = a := by cases e; rfl

def constantSystem {G : Type} [AddCommGroup G] (a : G) (c : G →+ G) (g : G →+ Int)
    (hc : c a = a) (hg : 0 < g a) (d : Nat) : ProjectiveChowSystem d where
  A := fun _ => G
  instA := fun _ => inferInstance
  fund := a
  c1 := fun _ => c
  c1_add := fun _ => c.map_add
  deg := g
  deg_add := g.map_add
  iterC1Fund := fun _ _ => a
  iterC1Fund_zero := rfl
  iterC1Fund_succ := fun _ _ => by simpa only [eq_rec_constant] using hc.symm
  deg_pos := by
    change 0 < g (Eq.ndrec (motive := fun _ => G) a (Nat.sub_self d))
    rwa [cast_constant]

lemma constant_degree {G : Type} [AddCommGroup G] (a : G) (c : G →+ G) (g : G →+ Int)
    (hc : c a = a) (hg : 0 < g a) (d : Nat) :
    let S := constantSystem a c g hc hg d
    S.deg (hPow S d (fundTotal S) ⟨0, Nat.zero_lt_succ d⟩) = g a := by
  intro S
  change degreeZero S (hPow S d (fundTotal S)) = g a
  rw [degree_top]
  change g (Eq.ndrec (motive := fun _ => G) a (Nat.sub_self d)) = g a
  rw [cast_constant]

def quadMap : (Int × Int) →+ (Int × Int) :=
  { toFun := fun x => (x.1, 0)
    map_zero' := rfl
    map_add' := fun x y => by simp }

end OMA.P_mo_95204

open OMA.P_mo_95204

theorem OMA.solution : type_of% @OMA.S_mo_95204.main := by
  refine ⟨fun d S => ⟨?_, ?_, eval_one S, eval_t S, eval_add S, eval_mul S,
    fun P Q h => eval_inj S P Q (h _), eval_inj S, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    rw [← lower_pow, nil]
    rfl
  · intro he
    exact (ne_of_gt ((degree_top S).trans_gt S.deg_pos)) ((congrArg (degreeZero S) he).trans (degree_zero S))
  · intro j m h
    apply torsion S j.val (by omega) m
    funext k
    exact (scale_eq m _).symm.trans (congrFun h k)
  · intro d n hdn S T F
    exact ⟨push_eval F, by rw [F.push_deg]; exact (degree_top S).trans_gt S.deg_pos⟩
  · let g := AddMonoidHom.fst Int Int
    have hg : 0 < g (2, 0) := by decide
    let S := constantSystem (2, 0) quadMap g rfl hg 2
    refine ⟨S, constant_degree (2, 0) quadMap g rfl hg 2, ⟨(0, 1), ?_, rfl⟩,
      fun P Q h => eval_inj S P Q (h _)⟩
    change ((0, 1) : Int × Int) ≠ 0
    decide
  · intro d
    let g := AddMonoidHom.id Int
    have hg : 0 < g 1 := by decide
    let S := constantSystem 1 g g rfl hg d
    exact ⟨S, constant_degree 1 g g rfl hg d, fun P Q h => eval_inj S P Q (h _)⟩
