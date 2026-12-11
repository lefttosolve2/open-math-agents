import OMAStatements.S_mo_250782
import Mathlib
open OMA.S_mo_250782
open scoped BigOperators
namespace OMA.Mo250782
open Polynomial
open scoped Polynomial

private theorem finSum_eq {m : ℕ} (f : Fin m → ℤ) :
    finSumInt f = ∑ i, f i := by
  rw [← List.toFinset_finRange, List.sum_toFinset f (List.nodup_finRange m),
    List.sum_eq_foldl, List.foldl_map]
  rfl

private abbrev Q (n : ℕ) := AdjoinRoot ((X : ℤ[X]) ^ (n + 1))

private noncomputable def qmk (n : ℕ) : ℤ[X] →+* Q n := AdjoinRoot.mk _

private noncomputable def x (n : ℕ) : Q n := qmk n X

private theorem x_nil (n : ℕ) : x n ^ (n + 1) = 0 := by
  rw [x, ← map_pow]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)

private noncomputable def readQ {n : ℕ} (a : Q n) : ChowClass n :=
  fun i => (AdjoinRoot.modByMonicHom (monic_X_pow (n + 1)) a).coeff i.val

private theorem read_mk {n : ℕ} (p : ℤ[X]) (i : Fin (n + 1)) :
    readQ (qmk n p) i = p.coeff i.val := by
  unfold readQ qmk
  rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div, coeff_sub, mul_comm,
    coeff_mul_X_pow', if_neg (by omega : ¬ n + 1 ≤ i.val), sub_zero]

private theorem read_inj {n : ℕ} : Function.Injective (@readQ n) := by
  intro a b hab
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  apply AdjoinRoot.mk_eq_mk.mpr
  rw [X_pow_dvd_iff]
  intro d hd
  have hh := congrFun hab ⟨d, hd⟩
  change readQ (qmk n p) ⟨d, hd⟩ = readQ (qmk n q) ⟨d, hd⟩ at hh
  simpa only [read_mk, coeff_sub, sub_eq_zero] using hh

private noncomputable def writeQ {n : ℕ} (a : ChowClass n) : Q n :=
  qmk n (∑ i : Fin (n + 1), monomial i.val (a i))

private theorem read_write {n : ℕ} (a : Fin (n + 1) → ℤ) : readQ (writeQ a) = a := by
  funext k
  unfold writeQ
  rw [read_mk]
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h))
  · simp

private theorem write_read {n : ℕ} (a : Q n) : writeQ (readQ a) = a :=
  read_inj (read_write _)

private theorem read_mul {n : ℕ} (a b : Q n) :
    readQ (a * b) = chowMul (readQ a) (readQ b) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  funext k
  change readQ (qmk n p * qmk n q) k = _
  unfold chowMul
  rw [← map_mul, read_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  rw [finSum_eq, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]
  simp only [show AdjoinRoot.mk ((X : ℤ[X]) ^ (n + 1)) = qmk n from rfl, read_mk]

private theorem read_one (n : ℕ) : readQ (1 : Q n) = chowOne n := by
  funext k
  rw [← (qmk n).map_one, read_mk, coeff_one]
  rfl

private theorem read_x (n : ℕ) : readQ (x n) = chowH n := by
  funext k
  rw [x, read_mk, coeff_X]
  simp [chowH, eq_comm]

private theorem read_add {n : ℕ} (a b : Q n) :
    readQ (a + b) = chowAdd (readQ a) (readQ b) := by
  funext k
  simp [readQ, chowAdd]

private theorem read_sub {n : ℕ} (a b : Q n) :
    readQ (a - b) = chowSub (readQ a) (readQ b) := by
  funext k
  simp [readQ, chowSub]

private theorem read_int_mul {n : ℕ} (d : ℤ) (a : Q n) :
    readQ ((d : Q n) * a) = chowSmul d (readQ a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  funext k
  change readQ ((d : Q n) * qmk n p) k = d * readQ (qmk n p) k
  rw [← map_intCast (qmk n) d, ← map_mul, read_mk, read_mk, ← C_eq_intCast, coeff_C_mul]
  simp

private theorem read_pow {n : ℕ} (a : Q n) (j : ℕ) :
    readQ (a ^ j) = chowPow (readQ a) j := by
  induction j with
  | zero => simp [chowPow, read_one]
  | succ j ih => rw [pow_succ', read_mul, ih, chowPow]

private theorem read_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Q n)
    (k : Fin (n + 1)) : readQ (∑ j ∈ s, f j) k = ∑ j ∈ s, readQ (f j) k := by
  simp [readQ, map_sum]

private noncomputable def qi (n : ℕ) (d : ℤ) : Q n :=
  ∑ j : Fin (n + 1), (-(d : Q n) * x n) ^ j.val

private theorem qi_mul (n : ℕ) (d : ℤ) :
    (1 + (d : Q n) * x n) * qi n d = 1 := by
  unfold qi
  rw [mul_comm, Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (n + 1), if h : i < n + 1
      then (-(d : Q n) * x n) ^ (⟨i, h⟩ : Fin (n + 1)).val else 0) =
      ∑ i ∈ Finset.range (n + 1), (-(d : Q n) * x n) ^ i := by
    exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)
  rw [hsum, show (1 + (d : Q n) * x n) = 1 - (-(d : Q n) * x n) by ring,
    geom_sum_mul_neg, mul_pow, x_nil, mul_zero, sub_zero]

private theorem read_qi (n : ℕ) (d : ℤ) :
    readQ (qi n d) = chowLinearInv n d := by
  funext k
  rw [qi, read_sum]
  simp only [read_pow]
  unfold chowLinearInv chowUnitInv
  rw [finSum_eq]
  have h : -(d : Q n) * x n = 1 - (1 + (d : Q n) * x n) := by ring
  simp only [h, read_sub, read_add, read_int_mul, read_x, read_one]

private theorem inv_unique {R : Type*} [CommRing R] {a u v : R}
    (hu : a * u = 1) (hv : a * v = 1) : u = v := by
  calc
    u = u * (a * v) := by rw [hv, mul_one]
    _ = (a * u) * v := by ring
    _ = v := by rw [hu, one_mul]

private noncomputable def subQ {n : ℕ} (t : Q n) (ht : t ^ (n + 1) = 0) : Q n →+* Q n :=
  AdjoinRoot.lift (Int.castRingHom _) t (by simpa only [eval₂_X_pow] using ht)

private theorem subQ_x {n : ℕ} (t : Q n) (ht : t ^ (n + 1) = 0) :
    subQ t ht (x n) = t := by simp [subQ, x, qmk]

private theorem write_expr {n : ℕ} (a : ChowClass n) :
    writeQ a = ∑ j : Fin (n + 1), ((a j : ℤ) : Q n) * x n ^ j.val := by
  unfold writeQ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← x]
  congr 1

private theorem qhom_ext {n : ℕ} {R : Type*} [CommRing R] {f g : Q n →+* R}
    (h : f (x n) = g (x n)) (a : Q n) : f a = g a := by
  rw [← write_read a, write_expr]
  simp only [map_sum, map_mul, map_pow, map_intCast, h]

private noncomputable def twistQ (n : ℕ) (d : ℤ) : Q n →+* Q n :=
  subQ (x n * qi n d) (by rw [mul_pow, x_nil, zero_mul])

private theorem twistQ_x (n : ℕ) (d : ℤ) :
    twistQ n d (x n) = x n * qi n d := subQ_x _ _

private theorem read_twist {n : ℕ} (d : ℤ) (a : Q n) :
    readQ (twistQ n d a) = chowTwist n d (readQ a) := by
  funext k
  have ha : twistQ n d a =
      ∑ j : Fin (n + 1), ((readQ a j : ℤ) : Q n) * (x n * qi n d) ^ j.val := by
    conv_lhs => rw [← write_read a]
    rw [write_expr]
    simp only [map_sum, map_mul, map_pow, map_intCast, twistQ_x]
  rw [ha, read_sum]
  unfold chowTwist
  rw [finSum_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [read_int_mul, read_pow, read_mul, read_x, read_qi]
  rfl

private theorem twist_zero {n : ℕ} (a : Q n) : twistQ n 0 a = a := by
  have h := qi_mul n 0
  simp at h
  exact qhom_ext (f := twistQ n 0) (g := RingHom.id (Q n))
    (by simp [twistQ_x, h]) a

private theorem twist_factor (n : ℕ) (a b : ℤ) :
    (1 + (b : Q n) * x n) * (1 + (a : Q n) * (x n * qi n b)) =
      1 + ((a + b : ℤ) : Q n) * x n := by
  calc
    _ = 1 + (b : Q n) * x n +
        (a : Q n) * x n * ((1 + (b : Q n) * x n) * qi n b) := by ring
    _ = _ := by rw [qi_mul, Int.cast_add]; ring

private theorem twist_inv (n : ℕ) (a b : ℤ) :
    qi n b * twistQ n b (qi n a) = qi n (a + b) := by
  have h := congrArg (twistQ n b) (qi_mul n a)
  simp only [map_mul, map_add, map_one, map_intCast, twistQ_x] at h
  apply inv_unique _ (qi_mul n (a + b))
  rw [← twist_factor]
  calc
    _ = ((1 + (b : Q n) * x n) * qi n b) *
        ((1 + (a : Q n) * (x n * qi n b)) * twistQ n b (qi n a)) := by ring
    _ = 1 := by rw [qi_mul, h, one_mul]

private theorem twist_twist {n : ℕ} (a b : ℤ) (z : Q n) :
    twistQ n b (twistQ n a z) = twistQ n (a + b) z := by
  apply qhom_ext (f := (twistQ n b).comp (twistQ n a))
  simp only [RingHom.comp_apply, twistQ_x, map_mul, mul_assoc, twist_inv]

private noncomputable def segQ (n : ℕ) (d : ℤ) : Q n :=
  (d : Q n) * x n * qi n d

private theorem read_seg (n : ℕ) (d : ℤ) :
    readQ (segQ n d) = segreHypersurface n d := by
  unfold segQ segreHypersurface
  rw [read_mul, read_int_mul, read_x, read_qi]

private theorem seg_identity (n : ℕ) (d : ℤ) : segQ n d = 1 - qi n d := by
  have h := qi_mul n d
  rw [add_mul, one_mul] at h
  exact eq_sub_of_add_eq' h

private theorem read_ci (n : ℕ) (ds : List ℤ) :
    readQ ((ds.map (segQ n)).prod) = segreCompleteInt n ds := by
  induction ds with
  | nil => exact read_one n
  | cons d ds ih => simp only [List.map_cons, List.prod_cons, read_mul, read_seg, ih,
      segreCompleteInt]

private theorem linear_one (n : ℕ) (d : ℤ) :
    chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n := by
  have h := congrArg readQ (qi_mul n d)
  rw [read_mul, read_add, read_int_mul, read_one, read_x, read_qi] at h
  exact h

private theorem structure_id {n : ℕ} (a b c : ChowClass n) (d d1 d2 : ℤ) :
    chowMul a b = chowMul b a ∧
    chowMul (chowMul a b) c = chowMul a (chowMul b c) ∧
    chowMul (chowOne n) a = a ∧
    chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n ∧
    chowTwist n 0 a = a ∧
    chowTwist n d2 (chowTwist n d1 a) = chowTwist n (d1 + d2) a ∧
    chowTwist n d (chowMul a b) = chowMul (chowTwist n d a) (chowTwist n d b) := by
  rw [← read_write a, ← read_write b, ← read_write c]
  simp only [← read_one, ← read_mul, ← read_twist]
  exact ⟨congrArg readQ (mul_comm _ _), congrArg readQ (mul_assoc _ _ _),
    congrArg readQ (one_mul _), (by simpa only [read_one] using linear_one n d), congrArg readQ (twist_zero _),
    congrArg readQ (twist_twist d1 d2 _), congrArg readQ (map_mul _ _ _)⟩

private theorem read_residual (n : ℕ) (a b : ℤ) :
    segreHypersurface n (a + b) = aluffiResidual n a (segreHypersurface n b) := by
  unfold aluffiResidual
  rw [← read_seg, ← read_seg, ← read_seg, ← read_qi, ← read_twist, ← read_mul, ← read_add]
  apply congrArg readQ
  rw [seg_identity n (a + b), seg_identity n a, seg_identity n b, map_sub, map_one,
    mul_sub, mul_one, twist_inv n b a, add_comm b a]
  ring

private theorem ci_append (n : ℕ) (a b : List ℤ) :
    segreCompleteInt n (a ++ b) = chowMul (segreCompleteInt n a) (segreCompleteInt n b) ∧
      chowMul (fultonClass (segreCompleteInt n a)) (fultonClass (segreCompleteInt n b)) =
        chowMul (chowTangent n) (fultonClass (segreCompleteInt n (a ++ b))) := by
  simp only [fultonClass, ← read_ci, List.map_append, List.prod_append, ← read_mul]
  constructor
  · trivial
  · rw [← read_write (chowTangent n)]
    simp only [← read_mul]
    congr 1
    ring

private theorem mul0 {n : ℕ} (a b : ChowClass n) :
    chowMul a b 0 = a 0 * b 0 := by
  simp [chowMul, finSum_eq]

private theorem mul1 {n : ℕ} (h : 1 ≤ n) (a b : ChowClass n) :
    chowMul a b ⟨1, by omega⟩ =
      a 0 * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b 0 := by
  simp [chowMul, finSum_eq, Fin.sum_univ_succ]

private theorem mul2 {n : ℕ} (h : 2 ≤ n) (a b : ChowClass n) :
    chowMul a b ⟨2, by omega⟩ =
      a 0 * b ⟨2, by omega⟩ + a ⟨1, by omega⟩ * b ⟨1, by omega⟩ +
        a ⟨2, by omega⟩ * b 0 := by
  simp [chowMul, finSum_eq, Fin.sum_univ_succ, add_assoc]

private theorem linear0 (n : ℕ) (d : ℤ) : chowLinearInv n d 0 = 1 := by
  have hh := congrFun (linear_one n d) 0
  simpa [mul0, chowAdd, chowSmul, chowOne, chowH] using hh

private theorem linear1 (n : ℕ) (hn : 1 ≤ n) (d : ℤ) :
    chowLinearInv n d ⟨1, by omega⟩ = -d := by
  have hh := congrFun (linear_one n d) ⟨1, by omega⟩
  simp [mul1 hn, chowAdd, chowSmul, chowOne, chowH, linear0] at hh
  omega

private theorem hypersurface_difference (n : ℕ) (hn : 2 ≤ n) (d1 d2 : ℤ)
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
      ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) ∧
    segreHypersurface n (d1 + d2) ≠
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2]) := by
  have hc : ∀ (d : ℤ), chowMul (segreHypersurface n d) (chowOne n) = segreHypersurface n d := by
    intro d
    rw [← read_seg, ← read_one, ← read_mul, mul_one]
  have hh : segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2)
        (segreCompleteInt n [d1, d2]) ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) := by
    simp only [naiveIE, chowSub, chowAdd, segreCompleteInt, hc]
    rw [mul2 hn]
    simp [segreHypersurface, mul0, mul1 (by omega : 1 ≤ n), mul2 hn, chowSmul,
      chowH, linear0, linear1 n (by omega : 1 ≤ n)]
    ring
  refine ⟨hh, ?_⟩
  intro h
  rw [h, sub_self] at hh
  exact (mul_ne_zero h1 h2) (by omega)

private def exc {n : ℕ} (a : BlChowClass n) : ChowClass n := fun i =>
  if h : i.val = 0 then a.hPart 0 else a.ePart ⟨i.val - 1, by omega⟩

private theorem exc_zero_idx {n : ℕ} (a : BlChowClass n) :
    exc a 0 = a.hPart 0 := rfl

private theorem exc_succ {n : ℕ} (a : BlChowClass n) (i : Fin n) :
    exc a i.succ = a.ePart i := by
  simp [exc]

private theorem exc_mul {n : ℕ} (a b : BlChowClass n) :
    exc (blMul a b) = chowMul (exc a) (exc b) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [mul0]
    simp only [exc_zero_idx, blMul, mul0]
  · rw [exc_succ]
    unfold chowMul
    rw [finSum_eq, Fin.sum_univ_succ]
    let f : Fin (j.val + 1) → ℤ := fun i =>
      exc a ⟨i.val + 1, by omega⟩ * exc b ⟨j.val + 1 - (i.val + 1), by omega⟩
    change (blMul a b).ePart j = exc a 0 * exc b j.succ + ∑ i, f i
    rw [Fin.sum_univ_castSucc f]
    dsimp only [f]
    dsimp only [blMul]
    rw [finSum_eq]
    simp only [Fin.val_castSucc]
    have hl : ∀ i : Fin j.val, j.val + 1 - (i.val + 1) = j.val - i.val := by
      intro i
      omega
    simp only [hl, Fin.val_last, Nat.sub_self]
    have hmiddle :
        (∑ i : Fin j.val, exc a ⟨i.val + 1, by omega⟩ * exc b ⟨j.val - i.val, by omega⟩) =
        ∑ i : Fin j.val, a.ePart ⟨i.val, by omega⟩ * b.ePart ⟨j.val - 1 - i.val, by omega⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [exc, dif_neg (by omega : i.val + 1 ≠ 0),
        dif_neg (by omega : j.val - i.val ≠ 0)]
      congr 2
      apply Fin.ext
      change j.val - i.val - 1 = j.val - 1 - i.val
      omega
    change _ = exc a 0 * exc b j.succ + (_ + exc a j.succ * exc b 0)
    rw [exc_zero_idx, exc_succ, exc_succ, exc_zero_idx, hmiddle]
    change a.hPart 0 * b.ePart j + a.ePart j * b.hPart 0 + _ = _
    abel

private theorem exc_one (n : ℕ) : exc (blOne n) = chowOne n := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [exc_succ, blOne, chowOne]

private theorem exc_E (n : ℕ) : exc (blE n) = chowH n := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [exc_succ, blE, chowH]

private theorem exc_smul {n : ℕ} (d : ℤ) (a : BlChowClass n) :
    exc (blSmul d a) = chowSmul d (exc a) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [exc_succ, blSmul, chowSmul]

private theorem exc_sub {n : ℕ} (a b : BlChowClass n) :
    exc (blSub a b) = chowSub (exc a) (exc b) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [exc_succ, blSub, chowSub]

private theorem exc_add {n : ℕ} (a b : BlChowClass n) :
    exc (blAdd a b) = chowAdd (exc a) (exc b) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [exc_succ, blAdd, chowAdd]

private theorem exc_pow {n : ℕ} (a : BlChowClass n) (j : ℕ) :
    exc (blPow a j) = chowPow (exc a) j := by
  induction j with
  | zero => exact exc_one n
  | succ j ih => rw [blPow, chowPow, exc_mul, ih]

private theorem exc_inv (n : ℕ) (d : ℤ) :
    exc (blLinearEInv n d) = chowLinearInv n d := by
  have he (j : Fin (n + 1)) :
      exc (blPow (blSub (blOne n) (blAdd (blOne n) (blSmul d (blE n)))) j.val) =
        chowPow (chowSub (chowOne n) (chowAdd (chowOne n) (chowSmul d (chowH n)))) j.val := by
    rw [exc_pow, exc_sub, exc_add, exc_one, exc_smul, exc_E]
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact congrArg finSumInt (funext fun j => congrFun (he j) 0)
  · exact congrArg finSumInt (funext fun j => congrFun (he j) i.succ)

private theorem chow_zero_mul {n : ℕ} (a : ChowClass n) :
    chowMul (chowZero n) a = chowZero n := by
  funext k
  simp [chowMul, chowZero, finSum_eq]

private theorem bl_mul_zero {n : ℕ} (a : BlChowClass n) : blMul a (blZero n) = blZero n := by
  have h : chowMul a.hPart (chowZero n) = chowZero n := by
    rw [(structure_id a.hPart (chowZero n) a.hPart 0 0 0).1, chow_zero_mul]
  simp [blMul, blZero, h, chowZero, finSum_eq]

private theorem bl_twist_zero (n : ℕ) (d : ℤ) : blTwistE n d (blZero n) = blZero n := by
  simp [blTwistE, blZero, blSmul, chowSmul, chowZero, finSum_eq]
  rfl

private theorem bl_add_zero {n : ℕ} (a : BlChowClass n) : blAdd a (blZero n) = a := by
  have h : chowAdd a.hPart (chowZero n) = a.hPart := by
    funext k
    exact add_zero _
  cases a
  simp [blAdd, blZero, h]

private theorem read_x_pow (n j : ℕ) (k : Fin (n + 1)) :
    readQ (x n ^ j) k = if k.val = j then 1 else 0 := by
  rw [x, ← map_pow, read_mk, coeff_X_pow]

private theorem qi_coeff (n : ℕ) (d : ℤ) (k : Fin (n + 1)) :
    readQ (qi n d) k = (-d) ^ k.val := by
  rw [qi, read_sum]
  simp only [mul_pow, ← Int.cast_neg, ← Int.cast_pow]
  simp only [read_int_mul, chowSmul, read_x_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h.symm))
  · simp

private theorem read_shift {n : ℕ} (r : Q n) (j : ℕ) (k : Fin (n + 1)) :
    readQ (r * x n ^ j) k =
      if h : j ≤ k.val then readQ r ⟨k.val - j, by omega⟩ else 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  change readQ (qmk n p * x n ^ j) k = _
  rw [x, ← map_pow, ← map_mul, read_mk, coeff_mul_X_pow']
  split <;> simp only [show AdjoinRoot.mk ((X : ℤ[X]) ^ (n + 1)) = qmk n from rfl, read_mk]

private theorem read_pow_at_zero {n : ℕ} (r : Q n) (j : ℕ) :
    readQ (r ^ j) 0 = (readQ r 0) ^ j := by
  induction j with
  | zero => simp [read_one, chowOne]
  | succ j ih => rw [pow_succ, read_mul, mul0, ih, pow_succ]

private theorem point_blowup (n : ℕ) (hn : 1 ≤ n) :
    blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1) := by
  obtain _ | m := n
  · omega
  let s := blMul (blSmul 1 (blE (m + 1))) (blLinearEInv (m + 1) 1)
  have he : exc s = readQ (segQ (m + 1) 1) := by
    unfold s
    rw [exc_mul, exc_smul, exc_E, exc_inv, read_seg, segreHypersurface]
  have hh : s.hPart = chowZero (m + 1) := by
    change chowMul (chowSmul 1 (chowZero (m + 1))) _ = _
    rw [show chowSmul 1 (chowZero (m + 1)) = chowZero (m + 1) by rfl, chow_zero_mul]
  unfold blResidualSegre
  change blPushforward (blAdd s (blMul _ (blTwistE _ _ (blZero _)))) = _
  rw [bl_twist_zero, bl_mul_zero, bl_add_zero, ← read_ci, List.map_replicate, List.prod_replicate]
  funext k
  change (if k.val = m + 1 then s.hPart k + (-1 : ℤ) ^ m * s.ePart ⟨m, by omega⟩
      else s.hPart k) = _
  rw [hh]
  have ht : s.ePart ⟨m, by omega⟩ = (-1 : ℤ) ^ m := by
    rw [← exc_succ, he]
    simp only [segQ, Int.cast_one, one_mul]
    have hpos : 1 ≤ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ.val := by simp
    rw [mul_comm, ← pow_one (x (m + 1)), read_shift, dif_pos hpos, qi_coeff]
    simp
  rw [ht]
  simp only [segQ, Int.cast_one, one_mul, mul_pow, chowZero, zero_add]
  rw [mul_comm (x (m + 1) ^ (m + 1)), read_shift]
  by_cases hk : k.val = m + 1
  · rw [if_pos hk, dif_pos (by omega)]
    have hi : (⟨k.val - (m + 1), by omega⟩ : Fin (m + 2)) = 0 :=
      Fin.ext (by simp [hk])
    rw [hi, read_pow_at_zero, qi_coeff]
    simp only [Fin.val_zero, pow_zero, one_pow, ← mul_pow]
    norm_num
  · rw [if_neg hk, dif_neg (by omega)]

end OMA.Mo250782

open OMA.Mo250782 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_250782.main := by
  refine ⟨fun _ a b c d d1 d2 => structure_id a b c d d1 d2, ?_, ?_,
    hypersurface_difference, ?_, read_residual, ci_append, point_blowup, ?_⟩
  · have h : chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1]) ≠
        segreCompleteInt 3 [1, 2] := by
      intro he
      exact (by decide +kernel : chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1])
          (3 : Fin 4) ≠ segreCompleteInt 3 [1, 2] (3 : Fin 4))
        (congrFun he (3 : Fin 4))
    exact ⟨h, fun ⟨_, h1, h2⟩ => h (h1.symm.trans h2)⟩
  · dsimp only
    refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
    · intro he
      exact (by decide +kernel : segreHypersurface 2 2 (2 : Fin 3) ≠
        naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1)
          (segreCompleteInt 2 [1, 1]) (2 : Fin 3)) (congrFun he (2 : Fin 3))
    · funext i
      fin_cases i <;> decide +kernel
  · dsimp only
    refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro he
    exact (by decide +kernel : segreCompleteInt 3 [1, 3] (3 : Fin 4) ≠
      blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) (3 : Fin 4))
      (congrFun he (3 : Fin 4))
  · dsimp only
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    funext i
    fin_cases i <;> decide +kernel
