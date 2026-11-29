import OMAStatements.S_mo_115457
import Mathlib


open Finset
open scoped BigOperators
namespace OMA.S_mo_115457

private def sg (b : Fin 2) : ℝ := if b = 0 then 1 else -1
private def lin {m} (a : Fin m → Fin 2) (w : Fin m → Fin 2) : ℝ :=
  ∑ j, sg (a j) * sg (w j)

private lemma extend {m} (a : Fin (m+1) → Fin 2) (F : ℝ → ℝ) :
    ∑ w : Fin (m+1) → Fin 2, F (lin a w) =
    ∑ w : Fin m → Fin 2, (F (lin (a ∘ Fin.succ) w + 1) +
      F (lin (a ∘ Fin.succ) w - 1)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)
  rw [← e.sum_comp (fun w => F (lin a w)), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro w _
  rw [Fin.sum_univ_two]
  simp only [lin, e, Fin.sum_univ_succ (n := m), Fin.consEquiv_apply, Fin.cons_zero,
    Fin.cons_succ, Function.comp_apply]
  have H (x : ℝ) (b : Fin 2) :
      F (sg b * sg 0 + x) + F (sg b * sg 1 + x) = F (x+1) + F (x-1) := by
    fin_cases b <;> simp [sg, add_comm, sub_eq_add_neg]
  exact H _ _

private lemma moments {m} (a : Fin m → Fin 2) :
    (∑ w : Fin m → Fin 2, lin a w ^ 2) = 2^m * (m : ℝ) ∧
    (∑ w : Fin m → Fin 2, lin a w ^ 4) ≤ 2^m * (3 * (m : ℝ)^2) := by
  induction m with
  | zero => simp [lin]
  | succ m ih =>
    obtain ⟨H2,H4⟩ := ih (a ∘ Fin.succ)
    have C : (∑ _ : Fin m → Fin 2, (2 : ℝ)) = 2^m * 2 := by simp
    constructor
    · rw [extend a (fun x => x^2)]
      calc
        _ = ∑ w : Fin m → Fin 2, (2*lin (a ∘ Fin.succ) w ^ 2+2) := by
          apply sum_congr rfl
          intro w _
          ring
        _ = _ := by rw [sum_add_distrib,← mul_sum,H2,C,Nat.cast_succ,pow_succ]; ring
    · rw [extend a (fun x => x^4)]
      calc
        _ = ∑ w : Fin m → Fin 2, (2*lin (a ∘ Fin.succ) w^4+12*lin (a ∘ Fin.succ) w^2+2) := by
          apply sum_congr rfl
          intro w _
          ring
        _ = 2*(∑ w : Fin m → Fin 2, lin (a ∘ Fin.succ) w^4)+12*(2^m*(m:ℝ))+2^m*2 := by
          rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,H2,C]
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left H4 (show (0 : ℝ) ≤ 2 by norm_num)
          rw [Nat.cast_succ,pow_succ]
          nlinarith only [H,show (0 : ℝ) ≤ 2 ^ m by positivity]

private lemma absMoment {m} (a : Fin m → Fin 2) (hm : 0 < m) :
    2^m * (Real.sqrt m / 2) ≤ ∑ w : Fin m → Fin 2, |lin a w| := by
  let t := Real.sqrt (m : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have ht2 : t^2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  let T := 2*t
  have hT : 0 < T := by dsimp [T]; positivity
  have P (x : ℝ) : 3*T^2*x^2 - x^4 ≤ 2*T^3*|x| := by
    have H := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-T)))
      (show 0 ≤ |x|+2*T by positivity)
    have E : |x|^4 = x^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    calc
      3*T^2*x^2-x^4 = 3*T^2*|x|^2-|x|^4 := by rw [sq_abs,E]
      _ ≤ _ := by linarith only [show |x| * (|x|-T)^2 * (|x|+2*T) =
          2*T^3*|x|-(3*T^2*|x|^2-|x|^4) by ring, H]
  obtain ⟨H2,H4⟩ := moments a
  have H := sum_le_sum (s := (univ : Finset (Fin m → Fin 2))) (fun w _ => P (lin a w))
  simp only [sum_sub_distrib, ← mul_sum,H2] at H
  have hmul := mul_nonneg (show (0 : ℝ) ≤ 2^m by positivity) (sq_nonneg (m : ℝ))
  apply le_of_mul_le_mul_left _ (show 0 < 2*T^3 by positivity)
  calc
    2*T^3 * (2^m * (t/2)) ≤ 3*T^2 * (2^m * m) - 2^m * (3*(m : ℝ)^2) := by
      dsimp [T]
      calc
        _ = 2^m * (8 * (t^2)^2) := by ring
        _ ≤ 2^m * (9 * (t^2)^2) := by
          rw [ht2]
          nlinarith only [hmul]
        _ = _ := by rw [← ht2]; ring
    _ ≤ _ := by linarith

private noncomputable def entry {n} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := by
  classical
  exact if G.Adj i j then 1 else -1

private noncomputable def rect {n} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n)) : ℝ := ∑ i ∈ S, ∑ j ∈ T, entry G i j

private lemma rect_comm {n} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    rect G S T = rect G T S := by
  unfold rect
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j
  · simp [entry,h,h.symm]
  · simp [entry,h, show ¬ G.Adj j i from fun q => h q.symm]

private lemma rect_add₁ {n} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (h : Disjoint S T) (U : Finset (Fin n)) :
    rect G (S ∪ T) U = rect G S U + rect G T U := sum_union h

private lemma rect_add₂ {n} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {T U : Finset (Fin n)} (h : Disjoint T U) :
    rect G S (T ∪ U) = rect G S T + rect G S U := by
  rw [rect_comm G S,rect_add₁ G h,rect_comm G T,rect_comm G U]

private lemma cut_id {n} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    rect G S (univ \ S) = 2 * (cut G S - (S.card : ℝ) * (n-S.card : ℕ) / 2) := by
  classical
  have E (i j) : entry G i j = 2 * (if G.Adj i j then (1:ℝ) else 0) - 1 := by
    by_cases h : G.Adj i j <;> simp [entry,h] <;> norm_num
  simp only [rect,cut,E,sum_sub_distrib,← mul_sum,sum_const, nsmul_eq_mul, mul_one,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
  ring

private lemma rect_le {n} (G : SimpleGraph (Fin n)) (D : ℝ)
    (H : ∀ S, |rect G S (univ \ S)| < D) (S T : Finset (Fin n)) (h : Disjoint S T) :
    |rect G S T| < 3*D/2 := by
  let U := univ \ (S ∪ T)
  have su : Disjoint S U := disjoint_sdiff.mono_left subset_union_left
  have tu : Disjoint T U := disjoint_sdiff.mono_left subset_union_right
  have E : univ \ S = T ∪ U := by
    ext i
    simp only [U,mem_sdiff,mem_union,mem_univ,true_and]
    have HH := fun (hi : i ∈ S) (hj : i ∈ T) => (disjoint_left.mp h hi hj : False)
    tauto
  have F : univ \ T = S ∪ U := by
    ext i
    simp only [U,mem_sdiff,mem_union,mem_univ,true_and]
    have HH := fun (hi : i ∈ S) (hj : i ∈ T) => (disjoint_left.mp h hi hj : False)
    tauto
  have hS := H S
  have hT := H T
  have hU := H (S ∪ T)
  rw [E,rect_add₂ G S tu] at hS
  rw [F,rect_add₂ G T su,rect_comm G T S] at hT
  change |rect G (S ∪ T) U| < D at hU
  rw [rect_add₁ G h] at hU
  rw [abs_lt] at hS hT hU ⊢
  constructor <;> linarith

private lemma sign_split {ι : Type*} [Fintype ι] (a : ι → Fin 2) (f : ι → ℝ) :
    (∑ j, sg (a j)*f j) = (∑ j ∈ univ.filter (fun j => a j = 0), f j) -
      (∑ j ∈ univ.filter (fun j => a j ≠ 0), f j) := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => a j = 0) (fun j => sg (a j)*f j)]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp [sg,(mem_filter.mp hj).2]
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    simp [sg,(mem_filter.mp hj).2]

private lemma bilinear {n m r} (G : SimpleGraph (Fin n))
    (X : Fin r ↪ Fin n) (Y : Fin m ↪ Fin n) (hXY : ∀ i j, X i ≠ Y j)
    (D : ℝ) (H : ∀ S, |rect G S (univ \ S)| < D)
    (v : Fin r → Fin 2) (w : Fin m → Fin 2) :
    (∑ i, sg (v i) * ∑ j, sg (w j) * entry G (X i) (Y j)) < 6*D := by
  rw [sign_split v]
  let U := (univ : Finset (Fin r)).filter (fun i => v i = 0)
  let V := (univ : Finset (Fin r)).filter (fun i => v i ≠ 0)
  let S := (univ : Finset (Fin m)).filter (fun j => w j = 0)
  let T := (univ : Finset (Fin m)).filter (fun j => w j ≠ 0)
  change (∑ i ∈ U, ∑ j, sg (w j)*entry G (X i) (Y j)) -
      (∑ i ∈ V, ∑ j, sg (w j)*entry G (X i) (Y j)) < _
  simp_rw [sign_split w]
  change (∑ i ∈ U, ((∑ j ∈ S, entry G (X i) (Y j)) - (∑ j ∈ T, entry G (X i) (Y j)))) -
      (∑ i ∈ V, ((∑ j ∈ S, entry G (X i) (Y j)) - (∑ j ∈ T, entry G (X i) (Y j)))) < _
  have eq (A : Finset (Fin r)) (B : Finset (Fin m)) :
      (∑ i ∈ A, ∑ j ∈ B, entry G (X i) (Y j)) = rect G (A.map X) (B.map Y) := by
    simp only [rect,sum_map]
  simp only [sum_sub_distrib,eq]
  have DJ (A : Finset (Fin r)) (B : Finset (Fin m)) : Disjoint (A.map X) (B.map Y) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    obtain ⟨y,_,hy⟩ := mem_map.mp hj
    exact hXY x y hy.symm
  have a := abs_lt.mp (rect_le G D H _ _ (DJ U S))
  have b := abs_lt.mp (rect_le G D H _ _ (DJ U T))
  have c := abs_lt.mp (rect_le G D H _ _ (DJ V S))
  have d := abs_lt.mp (rect_le G D H _ _ (DJ V T))
  linarith

end OMA.S_mo_115457

open OMA.S_mo_115457

theorem OMA.solution : type_of% @OMA.S_mo_115457.main := by
  classical
  intro n G hn
  let m := n/2
  let r := n-m
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [r,m]; omega
  have m3 : n ≤ 3*m := by dsimp [m]; omega
  have r2 : n ≤ 2*r := by dsimp [r,m]; omega
  let e : Fin r ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [r,m]; omega))
  let X : Fin r ↪ Fin n := ⟨(e ∘ Sum.inl), e.injective.comp Sum.inl_injective⟩
  let Y : Fin m ↪ Fin n := ⟨(e ∘ Sum.inr), e.injective.comp Sum.inr_injective⟩
  have DJ (i j) : X i ≠ Y j := by
    intro h
    have E : Sum.inl i = Sum.inr j := e.injective h
    cases E
  by_contra! HC
  let D : ℝ := (n : ℝ) * Real.sqrt n / 60
  have H (S : Finset (Fin n)) : |rect G S (univ \ S)| < D := by
    rw [cut_id,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [D]
    linarith [HC S]
  let A (i : Fin r) (j : Fin m) : Fin 2 := if G.Adj (X i) (Y j) then 0 else 1
  have HA (i j) : sg (A i j) = entry G (X i) (Y j) := by
    by_cases h : G.Adj (X i) (Y j) <;> simp [A,entry,sg,h]
  have HW (w : Fin m → Fin 2) : (∑ i, |lin (A i) w|) < 6*D := by
    let v (i : Fin r) : Fin 2 := if 0 ≤ lin (A i) w then 0 else 1
    have E (i) : |lin (A i) w| = sg (v i) * (∑ j, sg (w j) * entry G (X i) (Y j)) := by
      have E' : (∑ j, sg (w j) * entry G (X i) (Y j)) = lin (A i) w := by
        unfold lin
        apply sum_congr rfl
        intro j _
        rw [HA,mul_comm]
      rw [E']
      by_cases h : 0 ≤ lin (A i) w
      · simp [v,sg,h,abs_of_nonneg h]
      · simp [v,sg,h,abs_of_neg (lt_of_not_ge h)]
    simp_rw [E]
    exact bilinear G X Y DJ D H v w
  have L : (r : ℝ) * (2^m * (Real.sqrt m/2)) ≤
      ∑ i : Fin r, ∑ w : Fin m → Fin 2, |lin (A i) w| := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (Fin r))) fun i _ => absMoment (A i) hm)
  rw [sum_comm] at L
  have U : (∑ w : Fin m → Fin 2, ∑ i, |lin (A i) w|) < 2^m * (6*D) := by
    simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] using
      (sum_lt_sum_of_nonempty (s := (univ : Finset (Fin m → Fin 2))) univ_nonempty fun w _ => HW w)
  have K : (r : ℝ) * (Real.sqrt m/2) < 6*D := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2^m by positivity)
    calc
      _ = (r : ℝ) * (2^m * (Real.sqrt m/2)) := by ring
      _ < _ := L.trans_lt U
  have SQ : Real.sqrt n ≤ 2 * Real.sqrt m := by
    have E : Real.sqrt (4:ℝ) = 2 := by norm_num
    rw [← E, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    apply Real.sqrt_le_sqrt
    have m3' : (n : ℝ) ≤ 3 * m := by exact_mod_cast m3
    linarith
  have r2' : (n : ℝ) ≤ 2 * r := by exact_mod_cast r2
  have S1 := mul_le_mul_of_nonneg_right r2' (Real.sqrt_nonneg m)
  have S2 := mul_le_mul_of_nonneg_left SQ (show (0:ℝ) ≤ n by positivity)
  dsimp [D] at K
  have z : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt n := mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  have S3 : (n : ℝ) * Real.sqrt n ≤ 4 * ((r : ℝ) * Real.sqrt m) := by
    calc
      _ ≤ (n : ℝ) * (2*Real.sqrt m) := S2
      _ = 2 * ((n : ℝ) * Real.sqrt m) := by ring
      _ ≤ 2 * (2 * (r : ℝ) * Real.sqrt m) := mul_le_mul_of_nonneg_left S1 (by norm_num)
      _ = _ := by ring
  have Q : 6*((n : ℝ) * Real.sqrt n/60) ≤ (r : ℝ) * (Real.sqrt m/2) := by
    linarith only [S3,z]
  exact (not_lt_of_ge Q) K
