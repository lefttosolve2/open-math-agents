import OMAStatements.S_mo_316103
import Mathlib

-- Problem: mo-316103
-- Upstream: https://mathoverflow.net/questions/316103
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_316103

open OMA.S_mo_316103

def intervalEquiv (X : ℕ) : Interval X ≃ ↥(Finset.Ioo (-(X : ℤ)) (X : ℤ)) where
  toFun x := ⟨x.val, Finset.mem_Ioo.mpr (abs_lt.mp x.property)⟩
  invFun x := ⟨x.val, abs_lt.mpr (Finset.mem_Ioo.mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma intervalCard (X : ℕ) : Nat.card (Interval X) = 2 * X - 1 := by
  rw [Nat.card_congr (intervalEquiv X), Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ioo]
  omega

lemma firstBij (a b : Block) (X Y U V : ℕ) (h : TwoWay a b X Y U V) :
    Function.Bijective (fun r : Roots a b X Y U V => r.val.1) := by
  constructor
  · intro r s hrs
    obtain ⟨q, hq, hu⟩ := h.1 r.val.1
    apply Subtype.ext
    apply Prod.ext hrs
    change r.val.1 = s.val.1 at hrs
    have hs : IsRoot a b r.val.1 s.val.2 := by rw [hrs]; exact s.property
    exact (hu r.val.2 r.property).trans (hu s.val.2 hs).symm
  · intro p
    obtain ⟨q, hq, _⟩ := h.1 p
    exact ⟨⟨(p, q), hq⟩, rfl⟩

lemma secondBij (a b : Block) (X Y U V : ℕ) (h : TwoWay a b X Y U V) :
    Function.Bijective (fun r : Roots a b X Y U V => r.val.2) := by
  constructor
  · intro r s hrs
    obtain ⟨p, hp, hu⟩ := h.2 r.val.2
    apply Subtype.ext
    apply Prod.ext _ hrs
    change r.val.2 = s.val.2 at hrs
    have hs : IsRoot a b s.val.1 r.val.2 := by rw [hrs]; exact s.property
    exact (hu r.val.1 r.property).trans (hu s.val.1 hs).symm
  · intro q
    obtain ⟨p, hp, _⟩ := h.2 q
    exact ⟨⟨(p, q), hp⟩, rfl⟩

lemma counts (a b : Block) (X Y U V : ℕ) (h : TwoWay a b X Y U V) :
      Nat.card (Roots a b X Y U V) = (2 * X - 1) * (2 * Y - 1) ∧
      Nat.card (Roots a b X Y U V) = (2 * U - 1) * (2 * V - 1) ∧
      Nat.card (Box X Y × Box U V) = Nat.card (Roots a b X Y U V) ^ 2 := by
  classical
  have h1 := Nat.card_congr (Equiv.ofBijective _ (firstBij a b X Y U V h))
  have h2 := Nat.card_congr (Equiv.ofBijective _ (secondBij a b X Y U V h))
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.card_prod, intervalCard, intervalCard]
  · rw [h2, Nat.card_prod, intervalCard, intervalCard]
  · rw [Nat.card_prod, ← h1, ← h2, pow_two]

lemma boundOfSurj {X : ℕ} {R : Type} (f : R → Interval X)
    (hf : Function.Surjective f) : EliminantBound f := by
  classical
  intro P hP heval
  let _ : Fintype (Interval X) := Fintype.ofEquiv _ (intervalEquiv X).symm
  have hc : Fintype.card (Interval X) = 2 * X - 1 := by
    rw [← Nat.card_eq_fintype_card, intervalCard]
  by_contra h
  apply hP
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun x : Interval X => (x.val : ℚ))
  · intro x y hxy
    exact Subtype.ext (Int.cast_injective hxy)
  · intro x
    obtain ⟨r, rfl⟩ := hf x
    exact heval r
  · omega

lemma eliminants (a b : Block) (X Y U V : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (hU : 0 < U) (hV : 0 < V) (h : TwoWay a b X Y U V) :
      EliminantBound (fun r : Roots a b X Y U V => r.val.1.1) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.1.2) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.2.1) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.2.2) := by
  have zX : Interval X := ⟨0, by simpa using hX⟩
  have zY : Interval Y := ⟨0, by simpa using hY⟩
  have zU : Interval U := ⟨0, by simpa using hU⟩
  have zV : Interval V := ⟨0, by simpa using hV⟩
  refine ⟨boundOfSurj _ ?_, boundOfSurj _ ?_, boundOfSurj _ ?_, boundOfSurj _ ?_⟩
  · intro x
    obtain ⟨r, hr⟩ := (firstBij a b X Y U V h).2 (x, zY)
    exact ⟨r, congrArg Prod.fst hr⟩
  · intro y
    obtain ⟨r, hr⟩ := (firstBij a b X Y U V h).2 (zX, y)
    exact ⟨r, congrArg Prod.snd hr⟩
  · intro u
    obtain ⟨r, hr⟩ := (secondBij a b X Y U V h).2 (u, zV)
    exact ⟨r, congrArg Prod.fst hr⟩
  · intro v
    obtain ⟨r, hr⟩ := (secondBij a b X Y U V h).2 (zU, v)
    exact ⟨r, congrArg Prod.snd hr⟩

lemma noSplit (a b : Block) (ha : a.mixed ≠ 0) (hb : b.mixed ≠ 0) :
    NoQuadraticSplit a b := by
  rintro ⟨u, v, h⟩
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]
  have h3 := h ![0, 0, 0, 1]
  have h01 := h ![1, 1, 0, 0]
  have h02 := h ![1, 0, 1, 0]
  have h12 := h ![0, 1, 1, 0]
  have h23 := h ![0, 0, 1, 1]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 h3 h01 h02 h12 h23
  replace h0 : 0 = u 0 * v 0 := (mul_eq_zero.mpr h0).symm
  replace h1 : 0 = u 1 * v 1 := (mul_eq_zero.mpr h1).symm
  replace h2 : 0 = u 2 * v 2 := (mul_eq_zero.mpr h2).symm
  replace h3 : 0 = u (Fin.succ 2) * v (Fin.succ 2) := (mul_eq_zero.mpr h3).symm
  replace h02 : 0 = (u 0 + u 2) * (v 0 + v 2) := (mul_eq_zero.mpr h02).symm
  replace h12 : 0 = (u 1 + u 2) * (v 1 + v 2) := (mul_eq_zero.mpr h12).symm
  have ha' : (a.mixed : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.mixed : ℚ) ≠ 0 := by exact_mod_cast hb
  have ha01 : u 0 * v 1 + u 1 * v 0 ≠ 0 := by
    intro hz
    apply ha'
    linear_combination h01 - h0 - h1 + hz
  have hc02 : u 0 * v 2 + u 2 * v 0 = 0 := by
    linear_combination -h02 + h0 + h2
  have hc12 : u 1 * v 2 + u 2 * v 1 = 0 := by
    linear_combination -h12 + h1 + h2
  have hz2 : u 2 = 0 ∧ v 2 = 0 := by
    rcases mul_eq_zero.mp h0.symm with hu | hv
    · have hnv : v 0 ≠ 0 := by
        intro hz
        simp [hu, hz] at ha01
      have hnu : u 1 ≠ 0 := by
        intro hz
        simp [hu, hz] at ha01
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hnu
      have hu2 : u 2 = 0 := by
        simpa [hu, hnv] using hc02
      have hv2 : v 2 = 0 := by
        simpa [hv1, hnu] using hc12
      exact ⟨hu2, hv2⟩
    · have hnu : u 0 ≠ 0 := by
        intro hz
        simp [hv, hz] at ha01
      have hnv : v 1 ≠ 0 := by
        intro hz
        simp [hv, hz] at ha01
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_right hnv
      have hv2 : v 2 = 0 := by
        simpa [hv, hnu] using hc02
      have hu2 : u 2 = 0 := by
        simpa [hu1, hnv] using hc12
      exact ⟨hu2, hv2⟩
  apply hb'
  calc
    (b.mixed : ℚ) = (u 2 + u (Fin.succ 2)) * (v 2 + v (Fin.succ 2)) := h23
    _ = u (Fin.succ 2) * v (Fin.succ 2) := by simp [hz2.1, hz2.2]
    _ = 0 := h3.symm

def positiveBlock (X M : ℕ) : Block := ⟨1, M, (M : ℤ) * X⟩
def negativeBlock (X M : ℕ) : Block := ⟨-1, -(M : ℤ), -((M : ℤ) * X)⟩

lemma evalInj (X M : ℕ) (hM : 2 * X < M) :
    Function.Injective (fun p : Box X X => (positiveBlock X M).eval p.1.val p.2.val) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ heq
  change 1 * x + (M : ℤ) * x * y + ((M : ℤ) * X) * y =
    1 * x' + (M : ℤ) * x' * y' + ((M : ℤ) * X) * y' at heq
  have hxpair := abs_lt.mp hx
  have hxpair' := abs_lt.mp hx'
  have hM' : (2 : ℤ) * X < M := by exact_mod_cast hM
  have hdvd : (M : ℤ) ∣ x - x' := by
    refine ⟨(x' + X) * y' - (x + X) * y, ?_⟩
    linear_combination heq
  have hxx : x = x' := by
    have hdiff : x - x' = 0 := by
      by_cases hn : 0 ≤ x - x'
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hn (by omega) hdvd
      · have hh : -(x - x') = 0 :=
          Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr hdvd)
        omega
    omega
  subst x'
  have hprod : (M : ℤ) * (x + X) * (y - y') = 0 := by
    linear_combination heq
  have hMne : (M : ℤ) ≠ 0 := by omega
  have hxne : x + (X : ℤ) ≠ 0 := by omega
  have hyy : y = y' := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hMne hxne))
  subst y'
  rfl

lemma twoWayExample (X M : ℕ) (hM : 2 * X < M) :
    TwoWay (positiveBlock X M) (negativeBlock X M) X X X X := by
  have hiff (p q : Box X X) :
      IsRoot (positiveBlock X M) (negativeBlock X M) p q ↔ p = q := by
    have hh : (negativeBlock X M).eval q.1.val q.2.val =
        -(positiveBlock X M).eval q.1.val q.2.val := by
      simp only [positiveBlock, negativeBlock, Block.eval]
      ring
    unfold IsRoot
    rw [hh, ← sub_eq_add_neg, sub_eq_zero]
    exact (evalInj X M hM).eq_iff
  constructor
  · intro p
    refine ⟨p, (hiff p p).2 rfl, ?_⟩
    intro q hq
    exact ((hiff p q).1 hq).symm
  · intro q
    refine ⟨q, (hiff q q).2 rfl, ?_⟩
    intro p hp
    exact (hiff p q).1 hp

lemma growth (C d : ℕ) : ∃ m : ℕ, 0 < m ∧ C * (m + 1) ^ d < 2 ^ m := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)).const_mul_left (C : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.def (c := 1 / 4) (by norm_num))
  let m := N + 1
  have hm := hN (m + 1) (by dsimp [m]; omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ d by positivity),
    pow_succ (2 : ℝ) m, abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ m * 2 by positivity)] at hm
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  have hlt : (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ m := by
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    linarith
  exact_mod_cast hlt

lemma heightExample (X M : ℕ) (hX : 0 < X) (hM : 0 < M) :
    Height (positiveBlock X M) (negativeBlock X M) X X X X = M * X * X := by
  have hh : X ≤ M * X * X := by
    calc
      X = 1 * X * 1 := by ring
      _ ≤ M * X * X := by gcongr <;> omega
  simp [Height, Block.height, positiveBlock, negativeBlock, Int.natAbs_mul, max_eq_right hh]

lemma examples (k C d : ℕ) : ∃ m : ℕ, 0 < m ∧ ∃ a b : Block,
      let X : ℕ := 2 ^ m
      let W := Height a b X X X X
      FullSupport a ∧ FullSupport b ∧ a.linearX = 1 ∧ NoQuadraticSplit a b ∧
      TwoWay a b X X X X ∧
      W = 2 ^ (3 + m * (k + 9)) ∧ X ^ k < W ∧ X ^ 8 < W ∧
      max (X ^ 4) (X ^ 4) < W ∧ max (X ^ 4) (X ^ 2) ^ 3 < W ^ 2 ∧
      C * (m + 1) ^ d < Nat.card (Roots a b X X X X) := by
  obtain ⟨m, hm, hg⟩ := growth C d
  let X : ℕ := 2 ^ m
  let M : ℕ := 2 ^ (3 + m * (k + 7))
  let a := positiveBlock X M
  let b := negativeBlock X M
  have hX : 0 < X := by dsimp [X]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hMlarge : 2 * X < M := by
    dsimp [X, M]
    rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; omega]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  have htwo := twoWayExample X M hMlarge
  have hheight : Height a b X X X X = 2 ^ (3 + m * (k + 9)) := by
    rw [heightExample X M hX hM]
    dsimp [X, M]
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hsupportA : FullSupport a := by
    dsimp [FullSupport, a, positiveBlock]
    exact ⟨by decide, by omega, mul_ne_zero (by omega) (by omega)⟩
  have hsupportB : FullSupport b := by
    dsimp [FullSupport, b, negativeBlock]
    exact ⟨by decide, by omega, neg_ne_zero.mpr (mul_ne_zero (by omega) (by omega))⟩
  have hs := noSplit a b hsupportA.2.1 hsupportB.2.1
  refine ⟨m, hm, a, b, hsupportA, hsupportB, rfl, hs, htwo, hheight, ?_, ?_, ?_, ?_, ?_⟩
  · change X ^ k < Height a b X X X X
    rw [hheight]
    dsimp [X]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · change X ^ 8 < Height a b X X X X
    rw [hheight]
    dsimp [X]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · change max (X ^ 4) (X ^ 4) < Height a b X X X X
    rw [max_self, hheight]
    dsimp [X]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · change max (X ^ 4) (X ^ 2) ^ 3 < Height a b X X X X ^ 2
    rw [max_eq_left (pow_le_pow_right₀ (by omega : 1 ≤ X) (by decide : 2 ≤ 4)), hheight]
    dsimp [X]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · change C * (m + 1) ^ d < Nat.card (Roots a b X X X X)
    rw [(counts a b X X X X htwo).1]
    calc
      _ < X := hg
      _ ≤ (2 * X - 1) * (2 * X - 1) := by
        have hle : X ≤ 2 * X - 1 := by omega
        calc
          X = X * 1 := by simp
          _ ≤ (2 * X - 1) * (2 * X - 1) := by gcongr; omega

end OMA.Aux_mo_316103

theorem OMA.solution : type_of% @OMA.S_mo_316103.main := by
  exact ⟨OMA.Aux_mo_316103.counts, OMA.Aux_mo_316103.eliminants, OMA.Aux_mo_316103.examples⟩
