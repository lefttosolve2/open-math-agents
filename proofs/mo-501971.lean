import OMAStatements.S_mo_501971
import Mathlib

/-!
The folds are finite sums over the weights `w j ≥ 0` (`w j > 0` iff `a j > 0`).
Convexity: `2 (S N - M²) = ∑∑ w_j w_k (r_j - r_k)²`. Monotonicity:
`2 (M₁ N₂ - M₂ N₁) = ∑∑ (r_j - r_k)(w¹_j w²_k - w²_j w¹_k)` and each term is `≤ 0`.
Limit: `q² (M - rMin N) ≤ K p² N` with `K = ∑ (r_j - rMin) a_j`, and `D = e₂ K + 1`.
Futaki part: linearity of `I`.
-/

open OMA.S_mo_501971 in
theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  refine ⟨?_, ?_⟩
  · intro N R r a hrR hex
    obtain ⟨j0, hj0⟩ := hex
    have hfold : ∀ f : Fin N → ℤ,
        (List.finRange N).foldl (fun acc j => acc + f j) 0 = ∑ j, f j := by
      intro f
      have gen : ∀ (l : List (Fin N)) (c : ℤ),
          l.foldl (fun acc j => acc + f j) c = c + (l.map f).sum := by
        intro l
        induction l with
        | nil =>
          intro c
          rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
        | cons x xs ih =>
          intro c
          rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
          ring
      rw [gen, zero_add, Fin.sum_univ_def]
    have hN : ∀ p q, knNormSq N r a R p q = ∑ j, wTerm r a R p q j := fun p q => hfold _
    have hMo : ∀ p q, knMomentNum N r a R p q = ∑ j, (r j : ℤ) * wTerm r a R p q j :=
      fun p q => hfold _
    have hSe : ∀ p q,
        knSecondNum N r a R p q = ∑ j, (r j : ℤ) * (r j : ℤ) * wTerm r a R p q j :=
      fun p q => hfold _
    have hw0 : ∀ p q j, 0 ≤ wTerm r a R p q j := by
      intro p q j
      unfold wTerm
      positivity
    have hwpos : ∀ p q j, 0 < p → 0 < q → 0 < a j → 0 < wTerm r a R p q j := by
      intro p q j hp hq ha
      unfold wTerm
      exact mul_pos (mul_pos (by exact_mod_cast ha) (pow_pos (by exact_mod_cast hp) _))
        (pow_pos (by exact_mod_cast hq) _)
    have hwzero : ∀ p q j, a j = 0 → wTerm r a R p q j = 0 := by
      intro p q j h
      unfold wTerm
      rw [h, Nat.cast_zero, zero_mul, zero_mul]
    have CS : ∀ w : Fin N → ℤ,
        2 * ((∑ j, (r j : ℤ) * (r j : ℤ) * w j) * (∑ j, w j) -
          (∑ j, (r j : ℤ) * w j) * (∑ j, (r j : ℤ) * w j)) =
        ∑ j, ∑ k, w j * w k * ((r j : ℤ) - r k) ^ 2 := by
      intro w
      have h1 : ∑ j, ∑ k, w j * w k * ((r j : ℤ) - r k) ^ 2 =
          ∑ j, ∑ k, (((r j : ℤ) * r j * w j) * w k + w j * ((r k : ℤ) * r k * w k) -
            2 * (((r j : ℤ) * w j) * ((r k : ℤ) * w k))) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    have MI : ∀ w1 w2 : Fin N → ℤ,
        2 * ((∑ j, (r j : ℤ) * w1 j) * (∑ j, w2 j) - (∑ j, (r j : ℤ) * w2 j) * (∑ j, w1 j)) =
        ∑ j, ∑ k, ((r j : ℤ) - r k) * (w1 j * w2 k - w2 j * w1 k) := by
      intro w1 w2
      have h1 : ∑ j, ∑ k, ((r j : ℤ) - r k) * (w1 j * w2 k - w2 j * w1 k) =
          ∑ j, ∑ k, (((r j : ℤ) * w1 j) * w2 k - ((r j : ℤ) * w2 j) * w1 k -
            w1 j * ((r k : ℤ) * w2 k) + w2 j * ((r k : ℤ) * w1 k)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    refine ⟨fun p q hp hq => ?_, fun p₁ q₁ p₂ q₂ hp1 hq1 hp2 hq2 hpq => ?_,
      fun r₀ hr0 p q hp hq => ?_, fun rMin hmin hex1 => ?_⟩
    · rw [hN, hMo, hSe]
      have hc := CS (wTerm r a R p q)
      have hnn : 0 ≤ ∑ j, ∑ k, wTerm r a R p q j * wTerm r a R p q k * ((r j : ℤ) - r k) ^ 2 :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (hw0 p q j) (hw0 p q k)) (sq_nonneg _)
      refine ⟨Finset.sum_pos' (fun j _ => hw0 p q j) ⟨j0, Finset.mem_univ _, hwpos p q j0 hp hq hj0⟩,
        by linarith, ⟨fun heq => ?_, fun hall => ?_⟩⟩
      · have hz : ∑ j, ∑ k, wTerm r a R p q j * wTerm r a R p q k * ((r j : ℤ) - r k) ^ 2 = 0 := by
          linarith
        intro j k hj hk
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (hw0 p q j) (hw0 p q k)) (sq_nonneg _))).mp hz j
          (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          mul_nonneg (mul_nonneg (hw0 p q j) (hw0 p q k)) (sq_nonneg _))).mp h1 k
          (Finset.mem_univ _)
        have hpos : 0 < wTerm r a R p q j * wTerm r a R p q k :=
          mul_pos (hwpos p q j hp hq hj) (hwpos p q k hp hq hk)
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hpos.ne'
        · have h3 := (pow_eq_zero_iff two_ne_zero).mp h
          exact_mod_cast sub_eq_zero.mp h3
      · have hz : ∑ j, ∑ k, wTerm r a R p q j * wTerm r a R p q k * ((r j : ℤ) - r k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
            rcases Nat.eq_zero_or_pos (a j) with hj | hj
            · rw [hwzero p q j hj, zero_mul, zero_mul]
            · rcases Nat.eq_zero_or_pos (a k) with hk | hk
              · rw [hwzero p q k hk, mul_zero, zero_mul]
              · rw [hall j k hj hk, sub_self]
                ring
        linarith
    · rw [hMo, hMo, hN, hN]
      have hc := MI (wTerm r a R p₁ q₁) (wTerm r a R p₂ q₂)
      have hcore : ∀ j k, r k ≤ r j →
          wTerm r a R p₁ q₁ j * wTerm r a R p₂ q₂ k ≤ wTerm r a R p₂ q₂ j * wTerm r a R p₁ q₁ k := by
        intro j k hkj
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj
        have hj := hrR j
        have e1 : 2 * r j = 2 * r k + 2 * d := by omega
        have e2 : 2 * (R - r k) = 2 * (R - r j) + 2 * d := by omega
        unfold wTerm
        rw [e1, e2]
        have hb : ((p₁ : ℤ) * q₂) ^ (2 * d) ≤ ((p₂ : ℤ) * q₁) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpq) _
        have hC : (0 : ℤ) ≤ (a j : ℤ) * a k * (p₁ : ℤ) ^ (2 * r k) * (p₂ : ℤ) ^ (2 * r k) *
            (q₁ : ℤ) ^ (2 * (R - r j)) * (q₂ : ℤ) ^ (2 * (R - r j)) := by positivity
        calc _ = ((a j : ℤ) * a k * (p₁ : ℤ) ^ (2 * r k) * (p₂ : ℤ) ^ (2 * r k) *
              (q₁ : ℤ) ^ (2 * (R - r j)) * (q₂ : ℤ) ^ (2 * (R - r j))) *
              ((p₁ : ℤ) * q₂) ^ (2 * d) := by ring
          _ ≤ ((a j : ℤ) * a k * (p₁ : ℤ) ^ (2 * r k) * (p₂ : ℤ) ^ (2 * r k) *
              (q₁ : ℤ) ^ (2 * (R - r j)) * (q₂ : ℤ) ^ (2 * (R - r j))) *
              ((p₂ : ℤ) * q₁) ^ (2 * d) := mul_le_mul_of_nonneg_left hb hC
          _ = _ := by ring
      have hnp : ∑ j, ∑ k, ((r j : ℤ) - r k) *
          (wTerm r a R p₁ q₁ j * wTerm r a R p₂ q₂ k - wTerm r a R p₂ q₂ j * wTerm r a R p₁ q₁ k)
          ≤ 0 := Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => by
        rcases le_total (r k) (r j) with h | h
        · have h1 := hcore j k h
          have h2 : (0 : ℤ) ≤ (r j : ℤ) - r k := sub_nonneg.mpr (by exact_mod_cast h)
          have := mul_nonneg h2 (sub_nonneg.mpr h1)
          linarith
        · have h1 := hcore k j h
          have h2 : (0 : ℤ) ≤ (r k : ℤ) - r j := sub_nonneg.mpr (by exact_mod_cast h)
          have := mul_nonneg h2 (sub_nonneg.mpr h1)
          linarith
      linarith
    · have hM : knMomentNum N r a R p q = (r₀ : ℤ) * knNormSq N r a R p q := by
        rw [hMo, hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (a j) with h | h
        · rw [hwzero p q j h, mul_zero, mul_zero]
        · rw [hr0 j h]
      exact ⟨hM, by rw [hM, neg_mul]⟩
    · obtain ⟨j1, hj1a, hj1r⟩ := hex1
      have hlow : ∀ p q, (rMin : ℤ) * knNormSq N r a R p q ≤ knMomentNum N r a R p q := by
        intro p q
        rw [hN, hMo, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases Nat.eq_zero_or_pos (a j) with h | h
        · rw [hwzero p q j h, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin j h) (hw0 p q j)
      refine ⟨fun p q _ _ => hlow p q, fun e₁ e₂ he1 he2 => ?_⟩
      refine ⟨e₂ * (∑ j, (r j - rMin) * a j) + 1, Nat.succ_pos _, fun p q hp hq hpq => ?_⟩
      set K : ℕ := ∑ j, (r j - rMin) * a j with hKdef
      have hple : p ≤ q :=
        Nat.le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_right p (Nat.succ_pos _)) hpq)
      set B : ℤ := (p : ℤ) ^ (2 * rMin) * (q : ℤ) ^ (2 * (R - rMin)) with hBdef
      have hterm : ∀ j, (q : ℤ) ^ 2 * (((r j : ℤ) - rMin) * wTerm r a R p q j) ≤
          ((((r j - rMin) * a j : ℕ)) : ℤ) * (p : ℤ) ^ 2 * B := by
        intro j
        rcases Nat.eq_zero_or_pos (a j) with h | h
        · rw [hwzero p q j h, h]
          simp
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmin j h)
          rcases d with _ | e
          · rw [hd]
            simp
          · have hj := hrR j
            have e1 : 2 * r j = 2 * rMin + 2 * e + 2 := by omega
            have e3 : 2 * (R - rMin) = 2 * (R - r j) + 2 * e + 2 := by omega
            have e4 : r j - rMin = e + 1 := by omega
            have hcast : (r j : ℤ) - rMin = (e : ℤ) + 1 := by rw [hd]; push_cast; ring
            unfold wTerm
            rw [hBdef, e1, e3, e4, hcast]
            have hb : (p : ℤ) ^ (2 * e) ≤ (q : ℤ) ^ (2 * e) :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hple) _
            have hC : (0 : ℤ) ≤ ((e : ℤ) + 1) * a j * (p : ℤ) ^ (2 * rMin) *
                (q : ℤ) ^ (2 * (R - r j)) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by positivity
            calc _ = (((e : ℤ) + 1) * a j * (p : ℤ) ^ (2 * rMin) *
                  (q : ℤ) ^ (2 * (R - r j)) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (p : ℤ) ^ (2 * e) := by
                  ring
              _ ≤ (((e : ℤ) + 1) * a j * (p : ℤ) ^ (2 * rMin) *
                  (q : ℤ) ^ (2 * (R - r j)) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) * (q : ℤ) ^ (2 * e) :=
                  mul_le_mul_of_nonneg_left hb hC
              _ = _ := by push_cast; ring
      have hs : (q : ℤ) ^ 2 * (knMomentNum N r a R p q - (rMin : ℤ) * knNormSq N r a R p q) =
          ∑ j, (q : ℤ) ^ 2 * (((r j : ℤ) - rMin) * wTerm r a R p q j) := by
        rw [hMo, hN, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hK : (K : ℤ) * (p : ℤ) ^ 2 * B =
          ∑ j, ((((r j - rMin) * a j : ℕ)) : ℤ) * (p : ℤ) ^ 2 * B := by
        rw [hKdef, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      have hX : (q : ℤ) ^ 2 * (knMomentNum N r a R p q - (rMin : ℤ) * knNormSq N r a R p q) ≤
          (K : ℤ) * (p : ℤ) ^ 2 * B := by
        rw [hs, hK]
        exact Finset.sum_le_sum fun j _ => hterm j
      have hBN : B ≤ knNormSq N r a R p q := by
        have h1 : B ≤ wTerm r a R p q j1 := by
          calc B = 1 * B := (one_mul _).symm
            _ ≤ (a j1 : ℤ) * B :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hj1a) (by positivity)
            _ = wTerm r a R p q j1 := by
              unfold wTerm
              rw [hj1r, hBdef]
              ring
        rw [hN]
        exact h1.trans (Finset.single_le_sum (fun j _ => hw0 p q j) (Finset.mem_univ j1))
      have hNpos : 0 < knNormSq N r a R p q := by
        rw [hN]
        exact Finset.sum_pos' (fun j _ => hw0 p q j)
          ⟨j1, Finset.mem_univ _, hwpos p q j1 hp hq hj1a⟩
      have hMn : e₂ * K * (p * p) < e₁ * (q * q) := by
        have h1 := Nat.mul_self_lt_mul_self hpq
        have h2 : e₂ * K ≤ (e₂ * K + 1) * (e₂ * K + 1) := by nlinarith
        calc e₂ * K * (p * p) ≤ (e₂ * K + 1) * (e₂ * K + 1) * (p * p) :=
              Nat.mul_le_mul_right _ h2
          _ = p * (e₂ * K + 1) * (p * (e₂ * K + 1)) := by ring
          _ < q * q := h1
          _ ≤ e₁ * (q * q) := Nat.le_mul_of_pos_left _ he1
      have hMz : ((e₂ * K * (p * p) : ℕ) : ℤ) < ((e₁ * (q * q) : ℕ) : ℤ) := by exact_mod_cast hMn
      push_cast at hMz
      have hX0 := hlow p q
      have hKnn : (0 : ℤ) ≤ (K : ℤ) * (p : ℤ) ^ 2 := by positivity
      have hKB := mul_le_mul_of_nonneg_left hBN hKnn
      have he2 : (0 : ℤ) ≤ e₂ := by positivity
      have s1 := mul_le_mul_of_nonneg_left (hX.trans hKB) he2
      have s2 := mul_lt_mul_of_pos_right hMz hNpos
      have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
      have s3 : (q : ℤ) ^ 2 * ((e₂ : ℤ) * (knMomentNum N r a R p q -
          (rMin : ℤ) * knNormSq N r a R p q)) <
          (q : ℤ) ^ 2 * ((e₁ : ℤ) * knNormSq N r a R p q) := by
        linarith
      exact lt_of_mul_lt_mul_left s3 hq2.le
  · intro M n I vol S H hadd hmul h1
    have hfact : ∀ m, 0 < factNat m := by
      intro m
      induction m with
      | zero => exact Nat.one_pos
      | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
    have hconst : ∀ c : ℤ, I (fun _ => c) = c * vol := by
      intro c
      rw [← h1, ← hmul]
      simp only [mul_one]
    have hzero : I (fun x => vol * S x - I S) = 0 := by
      have e : (fun x => vol * S x - I S) = fun x => (fun x => vol * S x) x + (fun _ => -I S) x :=
        funext fun x => by ring
      rw [e, hadd, hmul, hconst]
      ring
    have hshift : ∀ c : ℤ, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
      intro c
      unfold futakiNum
      have e : (fun x => (H x + c) * (vol * S x - I S)) =
          fun x => (fun x => H x * (vol * S x - I S)) x + (fun x => c * (vol * S x - I S)) x :=
        funext fun x => by ring
      rw [e, hadd, hmul, hzero, mul_zero, add_zero]
    have hcst : ∀ c : ℤ, futakiNum I vol S (fun _ => c) = 0 := by
      intro c
      unfold futakiNum
      rw [hmul, hzero, mul_zero]
    refine ⟨hfact n, hzero, hshift, fun cRe cIm Fval hF => ?_, fun s₀ hs => ?_⟩
    · rw [hcst, hshift, hF]
    · unfold futakiNum
      have e : (fun x => H x * (vol * S x - I S)) = fun x => (0 : ℤ) * H x := by
        funext x
        rw [hs x, show S = fun _ => s₀ from funext hs, hconst]
        ring
      rw [e, hmul, zero_mul]
