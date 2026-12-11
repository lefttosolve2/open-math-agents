import OMAStatements.S_mo_316103

/- Crux: For every X : ℕ and L : ℤ satisfying 4 * (X : ℤ) ^ 2 ≤ L,
and every p q : Box X X, if (Block.mk 1 2 L).eval p.1.val p.2.val =
(Block.mk 1 2 L).eval q.1.val q.2.val, then p = q. -/

namespace OMA.S_mo_316103

private theorem eval_injective (X : ℕ) (L : ℤ) (hL : 4 * (X : ℤ) ^ 2 ≤ L) :
    Function.Injective (fun p : Box X X =>
      (Block.mk 1 2 L).eval p.1.val p.2.val) := by
  have small (p : Box X X) :
      |(1 + 2 * p.2.val) * p.1.val| < 2 * (X : ℤ) ^ 2 := by
    have hx := p.1.property
    have hy := abs_lt.mp p.2.property
    have hxpos : 0 < (X : ℤ) := lt_of_le_of_lt (abs_nonneg _) hx
    have hb : |1 + 2 * p.2.val| < 2 * (X : ℤ) := abs_lt.mpr (by omega)
    rw [abs_mul]
    calc
      _ ≤ (2 * (X : ℤ)) * |p.1.val| :=
        mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)
      _ < (2 * (X : ℤ)) * X := mul_lt_mul_of_pos_left hx (by omega)
      _ = 2 * (X : ℤ) ^ 2 := by ring
  intro p q heq
  change 1 * p.1.val + 2 * p.1.val * p.2.val + L * p.2.val =
    1 * q.1.val + 2 * q.1.val * q.2.val + L * q.2.val at heq
  have hdiff : L * (p.2.val - q.2.val) =
      (1 + 2 * q.2.val) * q.1.val - (1 + 2 * p.2.val) * p.1.val := by
    linear_combination heq
  have hLp : 0 ≤ L := le_trans (by positivity) hL
  have hy : p.2.val = q.2.val := by
    by_contra hne
    have h1 : 1 ≤ |p.2.val - q.2.val| := by
      have hp : 0 < |p.2.val - q.2.val| := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have hlarge : L ≤ |L * (p.2.val - q.2.val)| := by
      rw [abs_mul, abs_of_nonneg hLp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hLp
    rw [hdiff] at hlarge
    have hs := abs_lt.mp (small p)
    have ht := abs_lt.mp (small q)
    have hd : |(1 + 2 * q.2.val) * q.1.val - (1 + 2 * p.2.val) * p.1.val| <
        4 * (X : ℤ) ^ 2 := abs_lt.mpr (by constructor <;> linarith)
    exact (not_lt_of_ge (hL.trans hlarge)) hd
  have hz : (1 + 2 * q.2.val) * (p.1.val - q.1.val) = 0 := by
    rw [hy] at heq
    linear_combination heq
  have hne : 1 + 2 * q.2.val ≠ 0 := by omega
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

private theorem interval_card (X : ℕ) : Nat.card (Interval X) = 2 * X - 1 := by
  let e : Interval X ≃ Set.Ioo (-(X : ℤ)) (X : ℤ) :=
    { toFun := fun x => ⟨x.val, abs_lt.mp x.property⟩
      invFun := fun x => ⟨x.val, abs_lt.mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_Ioo, Int.card_Ioo]
  omega

private theorem left_bijective {a b : Block} {X Y U V : ℕ}
    (h : TwoWay a b X Y U V) :
    Function.Bijective (fun r : Roots a b X Y U V => r.val.1) := by
  constructor
  · rintro ⟨⟨p, q⟩, hr⟩ ⟨⟨p', q'⟩, hr'⟩ he
    change p = p' at he
    subst p'
    obtain ⟨s, _, hs⟩ := h.1 p
    exact Subtype.ext (Prod.ext rfl ((hs q hr).trans (hs q' hr').symm))
  · intro p
    obtain ⟨q, hq, _⟩ := h.1 p
    exact ⟨⟨(p, q), hq⟩, rfl⟩

private theorem right_bijective {a b : Block} {X Y U V : ℕ}
    (h : TwoWay a b X Y U V) :
    Function.Bijective (fun r : Roots a b X Y U V => r.val.2) := by
  constructor
  · rintro ⟨⟨p, q⟩, hr⟩ ⟨⟨p', q'⟩, hr'⟩ he
    change q = q' at he
    subst q'
    obtain ⟨s, _, hs⟩ := h.2 q
    exact Subtype.ext (Prod.ext ((hs p hr).trans (hs p' hr').symm) rfl)
  · intro q
    obtain ⟨p, hp, _⟩ := h.2 q
    exact ⟨⟨(p, q), hp⟩, rfl⟩

private theorem zero_mem_interval {X : ℕ} (hX : 0 < X) : |(0 : ℤ)| < (X : ℤ) := by
  simpa using (show (0 : ℤ) < (X : ℤ) by exact_mod_cast hX)

private theorem eliminant_of_surjective {R : Type} {X : ℕ}
    {coord : R → Interval X} (hs : Function.Surjective coord) :
    EliminantBound coord := by
  classical
  intro P hP hvanish
  let f : Interval X → ↥(P.roots.toFinset) := fun x => ⟨(x.val : ℚ), by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    obtain ⟨r, hr⟩ := hs x
    rw [← hr]
    exact hvanish r⟩
  have hf : Function.Injective f := by
    intro x y h
    have hc : (x.val : ℚ) = (y.val : ℚ) := congrArg Subtype.val h
    exact Subtype.ext (by exact_mod_cast hc)
  calc
    2 * X - 1 = Nat.card (Interval X) := (interval_card X).symm
    _ ≤ Nat.card ↥(P.roots.toFinset) := Nat.card_le_card_of_injective f hf
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := P.card_roots'

private theorem nonsplit {a b : Block} (ha : a.mixed ≠ 0) (hb : b.mixed ≠ 0) :
    NoQuadraticSplit a b := by
  rintro ⟨u, v, h⟩
  have ha' : (a.mixed : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.mixed : ℚ) ≠ 0 := by exact_mod_cast hb
  let e (i : ℕ) (j : Fin 4) : ℚ := if j.val = i then 1 else 0
  have e0 : (0 : Fin 4).val = 0 := rfl
  have e1 : (1 : Fin 4).val = 1 := rfl
  have e2 : (2 : Fin 4).val = 2 := rfl
  have e3 : (3 : Fin 4).val = 3 := rfl
  have h0 := h (e 0)
  have h1 := h (e 1)
  have h2 := h (e 2)
  have h3 := h (e 3)
  have h01 := h (e 0 + e 1)
  have h02 := h (e 0 + e 2)
  have h03 := h (e 0 + e 3)
  have h23 := h (e 2 + e 3)
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h30 : (3 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have h31 : (3 : ℕ) ≠ 1 := by decide
  have h32 : (3 : ℕ) ≠ 2 := by decide
  simp only [Fin.sum_univ_four, e, e0, e1, e2, e3, Pi.add_apply,
    h10, h10.symm, h20, h20.symm, h30, h30.symm, h21, h21.symm, h31, h31.symm, h32, h32.symm,
    if_true, if_false, mul_zero, mul_one, add_zero, zero_add]
    at h0 h1 h2 h3 h01 h02 h03 h23
  have hc01 : (a.mixed : ℚ) = u 0 * v 1 + u 1 * v 0 := by
    linear_combination h01 - h0 - h1
  have hc02 : u 0 * v 2 + u 2 * v 0 = 0 := by
    linear_combination h0 + h2 - h02
  have hc03 : u 0 * v 3 + u 3 * v 0 = 0 := by
    linear_combination h0 + h3 - h03
  have hc23 : (b.mixed : ℚ) = u 2 * v 3 + u 3 * v 2 := by
    linear_combination h23 - h2 - h3
  rcases mul_eq_zero.mp h0.symm with hu0 | hv0
  · simp only [hu0, zero_mul, zero_add] at hc01 hc02 hc03
    have hv0 : v 0 ≠ 0 := by
      intro hv
      exact ha' (by simpa [hv] using hc01)
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hc02).resolve_right hv0
    have hu3 : u 3 = 0 := (mul_eq_zero.mp hc03).resolve_right hv0
    exact hb' (by simpa [hu2, hu3] using hc23)
  · simp only [hv0, mul_zero, add_zero] at hc01 hc02 hc03
    have hu0 : u 0 ≠ 0 := by
      intro hu
      exact ha' (by simpa [hu] using hc01)
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hc02).resolve_left hu0
    have hv3 : v 3 = 0 := (mul_eq_zero.mp hc03).resolve_left hu0
    exact hb' (by simpa [hv2, hv3] using hc23)

private theorem growth (C d : ℕ) : ∃ m : ℕ, 0 < m ∧ C * (m + 1) ^ d < 2 ^ m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (by norm_num : (1 : ℝ) < 2)
  rw [Asymptotics.isLittleO_iff_nat_mul_le] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (2 * (C + 1)))
  let m := N + 1
  have h' := hN (m + 1) (by dsimp [m]; omega)
  change ((2 * (C + 1) : ℕ) : ℝ) * ‖((m + 1 : ℕ) : ℝ) ^ d‖ ≤
    ‖(2 : ℝ) ^ (m + 1)‖ at h'
  simp only [Real.norm_eq_abs] at h'
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_succ] at h'
  push_cast at h'
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  have hpos : 0 < ((m : ℝ) + 1) ^ d := by positivity
  have hlt : (C : ℝ) * ((m : ℝ) + 1) ^ d < (2 : ℝ) ^ m := by
    linarith only [h', hpos]
  exact_mod_cast hlt

end OMA.S_mo_316103

open OMA.S_mo_316103 in
theorem OMA.solution : type_of% @OMA.S_mo_316103.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b X Y U V h
    have h₁ := Nat.card_congr (Equiv.ofBijective _ (left_bijective h))
    have h₂ := Nat.card_congr (Equiv.ofBijective _ (right_bijective h))
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Nat.card_prod, interval_card] using h₁
    · simpa only [Nat.card_prod, interval_card] using h₂
    · rw [Nat.card_prod, ← h₁, ← h₂, pow_two]
  · intro a b X Y U V hX hY hU hV h
    have h₁ := (left_bijective h).2
    have h₂ := (right_bijective h).2
    refine ⟨eliminant_of_surjective ?_, eliminant_of_surjective ?_,
      eliminant_of_surjective ?_, eliminant_of_surjective ?_⟩
    · intro x
      obtain ⟨r, hr⟩ := h₁ (x, ⟨0, zero_mem_interval hY⟩)
      exact ⟨r, congrArg Prod.fst hr⟩
    · intro y
      obtain ⟨r, hr⟩ := h₁ (⟨0, zero_mem_interval hX⟩, y)
      exact ⟨r, congrArg Prod.snd hr⟩
    · intro u
      obtain ⟨r, hr⟩ := h₂ (u, ⟨0, zero_mem_interval hV⟩)
      exact ⟨r, congrArg Prod.fst hr⟩
    · intro v
      obtain ⟨r, hr⟩ := h₂ (⟨0, zero_mem_interval hU⟩, v)
      exact ⟨r, congrArg Prod.snd hr⟩
  · intro k C d
    obtain ⟨m, hm, hg⟩ := growth C d
    let X : ℕ := 2 ^ m
    let A : ℕ := 8 * X ^ (k + 8)
    let a : Block := ⟨1, 2, (A : ℤ)⟩
    let b : Block := ⟨-1, -2, -(A : ℤ)⟩
    let W := Height a b X X X X
    have hX : 0 < X := by dsimp [X]; positivity
    have hX1 : 1 ≤ X := hX
    have hApos : 0 < A := by dsimp [A]; positivity
    have hA : 4 * X ^ 2 ≤ A := by
      have hp : X ^ 2 ≤ X ^ (k + 8) := pow_le_pow_right' hX1 (by omega)
      dsimp [A]
      omega
    have hi : Function.Injective (fun p : Box X X => a.eval p.1.val p.2.val) :=
      eval_injective X A (by exact_mod_cast hA)
    have hroot (p q : Box X X) : IsRoot a b p q ↔ p = q := by
      have hbq : b.eval q.1.val q.2.val = -(a.eval q.1.val q.2.val) := by
        dsimp [a, b, Block.eval]
        ring
      rw [IsRoot, hbq, ← sub_eq_add_neg, sub_eq_zero]
      exact ⟨fun he => hi he, fun he => congrArg (fun r : Box X X => a.eval r.1.val r.2.val) he⟩
    have htwo : TwoWay a b X X X X :=
      ⟨fun p => ⟨p, (hroot p p).mpr rfl, fun q hq => ((hroot p q).mp hq).symm⟩,
        fun q => ⟨q, (hroot q q).mpr rfl, fun p hp => (hroot p q).mp hp⟩⟩
    have hlin : X ≤ A * X := by simpa using Nat.mul_le_mul_right X hApos
    have hmix : 2 * X ≤ A := by
      have hp : 4 * X ≤ 4 * X ^ 2 := by
        rw [pow_two, ← Nat.mul_assoc]
        simpa using Nat.mul_le_mul_left (4 * X) hX1
      omega
    have hW : W = 8 * X ^ (k + 9) := by
      calc
        W = A * X := by
          norm_num [W, Height, Block.height, a, b, max_eq_right hlin, max_eq_right hmix]
        _ = 8 * X ^ (k + 9) := by
          rw [show k + 9 = (k + 8) + 1 by omega, pow_succ]
          exact Nat.mul_assoc _ _ _
    have hbnd (e : ℕ) (he : e ≤ k + 9) : X ^ e < W := by
      have hp := pow_le_pow_right' hX1 he
      have hpos : 0 < X ^ (k + 9) := pow_pos hX _
      rw [hW]
      omega
    have hWpow : W = 2 ^ (3 + m * (k + 9)) := by
      rw [hW, pow_add (2 : ℕ) 3, pow_mul (2 : ℕ) m]
      rfl
    have hmax : max (X ^ 4) (X ^ 2) ^ 3 < W ^ 2 := by
      have hle : X ^ 2 ≤ X ^ 4 := pow_le_pow_right' hX1 (by omega)
      rw [max_eq_left hle, ← pow_mul]
      calc
        X ^ (4 * 3) ≤ X ^ ((k + 9) * 2) := pow_le_pow_right' hX1 (by omega)
        _ = (X ^ (k + 9)) ^ 2 := pow_mul _ _ _
        _ < W ^ 2 := pow_lt_pow_left₀ (hbnd (k + 9) le_rfl) (by positivity) (by decide)
    have hcount := Nat.card_congr (Equiv.ofBijective _ (left_bijective htwo))
    have hcard : Nat.card (Roots a b X X X X) = (2 * X - 1) * (2 * X - 1) := by
      simpa only [Nat.card_prod, interval_card] using hcount
    have hlarge : C * (m + 1) ^ d < Nat.card (Roots a b X X X X) := by
      rw [hcard]
      have hle : X ≤ 2 * X - 1 := by omega
      have hone : 1 ≤ 2 * X - 1 := by omega
      exact hg.trans_le (by
        calc
          X ≤ X * (2 * X - 1) := by simpa using Nat.mul_le_mul_left X hone
          _ ≤ (2 * X - 1) * (2 * X - 1) := Nat.mul_le_mul_right _ hle)
    have hAp : (0 : ℤ) < (A : ℤ) := by exact_mod_cast hApos
    refine ⟨m, hm, a, b, ?_⟩
    change FullSupport a ∧ FullSupport b ∧ a.linearX = 1 ∧ NoQuadraticSplit a b ∧
      TwoWay a b X X X X ∧ W = 2 ^ (3 + m * (k + 9)) ∧ X ^ k < W ∧ X ^ 8 < W ∧
      max (X ^ 4) (X ^ 4) < W ∧ max (X ^ 4) (X ^ 2) ^ 3 < W ^ 2 ∧
      C * (m + 1) ^ d < Nat.card (Roots a b X X X X)
    refine ⟨?_, ?_, rfl, nonsplit (by norm_num [a]) (by norm_num [b]),
      htwo, hWpow, hbnd k (by omega), hbnd 8 (by omega), ?_, hmax, hlarge⟩
    · exact ⟨by norm_num [a], by norm_num [a], ne_of_gt hAp⟩
    · exact ⟨by norm_num [b], by norm_num [b], neg_ne_zero.mpr (ne_of_gt hAp)⟩
    · simpa only [max_self] using hbnd 4 (by omega)
