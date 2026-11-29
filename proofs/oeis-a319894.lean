import OMAStatements.S_oeis_a319894

/-! The square-inversion parity for p ≡ 1 mod 4 below is adapted from
@nijv’s merged proof of A319480 in lefttosolve2/open-math-agents PR #83871.
The submission checker imports the statement module and Mathlib, so the
required portion of that proof is included here. -/

namespace OMA.A319894SquareParity

/-- R(k,p): the unique r in 0..(p-1)/2 with k ≡ r or -r (mod p). -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- Number of pairs (i,j) with 0 < i < j < p/2 and R(i^2,p) > R(j^2,p). -/
def N (p : ℕ) : ℕ :=
  ((Finset.Ioo 0 p ×ˢ Finset.Ioo 0 p).filter
    (fun x => x.1 < x.2 ∧ 2 * x.2 < p ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card

private def Rz {p : ℕ} (x : ZMod p) : ℕ := min x.val (p - x.val)

private lemma R_eq_Rz {p : ℕ} [NeZero p] (k : ℕ) : R k p = Rz (k : ZMod p) := by
  simp [R, Rz, ZMod.val_natCast]

private lemma neg_val_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hcast : ((p - x.val : ℕ) : ZMod p) = -x := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma Rz_neg {p : ℕ} [NeZero p] (x : ZMod p) : Rz (-x) = Rz x := by
  by_cases hx : x = 0
  · subst hx; simp [Rz]
  · simp only [Rz, neg_val_of_ne_zero hx]
    have hlt : x.val < p := x.val_lt
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    omega

private lemma Rz_pos_and_le {p : ℕ} [NeZero p] (hodd : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    1 ≤ Rz x ∧ Rz x ≤ (p - 1) / 2 := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  simp only [Rz]
  omega

private lemma Rz_natCast_of_le {p : ℕ} [NeZero p] {a : ℕ} (ha : a ≤ (p - 1) / 2) :
    Rz (a : ZMod p) = a := by
  have hp : 0 < p := NeZero.pos p
  have halt : a < p := by omega
  simp only [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt halt]
  omega

private lemma Rz_eq_iff {p : ℕ} [NeZero p] {x y : ZMod p} :
    Rz x = Rz y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hxlt : x.val < p := x.val_lt
    have hylt : y.val < p := y.val_lt
    simp only [Rz] at h
    have hcases : x.val = y.val ∨ (x.val ≠ 0 ∧ y.val ≠ 0 ∧ y.val = p - x.val) := by omega
    rcases hcases with heq | ⟨hx0, hy0, hsub⟩
    · left; exact ZMod.val_injective p heq
    · right
      have hyne : y ≠ 0 := fun h0 => hy0 (by simp [h0])
      apply ZMod.val_injective p
      rw [neg_val_of_ne_zero hyne]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact Rz_neg y

private lemma Rz_cast_eq_or_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    (Rz x : ZMod p) = x ∨ (Rz x : ZMod p) = -x := by
  simp only [Rz]
  by_cases h : x.val ≤ p - x.val
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right (le_of_not_ge h)]
    have hle : x.val ≤ p := le_of_lt x.val_lt
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma Rz_cast_sq {p : ℕ} [NeZero p] (x : ZMod p) :
    ((Rz x : ZMod p) ^ 2) = x ^ 2 := by
  rcases Rz_cast_eq_or_neg x with h | h
  · rw [h]
  · rw [h, neg_sq]

private lemma Rz_neg_one_pow_mul {p : ℕ} [NeZero p] (q : ℕ) (x : ZMod p) :
    Rz ((-1 : ZMod p) ^ q * x) = Rz x := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, Rz_neg]

private lemma N_eq_Icc_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    N p = ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
      (fun x => x.1 < x.2 ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  unfold N
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_Icc]
  omega

private lemma Rz_add_lt_sub_iff {p : ℕ} [NeZero p] (hodd : p % 2 = 1)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (huv' : u + v ≠ 0) :
    Rz (v + u) < Rz (v - u) ↔ (decide (u.val ≤ (p - 1) / 2) ≠ decide (v.val ≤ (p - 1) / 2)) := by
  have hp : 0 < p := NeZero.pos p
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu ((ZMod.val_eq_zero u).mp h))
  have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv ((ZMod.val_eq_zero v).mp h))
  have hu_lt : u.val < p := u.val_lt
  have hv_lt : v.val < p := v.val_lt
  have hne : u.val ≠ v.val := fun h => huv (ZMod.val_injective p h)
  have hsum_ne : u.val + v.val ≠ p := by
    intro hsum
    apply huv'
    rw [← ZMod.val_eq_zero, ZMod.val_add, hsum, Nat.mod_self]
  have hval_add : (v + u).val = if v.val + u.val < p then v.val + u.val else v.val + u.val - p := by
    rw [ZMod.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hval_sub : (v - u).val = if u.val ≤ v.val then v.val - u.val else p + v.val - u.val := by
    rw [sub_eq_add_neg, ZMod.val_add, neg_val_of_ne_zero hu]
    split_ifs with h
    · have : v.val + (p - u.val) = (v.val - u.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : v.val + (p - u.val) = p + v.val - u.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  simp only [Rz, hval_add, hval_sub, ne_eq, decide_eq_decide]
  split_ifs <;> omega

private lemma four_pair_mod_four {a b c d ra rc : ℕ}
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) (hRne : ra ≠ rc)
    (τ : ℕ → ℕ) (hτa : τ a = b) (hτb : τ b = a) (hτc : τ c = d) (hτd : τ d = c)
    (Rsq : ℕ → ℕ) (hRa : Rsq a = ra) (hRb : Rsq b = ra) (hRc : Rsq c = rc) (hRd : Rsq d = rc) :
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    (F.filter (fun xy => τ xy.2 < τ xy.1)).card % 4 =
    (2 * (F.filter (fun xy => Rsq xy.2 < Rsq xy.1)).card) % 4 := by
  intro mk F
  have h12 : mk a c ≠ mk a d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h13 : mk a c ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h14 : mk a c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h23 : mk a d ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h24 : mk a d ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h34 : mk b c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have hcard_filter : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P],
      (F.filter P).card =
        (if P (mk a c) then 1 else 0) + (if P (mk a d) then 1 else 0) +
        (if P (mk b c) then 1 else 0) + (if P (mk b d) then 1 else 0) := by
    intro P _
    have hm1 : mk a c ∉ ({mk a d, mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h12, h13, h14]
    have hm2 : mk a d ∉ ({mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h23, h24]
    have hm3 : mk b c ∉ ({mk b d} : Finset (ℕ × ℕ)) := by simp [h34]
    rw [Finset.card_filter]
    dsimp only [F]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    omega
  rw [hcard_filter, hcard_filter]
  have hmk_ac : mk a c = (a, c) := Prod.ext (min_eq_left (le_of_lt hac)) (max_eq_right (le_of_lt hac))
  have hmk_ad : mk a d = (a, d) :=
    Prod.ext (min_eq_left (le_of_lt (lt_trans hac hcd))) (max_eq_right (le_of_lt (lt_trans hac hcd)))
  rw [hmk_ac, hmk_ad]
  rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt <;> rcases lt_or_gt_of_ne hbd with hbd_lt | hdb_lt
  · have hmk_bc : mk b c = (b, c) := Prod.ext (min_eq_left (le_of_lt hbc_lt)) (max_eq_right (le_of_lt hbc_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (d, b) := Prod.ext (min_eq_right (le_of_lt hdb_lt)) (max_eq_left (le_of_lt hdb_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega

private lemma inv_tau_eq_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (s : ZMod p) (hs : s ^ 2 = -1) :
    let m := (p - 1) / 2
    let t := (p - 1) / 4
    let I := Finset.Icc 1 m
    let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
    let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
    (T.filter (fun xy => τ xy.2 < τ xy.1)).card = t * t := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2
  set t := (p - 1) / 4
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  let ε : ℕ → Bool := fun x => decide ((s * (x : ZMod p)).val ≤ m)
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hε_τ : ∀ x, 1 ≤ x → x ≤ m → ε (τ x) = !ε x := by
    intro x h1 h2
    dsimp [ε, τ]
    have hxlt : x < p := by omega
    have hval_x : (x : ZMod p).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
    have hxne := hcast_ne x h1 h2
    have hval_negx : (-(x : ZMod p)).val = p - x := by rw [neg_val_of_ne_zero hxne, hval_x]
    by_cases hle : (s * (x : ZMod p)).val ≤ m
    · have hRz : Rz (s * (x : ZMod p)) = (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = -(x : ZMod p) := by
        rw [hRz, ZMod.natCast_zmod_val, ← mul_assoc, ← sq, hs, neg_one_mul]
      rw [hmul, hval_negx]
      have hgt : ¬ p - x ≤ m := by omega
      simp [hle, hgt]
    · have hlt_sx : (s * (x : ZMod p)).val < p := (s * (x : ZMod p)).val_lt
      have hRz : Rz (s * (x : ZMod p)) = p - (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hcast_Rz : (Rz (s * (x : ZMod p)) : ZMod p) = -(s * (x : ZMod p)) := by
        rw [hRz, Nat.cast_sub (le_of_lt hlt_sx), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = (x : ZMod p) := by
        rw [hcast_Rz, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg]
      rw [hmul, hval_x]
      simp [hle, h2]
  let I := Finset.Icc 1 m
  let Pset := I.filter (fun x => ε x = true)
  let Mset := I.filter (fun x => ε x = false)
  have hP_eq_M : Pset.card = Mset.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hε_τ x hx.1.1 hx.1.2, hx.2]; rfl⟩
    · intro x hx y hy hxy
      simp only [Pset, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      refine ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, ?_⟩, hτ_inv y hy.1.1 hy.1.2⟩
      rw [hε_τ y hy.1.1 hy.1.2, hy.2]; rfl
  have hP_plus_M : Pset.card + Mset.card = m := by
    have hdisj : Disjoint Pset Mset := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : Pset ∪ Mset = I := by
      ext x; simp only [Pset, Mset, Finset.mem_union, Finset.mem_filter]
      cases ε x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hP_card : Pset.card = t := by omega
  have hM_card : Mset.card = t := by omega
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  let T_eps := T.filter (fun xy => ε xy.1 ≠ ε xy.2)
  have hinv_eq_eps : T_inv.card = T_eps.card := by
    symm
    apply Finset.card_bij (fun xy _ => (xy.2 - xy.1, min (xy.1 + xy.2) (p - (xy.1 + xy.2))))
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, heps⟩
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      set u : ZMod p := s * (x : ZMod p)
      set v : ZMod p := s * (y : ZMod p)
      have h1 : τ (y - x) = Rz (v - u) := by
        dsimp [τ, u, v]; rw [Nat.cast_sub (le_of_lt hlt), mul_sub]
      have h2 : τ (min (x + y) (p - (x + y))) = Rz (v + u) := by
        have hsum_lt : x + y < p := by omega
        have hmin_eq : min (x + y) (p - (x + y)) = Rz ((x + y : ℕ) : ZMod p) := by
          rw [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
        dsimp [τ, u, v]; rw [hmin_eq]
        rcases Rz_cast_eq_or_neg ((x + y : ℕ) : ZMod p) with h | h
        · rw [h, Nat.cast_add, mul_add, add_comm]
        · rw [h, mul_neg, Rz_neg, Nat.cast_add, mul_add, add_comm]
      rw [h1, h2]
      have hu_ne : u ≠ 0 := mul_ne_zero hs_ne (hcast_ne x hx1 hx2)
      have hv_ne : v ≠ 0 := mul_ne_zero hs_ne (hcast_ne y hy1 hy2)
      have huv : u ≠ v := by
        intro h
        have hxy_z : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ hs_ne h
        have hval := congrArg ZMod.val hxy_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have huv' : u + v ≠ 0 := by
        intro h
        have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by
          apply mul_left_cancel₀ hs_ne
          rw [mul_zero, Nat.cast_add, mul_add]; exact h
        have hdvd := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [Rz_add_lt_sub_iff hodd hu_ne hv_ne huv huv']
      exact heps
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro ⟨X, Y⟩ hXY
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hXY
      rcases hXY with ⟨⟨⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩, hXYlt⟩, hτlt⟩
      let x := if X % 2 = Y % 2 then (Y - X) / 2 else (p - Y - X) / 2
      let y := if X % 2 = Y % 2 then (Y + X) / 2 else (p - Y + X) / 2
      have hx1 : 1 ≤ x := by dsimp [x]; split_ifs <;> omega
      have hx2 : x ≤ m := by dsimp [x]; split_ifs <;> omega
      have hy1 : 1 ≤ y := by dsimp [y]; split_ifs <;> omega
      have hy2 : y ≤ m := by dsimp [y]; split_ifs <;> omega
      have hlt : x < y := by dsimp [x, y]; split_ifs <;> omega
      have hΦ1 : y - x = X := by dsimp [x, y]; split_ifs <;> omega
      have hΦ2 : min (x + y) (p - (x + y)) = Y := by dsimp [x, y]; split_ifs <;> omega
      refine ⟨(x, y), ?_, Prod.ext hΦ1 hΦ2⟩
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, ?_⟩
      set u : ZMod p := s * (x : ZMod p)
      set v : ZMod p := s * (y : ZMod p)
      have h1 : τ X = Rz (v - u) := by
        rw [← hΦ1]; dsimp [τ, u, v]; rw [Nat.cast_sub (le_of_lt hlt), mul_sub]
      have h2 : τ Y = Rz (v + u) := by
        rw [← hΦ2]
        have hsum_lt : x + y < p := by omega
        have hmin_eq : min (x + y) (p - (x + y)) = Rz ((x + y : ℕ) : ZMod p) := by
          rw [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
        dsimp [τ, u, v]; rw [hmin_eq]
        rcases Rz_cast_eq_or_neg ((x + y : ℕ) : ZMod p) with h | h
        · rw [h, Nat.cast_add, mul_add, add_comm]
        · rw [h, mul_neg, Rz_neg, Nat.cast_add, mul_add, add_comm]
      rw [h1, h2] at hτlt
      have hu_ne : u ≠ 0 := mul_ne_zero hs_ne (hcast_ne x hx1 hx2)
      have hv_ne : v ≠ 0 := mul_ne_zero hs_ne (hcast_ne y hy1 hy2)
      have huv : u ≠ v := by
        intro h
        have hxy_z : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ hs_ne h
        have hval := congrArg ZMod.val hxy_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have huv' : u + v ≠ 0 := by
        intro h
        have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by
          apply mul_left_cancel₀ hs_ne
          rw [mul_zero, Nat.cast_add, mul_add]; exact h
        have hdvd := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (Rz_add_lt_sub_iff hodd hu_ne hv_ne huv huv').mp hτlt
  have heps_card : T_eps.card = t * t := by
    have hpm : Pset.card * Mset.card = t * t := by rw [hP_card, hM_card]
    rw [← hpm, ← Finset.card_product]
    symm
    apply Finset.card_bij (fun uv _ => (min uv.1 uv.2, max uv.1 uv.2))
    · intro ⟨u, v⟩ huv
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at huv
      have hne : u ≠ v := by intro h; rw [h, huv.2.2] at huv; exact Bool.noConfusion huv.1.2
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        exact ⟨⟨⟨huv.1.1, huv.2.1⟩, h⟩, by rw [huv.1.2, huv.2.2]; decide⟩
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        exact ⟨⟨⟨huv.2.1, huv.1.1⟩, h⟩, by rw [huv.2.2, huv.1.2]; decide⟩
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      have hne1 : u1 ≠ v1 := by intro h; rw [h, h1.2.2] at h1; exact Bool.noConfusion h1.1.2
      have hne2 : u2 ≠ v2 := by intro h; rw [h, h2.2.2] at h2; exact Bool.noConfusion h2.1.2
      rcases lt_or_gt_of_ne hne1 with ha | ha <;> rcases lt_or_gt_of_ne hne2 with hb | hb
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        exact Prod.ext heq.1 heq.2
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        rw [← heq.1, h1.1.2] at h2; exact Bool.noConfusion h2.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        rw [heq.1, h2.1.2] at h1; exact Bool.noConfusion h1.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hlt⟩, heps⟩
      cases hεx : ε x <;> cases hεy : ε y
      · rw [hεx, hεy] at heps; exact absurd rfl heps
      · refine ⟨(y, x), ?_, Prod.ext (min_eq_right (le_of_lt hlt)) (max_eq_left (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hy, hεy⟩, ⟨hx, hεx⟩⟩
      · refine ⟨(x, y), ?_, Prod.ext (min_eq_left (le_of_lt hlt)) (max_eq_right (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx, hεx⟩, ⟨hy, hεy⟩⟩
      · rw [hεx, hεy] at heps; exact absurd rfl heps
  exact hinv_eq_eps.trans heps_card

private lemma case_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    N p % 2 = ((p + 1) / 8) % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2 with hm_def
  set t := (p - 1) / 4 with ht_def
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have ht_pos : 0 < t := by have := hp.two_le; omega
  -- 1. Choose s : ZMod p with s^2 = -1
  obtain ⟨s, hs'⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs : s ^ 2 = -1 := by rw [sq, ← hs']
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := by rw [← h]
        _ = 0 := add_neg_cancel 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Helper: nonzero cast for x ∈ [1, m]
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 2. Define involution τ
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hτ_ne : ∀ x, 1 ≤ x → x ≤ m → τ x ≠ x := by
    intro x h1 h2 heq
    have hR : Rz (s * (x : ZMod p)) = Rz (x : ZMod p) := by
      rw [Rz_natCast_of_le h2]; exact heq
    rw [Rz_eq_iff] at hR
    have hxne := hcast_ne x h1 h2
    rcases hR with h | h
    · have hs1 : s = 1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, one_pow] at hs
      exact h1_ne_neg1 hs
    · have hs1 : s = -1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, neg_one_sq] at hs
      exact h1_ne_neg1 hs
  have hτ_sq : ∀ x, R (τ x ^ 2) p = R (x ^ 2) p := by
    intro x
    rw [R_eq_Rz, R_eq_Rz]
    push_cast
    dsimp [τ]
    rw [Rz_cast_sq, mul_pow, hs, neg_one_mul, Rz_neg]
  have hR_sq_eq : ∀ x y, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m →
      (R (x ^ 2) p = R (y ^ 2) p ↔ y = x ∨ y = τ x) := by
    intro x y hx1 hx2 hy1 hy2
    constructor
    · intro h
      rw [R_eq_Rz, R_eq_Rz, Rz_eq_iff] at h
      push_cast at h
      rcases h with hsq | hneg
      · left
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        have hR : Rz (x : ZMod p) = Rz (y : ZMod p) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hx2, Rz_natCast_of_le hy2] at hR
        exact hR.symm
      · right
        have hsq2 : (y : ZMod p) ^ 2 = (s * (x : ZMod p)) ^ 2 := by
          rw [mul_pow, hs, neg_one_mul]; exact neg_eq_iff_eq_neg.mp hneg.symm
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
        have hR : Rz (y : ZMod p) = Rz (s * (x : ZMod p)) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hy2] at hR
        exact hR
    · rintro (rfl | rfl)
      · rfl
      · exact (hτ_sq x).symm
  -- 3. inv(τ) = t * t (via standalone lemma)
  let I := Finset.Icc 1 m
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  have hinv_card : T_inv.card = t * t := inv_tau_eq_sq hp hp4 s hs
  -- 4. Orbit decomposition: T_inv.card = t + T_inv_diff.card, and T_inv_diff.card ≡ 2 * N p (mod 4)
  let A := I.filter (fun x => x < τ x)
  let B := I.filter (fun x => τ x < x)
  have hA_eq_B : A.card = B.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hτ_inv x hx.1.1 hx.1.2]; exact hx.2⟩
    · intro x hx y hy hxy
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      exact ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, by rw [hτ_inv y hy.1.1 hy.1.2]; exact hy.2⟩,
        hτ_inv y hy.1.1 hy.1.2⟩
  have hA_plus_B : A.card + B.card = m := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : A ∪ B = I := by
      ext x; simp only [A, B, I, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne (hτ_ne x h.1 h.2) with hlt | hgt
        · right; exact ⟨h, hlt⟩
        · left; exact ⟨h, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hA_card : A.card = t := by omega
  let orb : ℕ → ℕ := fun x => min x (τ x)
  have horb_mem : ∀ x, 1 ≤ x → x ≤ m → orb x ∈ A := by
    intro x h1 h2
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc, orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
      exact ⟨hτ_mem x h1 h2, hlt⟩
    · rw [min_eq_left (le_of_lt hgt)]
      exact ⟨⟨h1, h2⟩, hgt⟩
  have horb_eq : ∀ x, 1 ≤ x → x ≤ m → x = orb x ∨ x = τ (orb x) := by
    intro x h1 h2
    dsimp [orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · right; rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
    · left; rw [min_eq_left (le_of_lt hgt)]
  have horb_of_A : ∀ a ∈ A, orb a = a ∧ orb (τ a) = a := by
    intro a ha
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
    constructor
    · simp [orb, le_of_lt ha.2]
    · simp [orb, hτ_inv a ha.1.1 ha.1.2, le_of_lt ha.2]
  -- Split T_inv into same-orbit (size t) and diff-orbit
  let T_inv_same := T_inv.filter (fun xy => orb xy.1 = orb xy.2)
  let T_inv_diff := T_inv.filter (fun xy => orb xy.1 ≠ orb xy.2)
  have hT_inv_split : T_inv.card = T_inv_same.card + T_inv_diff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext xy; simp only [T_inv_same, T_inv_diff, Finset.mem_union, Finset.mem_filter]
      by_cases h : orb xy.1 = orb xy.2 <;> simp [h]
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsame_card : T_inv_same.card = t := by
    rw [← hA_card]
    symm
    apply Finset.card_bij (fun a _ => (a, τ a))
    · intro a ha
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨ha.1, hτ_mem a ha.1.1 ha.1.2⟩, ha.2⟩, ?_⟩, ?_⟩
      · rw [hτ_inv a ha.1.1 ha.1.2]; exact ha.2
      · have hA_mem : a ∈ A := by simp [A, I, ha]
        rw [(horb_of_A a hA_mem).1, (horb_of_A a hA_mem).2]
    · intro a _ b _ hab; exact (Prod.mk.inj hab).1
    · intro ⟨x, y⟩ hxy
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, _⟩, horb⟩
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← horb] at hy_or
      rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
      · omega
      · refine ⟨x, ?_, Prod.ext rfl (by rw [← hx] at hy; exact hy.symm)⟩
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx1, hx2⟩, by rw [← hx] at hy; omega⟩
      · have hA_ox := horb_mem x hx1 hx2
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hA_ox
        omega
      · omega
  -- Define T_N (with N p = T_N.card) and fiber map onto T_A
  let T_N := T.filter (fun xy => R (xy.2 ^ 2) p < R (xy.1 ^ 2) p)
  have hN_card : N p = T_N.card := by
    rw [N_eq_Icc_card hp hp2]
    congr 1; ext xy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    tauto
  let T_A := (A ×ˢ A).filter (fun ac => ac.1 < ac.2)
  let fpair : ℕ × ℕ → ℕ × ℕ := fun xy => (min (orb xy.1) (orb xy.2), max (orb xy.1) (orb xy.2))
  have hmaps_inv : ∀ xy ∈ T_inv_diff, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_inv_diff, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, _⟩, _⟩, hne⟩
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  have hmaps_N : ∀ xy ∈ T_N, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hRlt⟩
    have hne : orb x ≠ orb y := by
      intro heq
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← heq] at hy_or
      have hReq : R (x ^ 2) p = R (y ^ 2) p := by
        rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
        · rw [hx, hy]
        · rw [hx, hy, hτ_sq]
        · rw [hx, hy, hτ_sq]
        · rw [hx, hy]
      omega
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_inv] at hT_inv_split
  have hN_sum : N p = ∑ ac ∈ T_A, (T_N.filter (fun xy => fpair xy = ac)).card := by
    rw [hN_card, Finset.card_eq_sum_card_fiberwise hmaps_N]
  -- Compare fibers mod 4 for each (a, c) ∈ T_A!
  have hfiber_mod : ∀ ac ∈ T_A,
      (T_inv_diff.filter (fun xy => fpair xy = ac)).card % 4 =
      (2 * (T_N.filter (fun xy => fpair xy = ac)).card) % 4 := by
    intro ⟨a, c⟩ hac
    simp only [T_A, A, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hac
    rcases hac with ⟨⟨⟨⟨ha1, ha2⟩, hab⟩, ⟨⟨hc1, hc2⟩, hcd⟩⟩, hac_lt⟩
    set b := τ a
    set d := τ c
    have hb_mem := hτ_mem a ha1 ha2
    have hd_mem := hτ_mem c hc1 hc2
    have hτa : τ a = b := rfl
    have hτc : τ c = d := rfl
    have hτb : τ b = a := hτ_inv a ha1 ha2
    have hτd : τ d = c := hτ_inv c hc1 hc2
    have hA_a : a ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ha1, ha2⟩, hab⟩
    have hA_c : c ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hc1, hc2⟩, hcd⟩
    have horb_a : orb a = a := (horb_of_A a hA_a).1
    have horb_b : orb b = a := (horb_of_A a hA_a).2
    have horb_c : orb c = c := (horb_of_A c hA_c).1
    have horb_d : orb d = c := (horb_of_A c hA_c).2
    have hbc : b ≠ c := by
      intro h; have := congrArg orb h; rw [horb_b, horb_c] at this; omega
    have hbd : b ≠ d := by
      intro h; have := congrArg orb h; rw [horb_b, horb_d] at this; omega
    have hRne : R (a ^ 2) p ≠ R (c ^ 2) p := by
      intro h
      rw [hR_sq_eq a c ha1 ha2 hc1 hc2] at h
      rcases h with h | h <;> omega
    have hRb : R (b ^ 2) p = R (a ^ 2) p := hτ_sq a
    have hRd : R (d ^ 2) p = R (c ^ 2) p := hτ_sq c
    -- Explicit 4-element fiber F = {mk a c, mk a d, mk b c, mk b d}
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    have hF_eq : T.filter (fun xy => fpair xy = (a, c)) = F := by
      ext ⟨x, y⟩
      simp only [F, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hfp⟩
        dsimp [fpair] at hfp
        have hox_oy : (orb x = a ∧ orb y = c) ∨ (orb x = c ∧ orb y = a) := by
          rcases le_total (orb x) (orb y) with h | h
          · rw [min_eq_left h, max_eq_right h] at hfp; left; exact Prod.mk.inj hfp
          · rw [min_eq_right h, max_eq_left h] at hfp
            right; exact ⟨(Prod.mk.inj hfp).2, (Prod.mk.inj hfp).1⟩
        have hx_or := horb_eq x hx1 hx2
        have hy_or := horb_eq y hy1 hy2
        rcases hox_oy with ⟨hox, hoy⟩ | ⟨hox, hoy⟩
        · rw [hox, hτa] at hx_or; rw [hoy, hτc] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · rw [hox, hτc] at hx_or; rw [hoy, hτa] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      · rintro (h | h | h | h) <;> (have h' := Prod.mk.inj h; rcases h' with ⟨rfl, rfl⟩)
        · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt),
            horb_a, horb_c]
        · have had : a < d := lt_trans hac_lt hcd
          refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt had), max_eq_right (le_of_lt had),
            horb_a, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbc with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_c, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_c, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbd with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_d, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
    have hinv_F : T_inv_diff.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => τ xy.2 < τ xy.1) := by
      rw [← hF_eq]
      ext xy
      simp only [T_inv_diff, T_inv, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hT, hτ⟩, _⟩, hfp⟩; exact ⟨⟨hT, hfp⟩, hτ⟩
      · rintro ⟨⟨hT, hfp⟩, hτ⟩
        have hne : orb xy.1 ≠ orb xy.2 := by
          intro h; dsimp [fpair] at hfp; rw [h, min_self, max_self] at hfp
          have := Prod.mk.inj hfp; omega
        exact ⟨⟨⟨hT, hτ⟩, hne⟩, hfp⟩
    have hN_F : T_N.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => R (xy.2 ^ 2) p < R (xy.1 ^ 2) p) := by
      rw [← hF_eq]
      ext xy
      simp only [T_N, Finset.mem_filter]
      exact ⟨fun ⟨⟨hT, hR⟩, hfp⟩ => ⟨⟨hT, hfp⟩, hR⟩, fun ⟨⟨hT, hfp⟩, hR⟩ => ⟨⟨hT, hR⟩, hfp⟩⟩
    rw [hinv_F, hN_F]
    exact four_pair_mod_four hab hcd hac_lt hbc hbd hRne τ hτa hτb hτc hτd
      (fun u => R (u ^ 2) p) rfl hRb rfl hRd
  -- Sum mod 4 and conclude!
  have hsum_mod : (∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card) % 4 =
      (2 * N p) % 4 := by
    rw [hN_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl hfiber_mod
  rw [hinv_card, hsame_card] at hT_inv_split
  set S := ∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card
  have hS_eq : t * t = t + S := hT_inv_split
  set q := t / 4
  have ht_mod : t = 4 * q + t % 4 := (Nat.div_add_mod t 4).symm
  have ht2 : t * t = 4 * (4 * q ^ 2 + 2 * q * (t % 4)) + (t % 4) * (t % 4) := by
    have := ht_mod; calc t * t = (4 * q + t % 4) * (4 * q + t % 4) := by rw [← this]
      _ = 4 * (4 * q ^ 2 + 2 * q * (t % 4)) + (t % 4) * (t % 4) := by ring
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h <;>
    (rw [h] at ht2; omega)

end OMA.A319894SquareParity

open Finset Equiv Function
open OMA.S_oeis_a319894 (R r)

namespace OMA.A319894Proof

private theorem rep_le (a p : ℕ) (hp : p % 2 = 1) : R a p ≤ (p - 1) / 2 := by
  unfold R
  have hm := Nat.mod_lt a (show 0 < p by omega)
  omega

private theorem rep_sign (a p : ℕ) [Fact p.Prime] :
    (R a p : ZMod p) = (a : ZMod p) ∨ (R a p : ZMod p) = -(a : ZMod p) := by
  have hm : ((a % p : ℕ) : ZMod p) = a := (ZMod.natCast_mod a p)
  unfold R
  by_cases h : a % p ≤ p - a % p
  · exact Or.inl (by rw [min_eq_left h, hm])
  · right
    rw [min_eq_right (by omega : p - a % p ≤ a % p),
      Nat.cast_sub ((Nat.mod_lt a (Fact.out : p.Prime).pos).le), ZMod.natCast_self, hm, zero_sub]

private theorem reps_unique {p a b : ℕ} (hp : 0 < p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2)
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p)) : a = b := by
  rcases h with h | h
  · simpa [ZMod.val_natCast_of_lt (show a < p by omega),
      ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val h
  · have hz : ((a + b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    by_contra hne
    have hsum : 0 < a + b := by omega
    have := Nat.le_of_dvd hsum hd
    omega

private theorem rep_pos {p a : ℕ} [Fact p.Prime] (h : (a : ZMod p) ≠ 0) : 0 < R a p := by
  by_contra! hn
  have hz : R a p = 0 := by omega
  rcases rep_sign a p with h' | h'
  · exact h (by simpa [hz] using h'.symm)
  · exact h (by simpa [hz] using h'.symm)

private theorem fin_cast_ne_zero {p : ℕ} (hp : 0 < p) (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (Nat.succ_pos i.val) hd
  omega

private theorem odd_of_fin {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) : p % 2 = 1 := by
  have hi := i.isLt
  rcases (Fact.out : p.Prime).eq_two_or_odd with he | ho
  · omega
  · exact ho

private def squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    Fin ((p - 1) / 2) :=
  ⟨R ((i.val + 1) ^ 2) p - 1, by
    have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
    have hle := rep_le ((i.val + 1) ^ 2) p (odd_of_fin i)
    omega⟩

private theorem succ_squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep i).val + 1 = R ((i.val + 1) ^ 2) p := by
  have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
  change _ - 1 + 1 = _
  omega

private theorem squareRep_injective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Injective (squareRep (p := p)) := by
  intro i j hij
  have hrep : R ((i.val + 1) ^ 2) p = R ((j.val + 1) ^ 2) p := by
    rw [← succ_squareRep i, ← succ_squareRep j, hij]
  have hsign :
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = ((j.val + 1 : ℕ) : ZMod p) ^ 2 ∨
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = -(((j.val + 1 : ℕ) : ZMod p) ^ 2) := by
    rcases rep_sign ((i.val + 1) ^ 2) p with h | h <;>
      rcases rep_sign ((j.val + 1) ^ 2) p with k | k <;>
      rw [hrep] at h <;>
      simp only [Nat.cast_pow] at h k <;>
      first | exact Or.inl (h.symm.trans k) | exact Or.inr (h.symm.trans k)
            | exact Or.inl (neg_injective (h.symm.trans k))
            | exact Or.inr (neg_eq_iff_eq_neg.mp (h.symm.trans k))
  have hrep' : i.val + 1 = j.val + 1 := by
    apply reps_unique (Fact.out : p.Prime).pos (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)
    rcases hsign with h | h
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    · exfalso
      apply (ZMod.exists_sq_eq_neg_one_iff.not.mpr (not_not.mpr hp))
      have hj := fin_cast_ne_zero (Fact.out : p.Prime).pos j
      refine ⟨((i.val + 1 : ℕ) : ZMod p) / ((j.val + 1 : ℕ) : ZMod p), ?_⟩
      rw [← pow_two, div_pow, h, neg_div, div_self (pow_ne_zero _ hj)]
  exact Fin.ext (Nat.succ.inj hrep')

private theorem rep_square_square {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep (squareRep i)).val + 1 = R ((i.val + 1) ^ 4) p := by
  rw [succ_squareRep, succ_squareRep]
  apply reps_unique (Fact.out : p.Prime).pos (rep_le _ _ (odd_of_fin i)) (rep_le _ _ (odd_of_fin i))
  have h := rep_sign (R ((i.val + 1) ^ 2) p ^ 2) p
  have k := rep_sign ((i.val + 1) ^ 4) p
  have hk : ((R ((i.val + 1) ^ 2) p ^ 2 : ℕ) : ZMod p) =
      ((((i.val + 1) ^ 4 : ℕ)) : ZMod p) := by
    rw [Nat.cast_pow]
    rcases rep_sign ((i.val + 1) ^ 2) p with u | u <;>
      rw [u, Nat.cast_pow, Nat.cast_pow] <;> ring
  rw [hk] at h
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k.symm)
  · exact Or.inr (h.trans (by simpa using congrArg Neg.neg k.symm))
  · exact Or.inr (h.trans (congrArg Neg.neg k.symm))
  · exact Or.inl (h.trans k.symm)

/-- The inversion count of fourth powers is even when squaring is a permutation. -/
private theorem even_inversions {p : ℕ} (hprime : p.Prime) (hp : p % 4 = 3) :
    r p % 2 = 0 := by
  let : Fact p.Prime := ⟨hprime⟩
  let m := (p - 1) / 2
  let q : Equiv.Perm (Fin m) := Equiv.ofBijective squareRep
    (Finite.injective_iff_bijective.mp (squareRep_injective hp))
  let f := q * q
  have hf (i : Fin m) : (f i).val + 1 = R ((i.val + 1) ^ 4) p :=
    rep_square_square i
  let T := (Equiv.Perm.finPairsLT m).filter (fun a => f a.1 ≤ f a.2)
  have hsign : Equiv.Perm.signAux f = (-1 : ℤˣ) ^ T.card := by
    simp [Equiv.Perm.signAux, Finset.prod_ite, T]
  have hcard : T.card = r p := by
    unfold r
    refine Finset.card_nbij (fun a : Σ _ : Fin m, Fin m => (a.2.val + 1, a.1.val + 1)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      have h' : j < i ∧ f i ≤ f j := by
        simpa [T, Equiv.Perm.mem_finPairsLT] using h
      have hlt : f i < f j := lt_of_le_of_ne h'.2 (f.injective.ne (ne_of_gt h'.1))
      simp only [SetLike.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rw [← hf i, ← hf j]
      exact ⟨⟨⟨by omega, Nat.succ_le_of_lt j.isLt⟩, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩⟩,
        Nat.succ_lt_succ h'.1, Nat.succ_lt_succ hlt⟩
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      exact Sigma.ext (Fin.ext (by simpa using congrArg Prod.snd h))
        (heq_of_eq (Fin.ext (by simpa using congrArg Prod.fst h)))
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hij, hr⟩ := h
      let i' : Fin m := ⟨i - 1, by dsimp [m]; omega⟩
      let j' : Fin m := ⟨j - 1, by dsimp [m]; omega⟩
      have hi'' : i'.val + 1 = i := by dsimp [i']; omega
      have hj'' : j'.val + 1 = j := by dsimp [j']; omega
      refine ⟨⟨j', i'⟩, ?_, Prod.ext hi'' hj''⟩
      simp only [Finset.mem_coe, T, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      refine ⟨by change i'.val < j'.val; omega, ?_⟩
      rw [← hi'', ← hj'', ← hf i', ← hf j'] at hr
      change (f j').val ≤ (f i').val
      omega
  change Equiv.Perm.signAux (q * q) = (-1 : ℤˣ) ^ T.card at hsign
  rw [hcard, Equiv.Perm.signAux_mul, Int.units_mul_self, Int.units_pow_eq_pow_mod_two] at hsign
  by_contra h
  rw [show r p % 2 = 1 by omega] at hsign
  norm_num at hsign

private def invPairs (I : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ I).filter (fun xy => xy.1 < xy.2 ∧ f xy.2 < f xy.1)

private def tiedInversions (I : Finset ℕ) (f g : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (invPairs I f).filter (fun xy => g xy.1 = g xy.2)

/-- Changing the order of whole fibers of an invariant involution changes the
inversion count by an even number. Inversions that become ties are counted separately. -/
private theorem inversion_parity (I : Finset ℕ) (f g τ : ℕ → ℕ)
    (hτmem : ∀ x ∈ I, τ x ∈ I) (hττ : ∀ x ∈ I, τ (τ x) = x)
    (hτne : ∀ x ∈ I, τ x ≠ x) (hfτ : ∀ x ∈ I, f (τ x) = f x)
    (hgτ : ∀ x ∈ I, g (τ x) = g x)
    (hfg : ∀ x y, f x = f y → g x = g y) :
    (invPairs I f).card % 2 = ((invPairs I g).card + (tiedInversions I f g).card) % 2 := by
  let A := invPairs I f
  let B := invPairs I g
  let C := tiedInversions I f g
  let A' := A \ C
  let D := (I ×ˢ I).filter (fun xy => f xy.1 < f xy.2 ∧ g xy.2 < g xy.1)
  let E := (A' \ B) ∪ (B \ A')
  have hA : A'.card + C.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hE : E.card + 2 * (A' ∩ B).card = A'.card + B.card := by
    have hdisj : Disjoint (A' \ B) (B \ A') := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_sdiff]
      tauto
    dsimp [E]
    rw [Finset.card_union_of_disjoint hdisj]
    have hleft := Finset.card_sdiff_add_card_inter A' B
    have hright := Finset.card_sdiff_add_card_inter B A'
    rw [Finset.inter_comm B A'] at hright
    omega
  have memE (x y : ℕ) : (x, y) ∈ E ↔ x ∈ I ∧ y ∈ I ∧ x < y ∧
      ((f x < f y ∧ g y < g x) ∨ (f y < f x ∧ g x < g y)) := by
    dsimp [E, A', A, B, C, invPairs, tiedInversions]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product]
    have h := hfg x y
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> (simp [hx, hy] <;> omega)
  let sortIndex (xy : ℕ × ℕ) : ℕ × ℕ := if xy.1 < xy.2 then xy else xy.swap
  let sortValue (xy : ℕ × ℕ) : ℕ × ℕ := if f xy.1 < f xy.2 then xy else xy.swap
  have hDE : D.card = E.card := by
    apply Finset.card_nbij' sortIndex sortValue
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_product] at h
      have hne : x ≠ y := fun he => h.2.1.ne (congrArg f he)
      by_cases hxy : x < y
      · simp only [sortIndex, if_pos hxy, Finset.mem_coe, memE]
        exact ⟨h.1.1, h.1.2, hxy, Or.inl h.2⟩
      · simp only [sortIndex, if_neg hxy, Prod.swap, Finset.mem_coe, memE]
        exact ⟨h.1.2, h.1.1, lt_of_le_of_ne (Nat.le_of_not_gt hxy) hne.symm, Or.inr h.2⟩
    · rintro ⟨x, y⟩ h
      rw [Finset.mem_coe, memE] at h
      rcases h with ⟨hx, hy, _, hxy | hyx⟩
      · simpa [sortValue, hxy.1, D] using And.intro (And.intro hx hy) hxy
      · have hn := hyx.1.not_gt
        simpa [sortValue, hn, D, Prod.swap] using And.intro (And.intro hy hx) hyx
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_product] at h
      by_cases hxy : x < y
      · simp [sortValue, sortIndex, hxy, h.2.1]
      · simp [sortValue, sortIndex, hxy, h.2.1.not_gt, Prod.swap]
    · rintro ⟨x, y⟩ h
      rw [Finset.mem_coe, memE] at h
      rcases h with ⟨_, _, hxy, h | h⟩
      · simp [sortIndex, sortValue, hxy, h.1]
      · simp [sortIndex, sortValue, hxy.not_gt, h.1.not_gt, Prod.swap]
  let toggle (xy : ℕ × ℕ) : ℕ × ℕ := (τ xy.1, xy.2)
  have toggle_mem {xy : ℕ × ℕ} (h : xy ∈ D) : toggle xy ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨hτmem _ h.1.1, h.1.2⟩, by simpa [toggle, hfτ _ h.1.1, hgτ _ h.1.1] using h.2⟩
  have first_mem {xy : ℕ × ℕ} (h : xy ∈ D) : xy.1 ∈ I :=
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  let key (xy : ℕ × ℕ) := xy.1 < τ xy.1
  have htog {xy : ℕ × ℕ} (h : xy ∈ D) : toggle (toggle xy) = xy := by
    simp [toggle, hττ _ (first_mem h)]
  have hflip {xy : ℕ × ℕ} (h : xy ∈ D) : key (toggle xy) ↔ ¬ key xy := by
    have hi := first_mem h
    have hne := hτne _ hi
    simp only [key, toggle, hττ _ hi]
    omega
  have hD : (D.filter key).card = (D.filter fun xy => ¬ key xy).card := by
    apply Finset.card_nbij' toggle toggle
    · intro xy h
      have h' := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨toggle_mem h'.1, fun hcontra => (hflip h'.1).mp hcontra h'.2⟩)
    · intro xy h
      have h' := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨toggle_mem h'.1, (hflip h'.1).mpr h'.2⟩)
    · intro xy h
      exact htog (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
    · intro xy h
      exact htog (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) key
  change A.card % 2 = (B.card + C.card) % 2
  omega

private theorem same_rep_iff {p a b : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p) := by
  have ha := rep_sign a p
  have hb := rep_sign b p
  constructor
  · intro h
    rw [h] at ha
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.symm.trans hb)
    · exact Or.inr (ha.symm.trans hb)
    · exact Or.inr (neg_eq_iff_eq_neg.mp (ha.symm.trans hb))
    · exact Or.inl (neg_injective (ha.symm.trans hb))
  · intro h
    refine reps_unique (Fact.out : p.Prime).pos (rep_le a p hp) (rep_le b p hp) ?_
    rcases h with h | h <;> rw [h] at ha <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (try simp only [neg_neg] at ha) <;>
      first | exact Or.inl (ha.trans hb.symm) | exact Or.inr (ha.trans (congrArg Neg.neg hb.symm))
            | exact Or.inr (ha.trans (by simpa using congrArg Neg.neg hb.symm))

private def indices (p : ℕ) : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)

private def squared (p x : ℕ) : ℕ := R (x ^ 2) p

private def fourth (p x : ℕ) : ℕ := R (x ^ 4) p

private theorem cast_ne_zero_of_mem {p x : ℕ} (hx : x ∈ indices p) : (x : ZMod p) ≠ 0 := by
  intro hz
  simp only [indices, Finset.mem_Icc] at hx
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (show 0 < x by omega) hd
  omega

private theorem fourth_eq_of_squared_eq {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    {x y : ℕ} (h : squared p x = squared p y) : fourth p x = fourth p y := by
  simp only [squared, fourth, same_rep_iff hp, Nat.cast_pow] at h ⊢
  left
  have he (z : ZMod p) : (z ^ 2) ^ 2 = z ^ 4 := by ring
  rcases h with h | h
  · have hh := congrArg (fun z : ZMod p => z ^ 2) h
    change ((x : ZMod p) ^ 2) ^ 2 = ((y : ZMod p) ^ 2) ^ 2 at hh
    rwa [he, he] at hh
  · have hh := congrArg (fun z : ZMod p => z ^ 2) h
    change ((x : ZMod p) ^ 2) ^ 2 = (-((y : ZMod p) ^ 2)) ^ 2 at hh
    rwa [neg_sq, he, he] at hh

/-- For primes congruent to 1 mod 4, inversions of fourth powers are obtained
from those of squares by dropping the pairs that become ties, modulo two. -/
private theorem fourth_parity {p : ℕ} (hprime : p.Prime) (hp : p % 4 = 1) :
    (invPairs (indices p) (squared p)).card % 2 =
      (r p + (tiedInversions (indices p) (squared p) (fourth p)).card) % 2 := by
  let : Fact p.Prime := ⟨hprime⟩
  have ho : p % 2 = 1 := by omega
  obtain ⟨s, hs'⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  have hs : s ^ 2 = -1 := by rw [sq, ← hs']
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hn : (1 : ZMod p) ≠ -1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := congrArg (1 + ·) h
        _ = 0 := by simp
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hprime.two_le
    omega
  let τ (x : ℕ) : ℕ := R (s.val * x) p
  have hτcast (x : ℕ) : (τ x : ZMod p) = s * x ∨ (τ x : ZMod p) = -(s * x) := by
    simpa only [τ, Nat.cast_mul, ZMod.natCast_zmod_val] using rep_sign (s.val * x) p
  have hτmem (x : ℕ) (hx : x ∈ indices p) : τ x ∈ indices p := by
    have hz : ((s.val * x : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact mul_ne_zero hs0 (cast_ne_zero_of_mem hx)
    have hl := rep_pos hz
    exact Finset.mem_Icc.mpr ⟨hl, rep_le _ _ ho⟩
  have hτinv (x : ℕ) (hx : x ∈ indices p) : τ (τ x) = x := by
    refine reps_unique hprime.pos (Finset.mem_Icc.mp (hτmem _ (hτmem _ hx))).2
      (Finset.mem_Icc.mp hx).2 ?_
    rcases hτcast x with h | h <;>
      rcases hτcast (τ x) with k | k <;>
      simp only [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg] at k <;>
      first | exact Or.inl k | exact Or.inr k
  have hτne (x : ℕ) (hx : x ∈ indices p) : τ x ≠ x := by
    intro h
    have nz := cast_ne_zero_of_mem hx
    have hc := hτcast x
    rw [h] at hc
    have hs1 : s = 1 ∨ s = -1 := by
      rcases hc with hc | hc
      · exact Or.inl (mul_right_cancel₀ nz (by simpa only [one_mul] using hc.symm))
      · have hneg : s * (x : ZMod p) = -(x : ZMod p) := neg_eq_iff_eq_neg.mp hc.symm
        exact Or.inr (mul_right_cancel₀ nz (by simpa only [neg_mul, one_mul] using hneg))
    rcases hs1 with hs1 | hs1 <;> simp only [hs1, one_pow, neg_one_sq] at hs <;> exact hn hs
  have hfτ (x : ℕ) (_ : x ∈ indices p) : squared p (τ x) = squared p x := by
    simp only [squared, same_rep_iff ho, Nat.cast_pow]
    right
    rcases hτcast x with h | h <;> simp only [h, neg_sq, mul_pow, hs, neg_one_mul]
  exact inversion_parity (indices p) (squared p) (fourth p) τ hτmem hτinv hτne hfτ
    (fun x hx => fourth_eq_of_squared_eq ho (hfτ x hx)) (fun _ _ => fourth_eq_of_squared_eq ho)

private theorem tied_empty {p : ℕ} (hprime : p.Prime) (hp : p % 8 = 5) :
    tiedInversions (indices p) (squared p) (fourth p) = ∅ := by
  let : Fact p.Prime := ⟨hprime⟩
  have ho : p % 2 = 1 := by omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨hxy, hfour⟩ := Finset.mem_filter.mp h
  obtain ⟨hmem, _, hsq⟩ := Finset.mem_filter.mp hxy
  have hx := cast_ne_zero_of_mem (Finset.mem_product.mp hmem).1
  have hy := cast_ne_zero_of_mem (Finset.mem_product.mp hmem).2
  simp only [fourth, same_rep_iff ho, Nat.cast_pow] at hfour
  rcases hfour with h4 | h4
  · have hh : (((x : ZMod p) ^ 2) ^ 2) = (((y : ZMod p) ^ 2) ^ 2) := by
      rw [← pow_mul, ← pow_mul]
      exact h4
    have heq := (same_rep_iff (a := x ^ 2) (b := y ^ 2) ho).mpr
      (by simpa only [Nat.cast_pow] using sq_eq_sq_iff_eq_or_eq_neg.mp hh)
    exact hsq.ne heq.symm
  · have hF := ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)
    have hdiv : ((x : ZMod p) / (y : ZMod p)) ^ 4 = -1 := by
      rw [div_pow, h4, neg_div, div_self (pow_ne_zero _ hy)]
    have hk : p - 1 = 4 * (2 * (p / 8) + 1) := by omega
    rw [hk, pow_mul, hdiv, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hF
    have hz : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = -1 + 1 := congrArg (· + 1) hF.symm
        _ = 0 := neg_add_cancel 1
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
    omega


open OMA.A319894SquareParity (Rz Rz_neg Rz_pos_and_le Rz_cast_eq_or_neg Rz_natCast_of_le Rz_eq_iff)

private def fold {p : ℕ} (a : ZMod p) (x : ℕ) : ℕ := Rz (a * (x : ZMod p))

private theorem fold_mem {p x : ℕ} [Fact p.Prime] {a : ZMod p}
    (hp : p % 2 = 1) (ha : a ≠ 0) (hx : x ∈ indices p) : fold a x ∈ indices p :=
  Finset.mem_Icc.mpr (Rz_pos_and_le hp (mul_ne_zero ha (cast_ne_zero_of_mem hx)))

private theorem fold_fold {p : ℕ} [Fact p.Prime] (a b : ZMod p) (x : ℕ) :
    fold a (fold b x) = fold (a * b) x := by
  change Rz (a * (Rz (b * (x : ZMod p)) : ZMod p)) = Rz ((a * b) * (x : ZMod p))
  rcases Rz_cast_eq_or_neg (b * (x : ZMod p)) with h | h
  · rw [h, mul_assoc]
  · rw [h, mul_neg, Rz_neg, mul_assoc]

private theorem fold_unit {p x : ℕ} [Fact p.Prime] (hx : x ∈ indices p) :
    fold (1 : ZMod p) x = x := by
  simp only [fold, one_mul]
  exact Rz_natCast_of_le (Finset.mem_Icc.mp hx).2

private theorem fold_unneg {p : ℕ} [Fact p.Prime] (a : ZMod p) (x : ℕ) :
    fold (-a) x = fold a x := by simp [fold, Rz_neg]

private theorem fold_injective {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    Set.InjOn (fold a) (indices p : Set ℕ) := by
  intro x hx y hy h
  have h' := congrArg (fold a⁻¹) h
  rwa [fold_fold, fold_fold, inv_mul_cancel₀ ha, fold_unit (Finset.mem_coe.mp hx),
    fold_unit (Finset.mem_coe.mp hy)] at h'

private theorem filter_fold_card {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (hp : p % 2 = 1) (ha : a ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    ((indices p).filter (fun x => P (fold a x))).card = ((indices p).filter P).card := by
  apply Finset.card_nbij' (fold a) (fold a⁻¹)
  · intro x hx
    have h := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨fold_mem hp ha h.1, h.2⟩)
  · intro x hx
    have h := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨fold_mem hp (inv_ne_zero ha) h.1, ?_⟩)
    rw [fold_fold, mul_inv_cancel₀ ha, fold_unit h.1]
    exact h.2
  · intro x hx
    rw [fold_fold, inv_mul_cancel₀ ha]
    exact fold_unit (Finset.mem_of_mem_filter x (Finset.mem_coe.mp hx))
  · intro x hx
    rw [fold_fold, mul_inv_cancel₀ ha]
    exact fold_unit (Finset.mem_of_mem_filter x (Finset.mem_coe.mp hx))

private theorem xor_card (I : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    (I.filter (fun x => (P x ∧ ¬ Q x) ∨ (Q x ∧ ¬ P x))).card % 2 =
      ((I.filter P).card + (I.filter Q).card) % 2 := by
  let A := I.filter P
  let B := I.filter Q
  have he : I.filter (fun x => (P x ∧ ¬ Q x) ∨ (Q x ∧ ¬ P x)) = (A \ B) ∪ (B \ A) := by
    ext x
    simp only [A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he, Finset.card_union_of_disjoint]
  · have hl := Finset.card_sdiff_add_card_inter A B
    have hr := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hr
    change _ = (A.card + B.card) % 2
    omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff]
    tauto

private theorem zmod_neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have ht : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel 1
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := (Fact.out : p.Prime).two_le
  omega

private theorem eighth_root {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1) :
    ∃ z : ZMod p, z ^ 4 = -1 := by
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq (-1 : ZMod p)).mp
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hpow : u ^ (p / 2) = 1 := by
    rw [show p / 2 = 2 * (2 * (p / 8)) by omega, pow_mul, ← hu, pow_mul, neg_one_sq, one_pow]
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq u).mp ((ZMod.euler_criterion p hu0).mpr hpow)
  refine ⟨z, ?_⟩
  calc z ^ 4 = (z ^ 2) ^ 2 := by ring
    _ = -1 := by rw [← hz, ← hu]

private theorem fold_two {p x : ℕ} [Fact p.Prime] (hx : x ∈ indices p) :
    fold (2 : ZMod p) x = min (2 * x) (p - 2 * x) := by
  have hx' := Finset.mem_Icc.mp hx
  have h : 2 * x < p := by omega
  unfold fold Rz
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ← Nat.cast_mul, ZMod.val_natCast_of_lt h]

private theorem fold_two_order {p x y : ℕ} [Fact p.Prime]
    (hp : p % 2 = 1) (hx : x ∈ indices p) (hy : y ∈ indices p) (hne : x ≠ y) :
    (fold (2 : ZMod p) x < fold (2 : ZMod p) y ↔
      (x < y ∧ ¬ ((p - 1) / 2 < x + y)) ∨ ((p - 1) / 2 < x + y ∧ ¬ x < y)) := by
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  rw [fold_two hx, fold_two hy]
  have hodd : p = 2 * ((p - 1) / 2) + 1 := by omega
  omega

private theorem tied_inversions_parity (I : Finset ℕ) (f g τ : ℕ → ℕ)
    (hmem : ∀ x ∈ I, τ x ∈ I) (htwo : ∀ x ∈ I, τ (τ x) ≠ x)
    (hfn : ∀ x ∈ I, f (τ x) ≠ f x)
    (hg : ∀ x ∈ I, g (τ x) = g x)
    (hadj : ∀ x ∈ I, ∀ y ∈ I, g x = g y → f x ≠ f y → τ x = y ∨ τ y = x)
    (hQ : (I.filter (fun x => f x < f (τ x))).card % 2 = 0) :
    (tiedInversions I f g).card % 2 = (I.filter (fun x => x < τ x)).card % 2 := by
  let P (x : ℕ) := x < τ x
  let Q (x : ℕ) := f x < f (τ x)
  let V := I.filter (fun x => (P x ∧ ¬ Q x) ∨ (Q x ∧ ¬ P x))
  have hneg (x : ℕ) (hx : x ∈ I) : τ x ≠ x := fun h => hfn x hx (congrArg f h)
  let orient (x : ℕ) := if x < τ x then (x, τ x) else (τ x, x)
  have hcard : V.card = (tiedInversions I f g).card := by
    apply Finset.card_nbij orient
    · intro x hx
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hq := hfn x hx'.1
      have hτ := hneg x hx'.1
      have he := hg x hx'.1
      have hmx := hmem x hx'.1
      have hor := hx'.2
      change (x < τ x ∧ ¬ f x < f (τ x)) ∨ (f x < f (τ x) ∧ ¬ x < τ x) at hor
      rw [Finset.mem_coe]
      by_cases h : x < τ x
      · simp only [orient, if_pos h, tiedInversions, invPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨Finset.mem_of_mem_filter _ (Finset.mem_coe.mp hx), hmx⟩, h, by omega⟩, he.symm⟩
      · simp only [orient, if_neg h, tiedInversions, invPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hmx, Finset.mem_of_mem_filter _ (Finset.mem_coe.mp hx)⟩, by omega, by omega⟩, he⟩
    · intro x hx y hy hxy
      have hx' := Finset.mem_of_mem_filter _ (Finset.mem_coe.mp hx)
      have hn := htwo x hx'
      unfold orient at hxy
      split_ifs at hxy with h₁ h₂ h₂
      · exact (Prod.mk.inj hxy).1
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        exact (hn (by rw [h2, ← h1])).elim
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        exact (hn (by rw [h1, ← h2])).elim
      · exact (Prod.mk.inj hxy).2
    · rintro ⟨x, y⟩ h
      obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      obtain ⟨hm, hlt, hf⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
      rcases hadj x hx y hy heq (ne_of_gt hf) with he | he
      · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, ?_⟩), ?_⟩
        · exact Or.inl ⟨by simpa [P, he] using hlt, by simpa [Q, he] using hf.not_gt⟩
        · simp [orient, he, hlt]
      · refine ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy, ?_⟩), ?_⟩
        · exact Or.inr ⟨by simpa [Q, he] using hf, by simpa [P, he] using hlt.not_gt⟩
        · simp [orient, he, hlt.not_gt]
  change (I.filter Q).card % 2 = 0 at hQ
  have hpar := xor_card I P Q
  change V.card % 2 = _ at hpar
  change (tiedInversions I f g).card % 2 = (I.filter P).card % 2
  omega

private theorem val_add_large {p x y : ℕ} [Fact p.Prime]
    (hx : x ∈ indices p) (hy : y ∈ indices p) :
    ((p - 1) / 2 < ((x : ZMod p) + y).val) ↔ (p - 1) / 2 < x + y := by
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : x + y < p)]

private theorem val_sub_large {p x y : ℕ} [Fact p.Prime]
    (hx : x ∈ indices p) (hy : y ∈ indices p) :
    ((p - 1) / 2 < ((x : ZMod p) - y).val) ↔ x < y := by
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  by_cases h : y ≤ x
  · rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega : x - y < p)]
    omega
  · have hxy : x ≤ y := by omega
    have hcast : ((x : ZMod p) - y) = -((y - x : ℕ) : ZMod p) := by rw [Nat.cast_sub hxy, neg_sub]
    have hp : y - x < p := by omega
    have hnz : ((y - x : ℕ) : ZMod p) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hv
      omega
    rw [hcast, OMA.A319894SquareParity.neg_val_of_ne_zero hnz, ZMod.val_natCast_of_lt hp]
    omega

private def negResidues {p : ℕ} (a : ZMod p) : Finset ℕ :=
  (indices p).filter fun x => (p - 1) / 2 < (a * (x : ZMod p)).val

private theorem gauss_sign {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (hp : p % 2 = 1) (ha : a ≠ 0) : a ^ (p / 2) = (-1) ^ (negResidues a).card := by
  let i : ℤ := a.val
  have hi : (i : ZMod p) = a := by simp [i]
  have e : Finset.Ico 1 (p / 2).succ = indices p := by
    ext x
    simp only [Finset.mem_Ico, indices, Finset.mem_Icc]
    omega
  have h := ZMod.gauss_lemma_aux p (a := i) (hi ▸ ha : (i : ZMod p) ≠ 0)
  rw [hi, e, show p / 2 = (p - 1) / 2 by omega] at h
  simpa only [negResidues, Int.cast_pow, Int.cast_neg, Int.cast_one, show (p - 1) / 2 = p / 2 by omega] using h

/-- Doubling preserves the circular multiplication edges. An edge changes its
linear orientation exactly when its endpoints add to more than half the modulus. -/
private theorem ascents_gauss {p : ℕ} [Fact p.Prime] {z : ZMod p}
    (hp : p % 2 = 1) (hz : z ≠ 0) (hz1 : z ≠ 1) (hzn : z ≠ -1)
    (hne : ∀ x ∈ indices p, fold z x ≠ x) :
    (1 - z ^ 2) ^ (p / 2) = (-1) ^ ((indices p).filter (fun x => x < fold z x)).card := by
  let A (x : ℕ) := x < fold z x
  let B (x : ℕ) := (p - 1) / 2 < x + fold z x
  let D (x : ℕ) := A (fold (2 : ZMod p) x)
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (Fact.out : p.Prime).two_le
    omega
  have hBD : (indices p).filter B = (indices p).filter (fun x => (A x ∧ ¬ D x) ∨ (D x ∧ ¬ A x)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hx : x ∈ indices p
    · simp only [hx, true_and, D, A, B]
      rw [fold_fold, mul_comm z (2 : ZMod p), ← fold_fold]
      rw [fold_two_order hp hx (fold_mem hp hz hx) (hne x hx).symm]
      tauto
    · simp [hx]
  have hB : ((indices p).filter B).card % 2 = 0 := by
    rw [hBD, xor_card, filter_fold_card hp ht A]
    omega
  let P (x : ℕ) := (p - 1) / 2 < (((1 - z) * (x : ZMod p))).val
  let Q (x : ℕ) := (p - 1) / 2 < (((1 + z) * (x : ZMod p))).val
  have hPQ : (indices p).filter (fun x => (P x ∧ ¬ Q x) ∨ (Q x ∧ ¬ P x)) =
      (indices p).filter (fun x => (A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hx : x ∈ indices p
    · simp only [hx, true_and, P, Q, A, B, sub_mul, add_mul, one_mul]
      have hy := fold_mem hp hz hx
      rcases Rz_cast_eq_or_neg (z * (x : ZMod p)) with he | he
      · change (fold z x : ZMod p) = _ at he
        rw [← he, val_sub_large hx hy, val_add_large hx hy]
      · change (fold z x : ZMod p) = _ at he
        rw [neg_eq_iff_eq_neg.mp he.symm, sub_neg_eq_add, ← sub_eq_add_neg,
          val_sub_large hx hy, val_add_large hx hy]
        tauto
    · simp [hx]
  have hpar := congrArg Finset.card hPQ
  have hpar' := congrArg (fun n : ℕ => n % 2) hpar
  change _ % 2 = _ % 2 at hpar'
  rw [xor_card, xor_card] at hpar'
  have hP : (indices p).filter P = negResidues (1 - z) := rfl
  have hQ : (indices p).filter Q = negResidues (1 + z) := rfl
  rw [hP, hQ] at hpar'
  have hsum : ((negResidues (1 - z)).card + (negResidues (1 + z)).card) % 2 =
      ((indices p).filter A).card % 2 := by omega
  have h1 : (1 - z : ZMod p) ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h2 : (1 + z : ZMod p) ≠ 0 := by simpa [add_comm, add_eq_zero_iff_eq_neg] using hzn
  rw [show (1 - z ^ 2 : ZMod p) = (1 - z) * (1 + z) by ring, mul_pow,
    gauss_sign hp h1, gauss_sign hp h2, ← pow_add, neg_one_pow_eq_pow_mod_two, hsum,
    ← neg_one_pow_eq_pow_mod_two]

private theorem fourth_as_square {K : Type*} [CommRing K] (x : K) : (x ^ 2) ^ 2 = x ^ 4 := by ring

private theorem fold_no_fixed {p x : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 1) (hna : a ≠ -1) (hx : x ∈ indices p) : fold a x ≠ x := by
  intro h
  have hrep : Rz (a * (x : ZMod p)) = Rz (x : ZMod p) := by
    simpa [fold, Rz_natCast_of_le (Finset.mem_Icc.mp hx).2] using h
  have h0 := cast_ne_zero_of_mem hx
  rcases Rz_eq_iff.mp hrep with he | he
  · exact ha (mul_right_cancel₀ h0 (by simpa only [one_mul] using he))
  · exact hna (mul_right_cancel₀ h0 (by simpa only [neg_mul, one_mul] using he))

private theorem tie_sign {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1)
    {z : ZMod p} (hz4 : z ^ 4 = -1) :
    (1 - z ^ 2) ^ (p / 2) = (-1) ^ (tiedInversions (indices p) (squared p) (fourth p)).card := by
  have ho : p % 2 = 1 := by omega
  have hn := zmod_neg_one_ne_one ho
  have hz : z ≠ 0 := by intro h; simp [h] at hz4
  have hz2one : z ^ 2 ≠ 1 := by
    intro h
    apply hn
    rw [← hz4, ← fourth_as_square, h, one_pow]
  have hz2neg : z ^ 2 ≠ -1 := by
    intro h
    apply hn
    rw [← hz4, ← fourth_as_square, h, neg_one_sq]
  have hz1 : z ≠ 1 := fun h => hz2one (by simp [h])
  have hzn : z ≠ -1 := fun h => hz2one (by simp [h])
  let τ := fold z
  have hτmem (x : ℕ) (hx : x ∈ indices p) : τ x ∈ indices p := fold_mem ho hz hx
  have hτtwo (x : ℕ) (hx : x ∈ indices p) : τ (τ x) ≠ x := by
    dsimp [τ]
    rw [fold_fold, ← sq]
    exact fold_no_fixed hz2one hz2neg hx
  have hc2 (a : ZMod p) (x : ℕ) : ((fold a x : ZMod p) ^ 2) = (a * (x : ZMod p)) ^ 2 :=
    OMA.A319894SquareParity.Rz_cast_sq _
  have hf2 (x : ℕ) : squared p (τ (τ x)) = squared p x := by
    simp only [squared, same_rep_iff ho, Nat.cast_pow, τ]
    right
    rw [fold_fold, ← sq z, hc2, mul_pow, fourth_as_square, hz4, neg_one_mul]
  have hfn (x : ℕ) (hx : x ∈ indices p) : squared p (τ x) ≠ squared p x := by
    intro he
    simp only [squared, same_rep_iff ho, Nat.cast_pow, τ, hc2, mul_pow] at he
    have hx0 := pow_ne_zero 2 (cast_ne_zero_of_mem hx)
    rcases he with he | he
    · apply hz2one
      exact mul_right_cancel₀ hx0 (by simpa only [one_mul] using he)
    · apply hz2neg
      exact mul_right_cancel₀ hx0 (by simpa only [neg_mul, one_mul] using he)
  have hg (x : ℕ) (_ : x ∈ indices p) : fourth p (τ x) = fourth p x := by
    simp only [fourth, same_rep_iff ho, Nat.cast_pow, τ]
    right
    rw [← fourth_as_square (fold z x : ZMod p), hc2, fourth_as_square, mul_pow, hz4, neg_one_mul]
  have hadj (x : ℕ) (hx : x ∈ indices p) (y : ℕ) (hy : y ∈ indices p)
      (h : fourth p x = fourth p y) (hnf : squared p x ≠ squared p y) : τ x = y ∨ τ y = x := by
    simp only [fourth, same_rep_iff ho, Nat.cast_pow] at h
    have ha (a : ZMod p) (u v : ℕ) (hv : v ∈ indices p)
        (he : (v : ZMod p) ^ 2 = (a * (u : ZMod p)) ^ 2) : fold a u = v := by
      have hr : Rz (v : ZMod p) = Rz (a * (u : ZMod p)) := Rz_eq_iff.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp he)
      rw [Rz_natCast_of_le (Finset.mem_Icc.mp hv).2] at hr
      exact hr.symm
    rcases h with h | h
    · exfalso
      apply hnf
      simp only [squared, same_rep_iff ho, Nat.cast_pow]
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rwa [fourth_as_square, fourth_as_square]
    · have he : ((x : ZMod p) ^ 2) ^ 2 = (((z * (y : ZMod p)) ^ 2)) ^ 2 := by
        rw [fourth_as_square, fourth_as_square, mul_pow, hz4, neg_one_mul]
        exact h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
      · exact Or.inr (ha z y x hx hh)
      · have hz3 : (z ^ 3 * (y : ZMod p)) ^ 2 = -((z * (y : ZMod p)) ^ 2) := by
          rw [show z ^ 3 * (y : ZMod p) = z ^ 2 * (z * (y : ZMod p)) by ring,
            mul_pow, fourth_as_square, hz4, neg_one_mul]
        have hxy := ha (z ^ 3) y x hx (hh.trans hz3.symm)
        left
        change fold z x = y
        rw [← hxy, fold_fold, ← pow_succ', hz4, fold_unneg, fold_unit hy]
  let Q (x : ℕ) := squared p x < squared p (τ x)
  have hfilter : (indices p).filter (fun x => Q (τ x)) = (indices p).filter (fun x => ¬ Q x) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hx : x ∈ indices p
    · have hf := hfn x hx
      simp only [hx, true_and, Q, hf2]
      omega
    · simp [hx]
  have hcard := filter_fold_card ho hz Q
  change ((indices p).filter (fun x => Q (τ x))).card = ((indices p).filter Q).card at hcard
  rw [hfilter] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := indices p) Q
  have hI : (indices p).card = (p - 1) / 2 := by simp [indices, Nat.card_Icc]
  have hQ : ((indices p).filter Q).card % 2 = 0 := by omega
  have htie := tied_inversions_parity (indices p) (squared p) (fourth p) τ hτmem hτtwo hfn hg hadj hQ
  have ha := ascents_gauss ho hz hz1 hzn (fun _ hx => fold_no_fixed hz1 hzn hx)
  rw [ha, neg_one_pow_eq_pow_mod_two, ← htie, ← neg_one_pow_eq_pow_mod_two]

private theorem fourth_root_iff {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1) :
    (∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p]) ↔ (2 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have := (Fact.out : p.Prime).two_le
    omega
  constructor
  · rintro ⟨x, hx⟩
    have hx4 : (x : ZMod p) ^ 4 = 2 := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr hx
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h
      simp [h] at hx4
      exact h2 hx4.symm
    rw [← hx4, ← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  · intro h
    have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl hp)
    obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq _).mp hsq
    have ha0 : a ≠ 0 := by
      intro he
      simp [he] at ha
      exact h2 ha
    have hap : a ^ (p / 2) = 1 := by
      rw [show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, ← ha, h]
    obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq a).mp ((ZMod.euler_criterion p ha0).mpr hap)
    refine ⟨x.val, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ← fourth_as_square, ← hx, ← ha]

private theorem tie_parity_iff {p : ℕ} (hprime : p.Prime) (hp : p % 8 = 1) :
    ((tiedInversions (indices p) (squared p) (fourth p)).card % 2 = ((p + 1) / 8) % 2 ↔
      ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p]) := by
  let : Fact p.Prime := ⟨hprime⟩
  have ho : p % 2 = 1 := by omega
  obtain ⟨z, hz⟩ := eighth_root hp
  have hk : p / 2 = 2 * ((p - 1) / 4) := by omega
  have hs : (1 - z ^ 2) ^ 2 = -(2 : ZMod p) * z ^ 2 := by
    calc (1 - z ^ 2) ^ 2 = 1 - 2 * z ^ 2 + z ^ 4 := by ring
      _ = _ := by rw [hz]; ring
  have hq : (1 - z ^ 2) ^ (p / 2) = (-1) ^ ((p + 1) / 8) * (2 : ZMod p) ^ ((p - 1) / 4) := by
    rw [hk, pow_mul, hs, mul_pow, ← pow_mul, show 2 * ((p - 1) / 4) = 4 * ((p + 1) / 8) by omega,
      pow_mul z, hz, mul_comm ((-(2 : ZMod p)) ^ ((p - 1) / 4))]
    have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_pow]
  have h := tie_sign hp hz
  let k := (tiedInversions (indices p) (squared p) (fourth p)).card
  let q := (p + 1) / 8
  have hsign : (-1 : ZMod p) ^ k = (-1) ^ q * 2 ^ ((p - 1) / 4) := h.symm.trans hq
  rw [fourth_root_iff hp]
  change k % 2 = q % 2 ↔ _
  have hpower : (k % 2 = q % 2) ↔ ((-1 : ZMod p) ^ k = (-1) ^ q) := by
    rw [neg_one_pow_eq_pow_mod_two k, neg_one_pow_eq_pow_mod_two q]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk' | hk' <;>
      rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq' | hq' <;>
      simp [hk', hq', zmod_neg_one_ne_one ho, (zmod_neg_one_ne_one ho).symm]
  rw [hpower, hsign]
  constructor
  · intro he
    apply mul_left_cancel₀ (pow_ne_zero q (neg_ne_zero.mpr one_ne_zero))
    simpa only [mul_one] using he
  · intro he
    rw [he, mul_one]

private theorem square_parity {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    (invPairs (indices p) (squared p)).card % 2 = ((p + 1) / 8) % 2 := by
  have hN := OMA.A319894SquareParity.case_mod_four_eq_one hp h
  rw [OMA.A319894SquareParity.N_eq_Icc_card hp (by omega)] at hN
  exact hN

theorem full : type_of% @OMA.S_oeis_a319894.main := by
  intro p hp _
  refine ⟨even_inversions hp, ?_, ?_⟩
  · intro h
    have hmod : p % 4 = 1 := by omega
    have hpar := fourth_parity hp hmod
    rw [square_parity hp hmod, tied_empty hp h, Finset.card_empty, add_zero] at hpar
    have heq : (p + 1) / 8 = (p - 5) / 8 := by omega
    rw [heq] at hpar
    exact hpar.symm
  · intro h
    have hmod : p % 4 = 1 := by omega
    have hpar := fourth_parity hp hmod
    rw [square_parity hp hmod] at hpar
    rw [← tie_parity_iff hp h]
    omega

end OMA.A319894Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a319894.main := OMA.A319894Proof.full
