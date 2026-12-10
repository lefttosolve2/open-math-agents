import OMAStatements.S_mo_234577

namespace OMA.P_mo_234577

open OMA.S_mo_234577

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma zmod2_neg (x : ZMod 2) : -x = x :=
  (eq_neg_of_add_eq_zero_left (zmod2_add_self x)).symm

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h1 : x = -y := eq_neg_of_add_eq_zero_left h
  rwa [zmod2_neg] at h1

private lemma act_zero_eq (M : C2ChainComplex) (q : ℤ) : M.act q 0 = 0 :=
  M.act_zero q

private lemma d_zero_eq (M : C2ChainComplex) (q : ℤ) : M.d q 0 = 0 :=
  M.d_zero q

private lemma act_neg (M : C2ChainComplex) (q : ℤ) (x : M.obj q) :
    M.act q (-x) = -(M.act q x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← M.act_add, neg_add_cancel, act_zero_eq]

private lemma d_neg (M : C2ChainComplex) (q : ℤ) (x : M.obj (q + 1)) :
    M.d q (-x) = -(M.d q x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← M.d_add, neg_add_cancel, d_zero_eq]

private lemma tateW_zero (M : C2ChainComplex) (p q : ℤ) :
    tateW M p q 0 = 0 := by
  unfold tateW
  split_ifs
  · rw [act_zero_eq, add_zero]
  · rw [act_zero_eq, sub_zero]

private lemma tateW_add (M : C2ChainComplex) (p q : ℤ) (x y : M.obj q) :
    tateW M p q (x + y) = tateW M p q x + tateW M p q y := by
  unfold tateW
  split_ifs
  · rw [M.act_add, add_add_add_comm]
  · rw [M.act_add, sub_add_sub_comm]

private lemma tateW_neg (M : C2ChainComplex) (p q : ℤ) (x : M.obj q) :
    tateW M p q (-x) = -(tateW M p q x) := by
  unfold tateW
  split_ifs
  · rw [act_neg, neg_add]
  · rw [act_neg, sub_neg_eq_add, neg_sub, add_comm, sub_eq_add_neg]

private lemma tateW_comp_tateW (M : C2ChainComplex) (p q : ℤ) (x : M.obj q) :
    tateW M (p + 1) q (tateW M (p + 1 + 1) q x) = 0 := by
  unfold tateW
  by_cases h : (p + 1) % 2 = 0
  · have h2 : (p + 1 + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h2, sub_eq_add_neg, M.act_add, act_neg, M.act_inv]
    rw [add_assoc, add_comm (-M.act q x), ← add_assoc, add_comm (M.act q x) (-x),
      ← add_assoc, add_neg_cancel, zero_add, add_neg_cancel]
  · have h2 : (p + 1 + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h2, M.act_add, M.act_inv, add_comm (M.act q x) x, sub_self]

private lemma tateW_d_comm (M : C2ChainComplex) (p q : ℤ) (x : M.obj (q + 1)) :
    tateW M p q (M.d q x) = M.d q (tateW M p (q + 1) x) := by
  unfold tateW
  split_ifs
  · rw [M.d_add, M.d_equiv]
  · rw [sub_eq_add_neg, sub_eq_add_neg, M.d_add, d_neg, M.d_equiv]

private lemma eq_rec_zero (M : C2ChainComplex) {a b : ℤ} (h : a = b) :
    (h ▸ (0 : M.obj a)) = 0 := by
  subst h
  rfl

private lemma eq_rec_add (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x y : M.obj a) :
    (h ▸ (x + y)) = (h ▸ x) + (h ▸ y) := by
  subst h
  rfl

private lemma eq_rec_neg (M : C2ChainComplex) {a b : ℤ} (h : a = b) (x : M.obj a) :
    (h ▸ (-x)) = -(h ▸ x) := by
  subst h
  rfl

private lemma eq_rec_tateW (M : C2ChainComplex) (p : ℤ) {a b : ℤ} (h : a = b) (x : M.obj a) :
    (h ▸ tateW M p a x) = tateW M p b (h ▸ x) := by
  subst h
  rfl

private lemma eq_rec_d (M : C2ChainComplex) {a b : ℤ} (h : a = b) (h' : a + 1 = b + 1)
    (x : M.obj (a + 1)) :
    (h ▸ M.d a x) = M.d b (h' ▸ x) := by
  subst h
  rfl

private lemma eq_rec_trans (M : C2ChainComplex) {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : M.obj a) :
    (h2 ▸ (h1 ▸ x)) = ((h1.trans h2) ▸ x) := by
  subst h1
  subst h2
  rfl

private lemma tateDiff_sq_zero (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) (p : ℤ) :
    tateDiff M (n - 1) (tateDiff M n f) p = 0 := by
  dsimp only [tateDiff]
  set q : ℤ := n - 1 - 1 - p
  have h1a : n - 1 - (p + 1) = q := by omega
  have h2a : n - 1 - p = q + 1 := by omega
  have h1b : n - (p + 1 + 1) = n - 1 - (p + 1) := by omega
  have h2b : n - (p + 1) = n - 1 - (p + 1) + 1 := by omega
  have h1c : n - (p + 1) = n - 1 - p := by omega
  have h2c : n - p = n - 1 - p + 1 := by omega
  have hW : tateW M (p + 1) q (h1a ▸ tateW M (p + 1 + 1) (n - 1 - (p + 1)) (h1b ▸ f (p + 1 + 1))) = 0 := by
    rw [eq_rec_tateW]
    exact tateW_comp_tateW M p q _
  have hD : M.d q (h2a ▸ M.d (n - 1 - p) (h2c ▸ f p)) = 0 := by
    have h2a' : n - 1 - p + 1 = q + 1 + 1 := by omega
    rw [eq_rec_d M h2a h2a']
    exact M.d_comp_d q _
  have hX : tateW M (p + 1) q (h1a ▸ M.d (n - 1 - (p + 1)) (h2b ▸ f (p + 1))) =
      M.d q (h2a ▸ tateW M (p + 1) (n - 1 - p) (h1c ▸ f (p + 1))) := by
    have h1a' : n - 1 - (p + 1) + 1 = q + 1 := by omega
    rw [eq_rec_d M h1a h1a', tateW_d_comm, eq_rec_tateW]
    rw [eq_rec_trans M h2b h1a', eq_rec_trans M h1c h2a]
  by_cases hp : p % 2 = 0
  · have hp1 : (p + 1) % 2 ≠ 0 := by omega
    rw [if_pos hp, if_neg hp1, if_pos hp]
    rw [eq_rec_add, eq_rec_neg, tateW_add, tateW_neg, hW, zero_add]
    rw [eq_rec_add, M.d_add, hD, add_zero, hX, neg_add_cancel]
  · have hp1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp1, if_neg hp]
    rw [eq_rec_add, tateW_add, hW, zero_add]
    rw [eq_rec_add, eq_rec_neg, M.d_add, d_neg, hD, neg_zero, add_zero, hX, add_neg_cancel]

private lemma tateDiff_laws (M : C2ChainComplex) (n : ℤ) :
    (∀ f : TateProd M n, ∀ p : ℤ, tateDiff M (n - 1) (tateDiff M n f) p = 0) ∧
    (∀ f : TateHalf M n, ∃ N : ℤ, ∀ p : ℤ, N < p → tateDiff M n f.1 p = 0) ∧
    (∀ f : TateOplus M n, ∃ A B : ℤ, ∀ p : ℤ, p < A ∨ B < p → tateDiff M n f.1 p = 0) := by
  refine ⟨tateDiff_sq_zero M n, ?_, ?_⟩
  · intro f
    rcases f.2 with ⟨N, hN⟩
    refine ⟨N, fun p hp => ?_⟩
    dsimp only [tateDiff]
    have hp1 : N < p + 1 := by omega
    rw [hN p hp, hN (p + 1) hp1, eq_rec_zero, eq_rec_zero, tateW_zero, d_zero_eq]
    split_ifs <;> simp
  · intro f
    rcases f.2 with ⟨A, B, hAB⟩
    refine ⟨A - 1, B, fun p hp => ?_⟩
    dsimp only [tateDiff]
    have hp0 : p < A ∨ B < p := by omega
    have hp1 : p + 1 < A ∨ B < p + 1 := by omega
    rw [hAB p hp0, hAB (p + 1) hp1, eq_rec_zero, eq_rec_zero, tateW_zero, d_zero_eq]
    split_ifs <;> simp

private lemma bounded_bijective (M : C2ChainComplex) (hM : IsBounded M) (n : ℤ) :
    Function.Bijective (tateOplusToHalf M n) ∧ Function.Bijective (tateHalfToProd M n) := by
  rcases hM with ⟨A, B, hAB⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f g hfg
    exact Subtype.ext (congrArg (fun x : TateHalf M n => x.1) hfg)
  · intro g
    refine ⟨⟨g.1, ⟨n - B, n - A, fun p hp => hAB (n - p) (by omega) (g.1 p)⟩⟩, ?_⟩
    exact Subtype.ext rfl
  · intro f g hfg
    exact Subtype.ext hfg
  · intro f
    refine ⟨⟨f, ⟨n - A, fun p hp => hAB (n - p) (Or.inl (by omega)) (f p)⟩⟩, rfl⟩

private lemma wf2_acyclic : IsAcyclic W_F2 := by
  intro q x hx
  have hx1 : x.1 = 0 := congrArg Prod.snd hx
  refine ⟨(x.2, 0), ?_⟩
  exact Prod.ext hx1.symm rfl

private lemma eq_rec_wf2 {a b : ℤ} (h : a = b) (z : W_F2.obj a) :
    (h ▸ z : W_F2.obj b) = z := by
  subst h
  rfl

private lemma wf2_tateDiff (n : ℤ) (f : TateProd W_F2 n) (p : ℤ) :
    tateDiff W_F2 n f p = (0, (f (p + 1)).1 + (f p).1) := by
  dsimp only [tateDiff, tateW]
  rw [eq_rec_wf2, eq_rec_wf2]
  dsimp only [W_F2]
  set x : ZMod 2 × ZMod 2 := f (p + 1)
  set y : ZMod 2 × ZMod 2 := f p
  have hW : (if (p + 1) % 2 = 0 then x + (x.1, x.1 + x.2) else x - (x.1, x.1 + x.2)) = (0, x.1) := by
    split_ifs
    · apply Prod.ext
      · exact zmod2_add_self x.1
      · change x.2 + (x.1 + x.2) = x.1
        rw [add_comm x.1, ← add_assoc, zmod2_add_self, zero_add]
    · apply Prod.ext
      · exact sub_self x.1
      · change x.2 - (x.1 + x.2) = x.1
        rw [add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, zmod2_neg]
  have hD : (if p % 2 = 0 then ((0 : ZMod 2), y.1) else -((0 : ZMod 2), y.1)) = (0, y.1) := by
    split_ifs
    · rfl
    · apply Prod.ext
      · exact neg_zero
      · exact zmod2_neg y.1
  change (if (p + 1) % 2 = 0 then x + (x.1, x.1 + x.2) else x - (x.1, x.1 + x.2)) +
    (if p % 2 = 0 then ((0 : ZMod 2), y.1) else -((0 : ZMod 2), y.1)) = (0, x.1 + y.1)
  rw [hW, hD]
  exact Prod.ext (add_zero 0) rfl

private lemma wf2_nonacyclic (n : ℤ) :
    (∃ g : TateOplus W_F2 (n - 1),
      (∀ p : ℤ, tateDiff W_F2 (n - 1) g.1 p = 0) ∧
      (∀ f : TateOplus W_F2 n, tateDiff W_F2 n f.1 ≠ g.1)) ∧
    (∃ g : TateProd W_F2 (n - 1),
      (∀ p : ℤ, tateDiff W_F2 (n - 1) g p = 0) ∧
      (∀ f : TateProd W_F2 n, tateDiff W_F2 n f ≠ g)) := by
  constructor
  · let g : TateOplus W_F2 (n - 1) :=
      ⟨fun p => if p = 0 then (0, 1) else (0, 0),
       ⟨0, 0, fun p hp => by
         have hp0 : p ≠ 0 := by omega
         exact if_neg hp0⟩⟩
    refine ⟨g, ?_, ?_⟩
    · intro p
      rw [wf2_tateDiff]
      have h1 : (g.1 (p + 1)).1 = 0 := by
        change (if p + 1 = 0 then ((0 : ZMod 2), (1 : ZMod 2)) else (0, 0)).1 = 0
        split_ifs <;> rfl
      have h2 : (g.1 p).1 = 0 := by
        change (if p = 0 then ((0 : ZMod 2), (1 : ZMod 2)) else (0, 0)).1 = 0
        split_ifs <;> rfl
      rw [h1, h2, add_zero]
      rfl
    · intro f hf
      rcases f.2 with ⟨A, B, hAB⟩
      let a : ℤ → ZMod 2 := fun p => (f.1 p).1
      have hstep : ∀ p : ℤ, a (p + 1) + a p = if p = 0 then 1 else 0 := by
        intro p
        have hp := congrArg Prod.snd (congrFun hf p)
        rw [wf2_tateDiff] at hp
        change a (p + 1) + a p = (if p = 0 then ((0 : ZMod 2), (1 : ZMod 2)) else (0, 0)).2 at hp
        split_ifs at hp ⊢ <;> exact hp
      have hzero_neg : ∀ k : ℕ, ∀ p : ℤ, p < A → p + (k : ℤ) ≤ 0 → a (p + k) = 0 := by
        intro k
        induction k with
        | zero =>
          intro p hp _
          rw [Nat.cast_zero, add_zero]
          exact congrArg Prod.fst (hAB p (Or.inl hp))
        | succ k ih =>
          intro p hp hle
          have hpk : a (p + k) = 0 := ih p hp (by omega)
          have hne : p + (k : ℤ) ≠ 0 := by omega
          have hs := hstep (p + (k : ℤ))
          rw [if_neg hne, hpk, add_zero] at hs
          have hcast : p + ((k + 1 : ℕ) : ℤ) = p + (k : ℤ) + 1 := by omega
          rw [hcast]
          exact hs
      have hzero_pos : ∀ k : ℕ, ∀ p : ℤ, B < p → 1 ≤ p - (k : ℤ) → a (p - k) = 0 := by
        intro k
        induction k with
        | zero =>
          intro p hp _
          rw [Nat.cast_zero, sub_zero]
          exact congrArg Prod.fst (hAB p (Or.inr hp))
        | succ k ih =>
          intro p hp hge
          have hpk : a (p - k) = 0 := ih p hp (by omega)
          have hne : p - ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hs := hstep (p - ((k + 1 : ℕ) : ℤ))
          have hcast : p - ((k + 1 : ℕ) : ℤ) + 1 = p - (k : ℤ) := by omega
          rw [if_neg hne, hcast, hpk, zero_add] at hs
          exact hs
      let L : ℤ := min A 0 - 1
      have hL_lt : L < A := by omega
      have ha0 : a 0 = 0 := by
        have h := hzero_neg (Int.toNat (-L)) L hL_lt (by omega)
        have hEq : L + (Int.toNat (-L) : ℤ) = 0 := by omega
        rwa [hEq] at h
      let R : ℤ := max B 1 + 1
      have hR_gt : B < R := by omega
      have ha1 : a 1 = 0 := by
        have h := hzero_pos (Int.toNat (R - 1)) R hR_gt (by omega)
        have hEq : R - (Int.toNat (R - 1) : ℤ) = 1 := by omega
        rwa [hEq] at h
      have hs0 := hstep 0
      rw [if_pos rfl, zero_add, ha1, ha0, add_zero] at hs0
      exact absurd hs0 (by decide)
  · let g : TateProd W_F2 (n - 1) := fun _ => (1, 0)
    refine ⟨g, ?_, ?_⟩
    · intro p
      rw [wf2_tateDiff]
      change ((0 : ZMod 2), (1 : ZMod 2) + 1) = (0, 0)
      rw [zmod2_add_self]
    · intro f hf
      have h0 := congrArg Prod.fst (congrFun hf 0)
      rw [wf2_tateDiff] at h0
      change (0 : ZMod 2) = 1 at h0
      exact absurd h0 (by decide)

private def wf2HalfAux (g : ℤ → ZMod 2 × ZMod 2) (N : ℤ) : ℕ → ZMod 2
  | 0 => 0
  | k + 1 => (g (N - (k : ℤ))).2 + wf2HalfAux g N k

private lemma wf2_half_acyclic (n : ℤ) (g : TateHalf W_F2 (n - 1))
    (hcyc : ∀ p : ℤ, tateDiff W_F2 (n - 1) g.1 p = 0) :
    ∃ f : TateHalf W_F2 n, tateDiff W_F2 n f.1 = g.1 := by
  rcases g.2 with ⟨N, hN⟩
  have hstep_fst : ∀ p : ℤ, (g.1 p).1 = (g.1 (p + 1)).1 := by
    intro p
    have hp := congrArg Prod.snd (hcyc p)
    rw [wf2_tateDiff] at hp
    exact (zmod2_eq_of_add_eq_zero hp).symm
  have hshift_fst : ∀ k : ℕ, ∀ p : ℤ, (g.1 p).1 = (g.1 (p + k)).1 := by
    intro k
    induction k with
    | zero => intro p; rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      intro p
      have hcast : p + ((k + 1 : ℕ) : ℤ) = p + (k : ℤ) + 1 := by omega
      rw [hcast, ← hstep_fst (p + (k : ℤ)), ih p]
  have hfst_zero : ∀ p : ℤ, (g.1 p).1 = 0 := by
    intro p
    let k : ℕ := Int.toNat (max (N + 1 - p) 0)
    have hgt : N < p + (k : ℤ) := by omega
    rw [hshift_fst k p]
    exact congrArg Prod.fst (hN (p + k) hgt)
  let a : ℤ → ZMod 2 := fun p =>
    if N < p then 0 else wf2HalfAux g.1 N (Int.toNat (N + 1 - p))
  have ha_eq : ∀ p : ℤ, a (p + 1) + a p = (g.1 p).2 := by
    intro p
    by_cases hp : N < p
    · have hp1 : N < p + 1 := by omega
      change (if N < p + 1 then 0 else wf2HalfAux g.1 N (Int.toNat (N + 1 - (p + 1)))) +
        (if N < p then 0 else wf2HalfAux g.1 N (Int.toNat (N + 1 - p))) = (g.1 p).2
      rw [if_pos hp1, if_pos hp, add_zero]
      exact (congrArg Prod.snd (hN p hp)).symm
    · let k : ℕ := Int.toNat (N - p)
      have hk1 : Int.toNat (N + 1 - p) = k + 1 := by omega
      have hNk : N - (k : ℤ) = p := by omega
      have hap : a p = (g.1 p).2 + wf2HalfAux g.1 N k := by
        change (if N < p then 0 else wf2HalfAux g.1 N (Int.toNat (N + 1 - p))) =
          (g.1 p).2 + wf2HalfAux g.1 N k
        rw [if_neg hp, hk1]
        change (g.1 (N - (k : ℤ))).2 + wf2HalfAux g.1 N k = (g.1 p).2 + wf2HalfAux g.1 N k
        rw [hNk]
      have hap1 : a (p + 1) = wf2HalfAux g.1 N k := by
        change (if N < p + 1 then 0 else wf2HalfAux g.1 N (Int.toNat (N + 1 - (p + 1)))) =
          wf2HalfAux g.1 N k
        by_cases hp1 : N < p + 1
        · have hk0 : k = 0 := by omega
          rw [if_pos hp1, hk0]
          rfl
        · have hkEq : Int.toNat (N + 1 - (p + 1)) = k := by omega
          rw [if_neg hp1, hkEq]
      rw [hap1, hap, add_comm (g.1 p).2, ← add_assoc, zmod2_add_self, zero_add]
  refine ⟨⟨fun p => (a p, 0), ⟨N, fun p hp => ?_⟩⟩, ?_⟩
  · exact Prod.ext (if_pos hp) rfl
  · funext p
    rw [wf2_tateDiff]
    exact Prod.ext (hfst_zero p).symm (ha_eq p)

end OMA.P_mo_234577

theorem OMA.solution : type_of% @OMA.S_mo_234577.main := by
  exact ⟨OMA.P_mo_234577.tateDiff_laws,
    OMA.P_mo_234577.bounded_bijective,
    OMA.P_mo_234577.wf2_acyclic,
    OMA.P_mo_234577.wf2_nonacyclic,
    OMA.P_mo_234577.wf2_half_acyclic⟩
