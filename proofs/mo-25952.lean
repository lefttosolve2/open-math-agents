import OMAStatements.S_mo_25952

namespace OMA.S_mo_25952

section AdditiveAlgebra

private theorem add_zero (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem add_left_cancel (C : AbelianVarietyCategory) {X Y : C.Obj}
    {f g h : C.Hom X Y} (heq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, neg_add, C.zero_add, C.zero_add] at h1
  exact h1

private theorem add_right_cancel (C : AbelianVarietyCategory) {X Y : C.Obj}
    {f g h : C.Hom X Y} (heq : C.add f h = C.add g h) : f = g := by
  rw [C.add_comm f h, C.add_comm g h] at heq
  exact add_left_cancel C heq

private theorem neg_eq_of_add_eq_zero (C : AbelianVarietyCategory) {X Y : C.Obj}
    {f g : C.Hom X Y} (h : C.add f g = C.zero) : g = C.neg f := by
  apply add_left_cancel C (f := f)
  rw [h, C.add_neg]

private theorem neg_zero (C : AbelianVarietyCategory) {X Y : C.Obj} :
    C.neg (C.zero (X := X) (Y := Y)) = C.zero := by
  symm
  apply neg_eq_of_add_eq_zero C
  exact C.zero_add C.zero

private theorem neg_neg (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f := by
  symm
  apply neg_eq_of_add_eq_zero C
  exact neg_add C f

private theorem neg_add_rev (C : AbelianVarietyCategory) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply neg_eq_of_add_eq_zero C
  rw [C.add_assoc, ← C.add_assoc g (C.neg f) (C.neg g), C.add_comm g (C.neg f),
    C.add_assoc (C.neg f) g (C.neg g), C.add_neg, add_zero, C.add_neg]

private theorem eq_of_add_neg_eq_zero (C : AbelianVarietyCategory) {X Y : C.Obj}
    {f g : C.Hom X Y} (h : C.add f (C.neg g) = C.zero) : f = g := by
  have h1 := congrArg (fun x => C.add x g) h
  rw [C.add_assoc, neg_add, add_zero, C.zero_add] at h1
  exact h1

private theorem comp_neg (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.comp_add, C.add_neg, C.comp_zero]

private theorem neg_comp (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.add_comp, C.add_neg, C.zero_comp]

private theorem dualMap_zero (C : AbelianVarietyCategory) {X Y : C.Obj} :
    C.dualMap (C.zero (X := X) (Y := Y)) = C.zero := by
  have h : C.add (C.dualMap (C.zero (X := X) (Y := Y))) (C.dualMap C.zero) =
      C.add (C.dualMap C.zero) C.zero := by
    rw [← C.dualMap_add, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem dualMap_neg (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) :
    C.dualMap (C.neg f) = C.neg (C.dualMap f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.dualMap_add, C.add_neg, dualMap_zero]

private theorem tr_zero (C : AbelianVarietyCategory) {X : C.Obj} :
    C.tr (C.zero (X := X) (Y := X)) = 0 := by
  have h : C.tr (C.zero (X := X) (Y := X)) =
      C.tr (C.zero (X := X) (Y := X)) + C.tr (C.zero (X := X) (Y := X)) := by
    rw [← C.tr_add, C.zero_add]
  omega

private theorem tr_neg (C : AbelianVarietyCategory) {X : C.Obj} (f : C.Hom X X) :
    C.tr (C.neg f) = -C.tr f := by
  have h : C.tr f + C.tr (C.neg f) = 0 := by
    rw [← C.tr_add, C.add_neg, tr_zero]
  omega

private theorem natSMul_zero_hom (C : AbelianVarietyCategory) {X Y : C.Obj} (n : Nat) :
    natSMul C.add C.zero n (C.zero (X := X) (Y := Y)) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natSMul, ih, C.zero_add]

private theorem natSMul_add_hom (C : AbelianVarietyCategory) {X Y : C.Obj}
    (n : Nat) (f g : C.Hom X Y) :
    natSMul C.add C.zero n (C.add f g) =
      C.add (natSMul C.add C.zero n f) (natSMul C.add C.zero n g) := by
  induction n with
  | zero => simp [natSMul, C.zero_add]
  | succ k ih =>
    simp only [natSMul, ih]
    rw [C.add_assoc, ← C.add_assoc (natSMul C.add C.zero k g) f g,
      C.add_comm (natSMul C.add C.zero k g) f, C.add_assoc f, ← C.add_assoc]

private theorem natSMul_neg_hom (C : AbelianVarietyCategory) {X Y : C.Obj}
    (n : Nat) (f : C.Hom X Y) :
    natSMul C.add C.zero n (C.neg f) = C.neg (natSMul C.add C.zero n f) := by
  induction n with
  | zero => simp [natSMul, neg_zero]
  | succ k ih => simp [natSMul, ih, neg_add_rev]

private theorem natSMul_add_nat (C : AbelianVarietyCategory) {X Y : C.Obj}
    (m n : Nat) (f : C.Hom X Y) :
    natSMul C.add C.zero (m + n) f =
      C.add (natSMul C.add C.zero m f) (natSMul C.add C.zero n f) := by
  induction n with
  | zero => simp [natSMul, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [natSMul, ih, C.add_assoc]

private theorem natSMul_mul_nat (C : AbelianVarietyCategory) {X Y : C.Obj}
    (m n : Nat) (f : C.Hom X Y) :
    natSMul C.add C.zero (m * n) f =
      natSMul C.add C.zero n (natSMul C.add C.zero m f) := by
  induction n with
  | zero => simp [natSMul]
  | succ k ih =>
    rw [Nat.mul_succ, natSMul_add_nat, ih]
    rfl

private theorem comp_natSMul (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (n : Nat) (f : C.Hom X Y) :
    C.comp g (natSMul C.add C.zero n f) = natSMul C.add C.zero n (C.comp g f) := by
  induction n with
  | zero => exact C.comp_zero g
  | succ k ih => simp [natSMul, C.comp_add, ih]

private theorem natSMul_comp (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (n : Nat) (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (natSMul C.add C.zero n g) f = natSMul C.add C.zero n (C.comp g f) := by
  induction n with
  | zero => exact C.zero_comp f
  | succ k ih => simp [natSMul, C.add_comp, ih]

private theorem dualMap_natSMul (C : AbelianVarietyCategory) {X Y : C.Obj}
    (n : Nat) (f : C.Hom X Y) :
    C.dualMap (natSMul C.add C.zero n f) = natSMul C.add C.zero n (C.dualMap f) := by
  induction n with
  | zero => exact dualMap_zero C
  | succ k ih => simp [natSMul, C.dualMap_add, ih]

private theorem tr_natSMul (C : AbelianVarietyCategory) {X : C.Obj}
    (n : Nat) (f : C.Hom X X) :
    C.tr (natSMul C.add C.zero n f) = (n : Int) * C.tr f := by
  induction n with
  | zero => simp [natSMul, tr_zero]
  | succ k ih =>
    simp only [natSMul, C.tr_add, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem comp_intSMul (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (z : Int) (f : C.Hom X Y) :
    C.comp g (intSMul C.add C.zero C.neg z f) = intSMul C.add C.zero C.neg z (C.comp g f) := by
  cases z with
  | ofNat n => exact comp_natSMul C g n f
  | negSucc n =>
    simp only [intSMul, comp_neg, comp_natSMul]

private theorem tr_intSMul (C : AbelianVarietyCategory) {X : C.Obj}
    (z : Int) (f : C.Hom X X) :
    C.tr (intSMul C.add C.zero C.neg z f) = z * C.tr f := by
  cases z with
  | ofNat n => exact tr_natSMul C n f
  | negSucc n =>
    simp only [intSMul, tr_neg, tr_natSMul]
    have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [h1, Int.neg_mul]

private theorem comp_finSum (C : AbelianVarietyCategory) {X Y Z : C.Obj}
    (g : C.Hom Y Z) {n : Nat} (u : Fin n → C.Hom X Y) :
    C.comp g (finSum C.add C.zero u) = finSum C.add C.zero (fun i => C.comp g (u i)) := by
  induction n with
  | zero => exact C.comp_zero g
  | succ k ih =>
    simp only [finSum, C.comp_add, ih]

private theorem tr_finSum (C : AbelianVarietyCategory) {X : C.Obj}
    {n : Nat} (u : Fin n → C.Hom X X) :
    C.tr (finSum C.add C.zero u) = finSum (· + ·) 0 (fun i => C.tr (u i)) := by
  induction n with
  | zero => exact tr_zero C
  | succ k ih =>
    simp only [finSum, C.tr_add, ih]

private theorem finSum_int_zero {n : Nat} (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    finSum (· + ·) 0 f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, hf (Fin.last k), ih (fun i => f i.castSucc) (fun i => hf i.castSucc)]
    rfl

private theorem finSum_int_single {n : Nat} (f : Fin n → Int) (k : Fin n)
    (hf : ∀ i, i ≠ k → f i = 0) :
    finSum (· + ·) 0 f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : finSum (· + ·) 0 (fun i : Fin m => f i.castSucc) = 0 := by
        apply finSum_int_zero
        intro i
        apply hf i.castSucc
        intro heq
        have hlt : i.val < m := i.isLt
        have hval : i.val = m := congrArg Fin.val heq
        omega
      rw [h0]
      omega
    · have hlast : f (Fin.last m) = 0 := hf (Fin.last m) (Ne.symm hk)
      have hklt : k.val < m := by
        have hle : k.val ≤ m := Nat.le_of_lt_succ k.isLt
        have hne : k.val ≠ m := by
          intro hval
          apply hk
          exact Fin.ext hval
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hrec : finSum (· + ·) 0 (fun i : Fin m => f i.castSucc) = f k'.castSucc := by
        apply ih (fun i => f i.castSucc) k'
        intro i hi
        apply hf i.castSucc
        intro heq
        apply hi
        have hval : i.val = k.val := congrArg Fin.val heq
        exact Fin.ext hval
      rw [hrec, hk_eq, hlast]
      omega

end AdditiveAlgebra

section DualityAndPolarization

private theorem dualMap_bidualInv (C : AbelianVarietyCategory) (X : C.Obj) :
    C.dualMap (C.bidualInv X) = C.bidual (C.dual X) := by
  have h1 : C.comp (C.dualMap (C.bidualInv X)) (C.dualMap (C.bidual X)) =
      C.id (C.dual (C.dual (C.dual X))) := by
    rw [← C.dualMap_comp, C.bidual_inv_right, C.dualMap_id]
  calc
    C.dualMap (C.bidualInv X)
        = C.comp (C.dualMap (C.bidualInv X)) (C.id (C.dual X)) := by
          rw [C.comp_id]
    _ = C.comp (C.dualMap (C.bidualInv X))
          (C.comp (C.dualMap (C.bidual X)) (C.bidual (C.dual X))) := by
          rw [C.bidual_dual_coh]
    _ = C.comp (C.comp (C.dualMap (C.bidualInv X)) (C.dualMap (C.bidual X)))
          (C.bidual (C.dual X)) := by
          rw [← C.comp_assoc]
    _ = C.bidual (C.dual X) := by
          rw [h1, C.id_comp]

private theorem bidualInv_dual (C : AbelianVarietyCategory) (X : C.Obj) :
    C.bidualInv (C.dual X) = C.dualMap (C.bidual X) := by
  calc
    C.bidualInv (C.dual X)
        = C.comp (C.id (C.dual X)) (C.bidualInv (C.dual X)) := by rw [C.id_comp]
    _ = C.comp (C.comp (C.dualMap (C.bidual X)) (C.bidual (C.dual X)))
          (C.bidualInv (C.dual X)) := by rw [C.bidual_dual_coh]
    _ = C.comp (C.dualMap (C.bidual X))
          (C.comp (C.bidual (C.dual X)) (C.bidualInv (C.dual X))) := by rw [C.comp_assoc]
    _ = C.dualMap (C.bidual X) := by rw [C.bidual_inv_right, C.comp_id]

private theorem dualMap_dualMap_eq (C : AbelianVarietyCategory) {X Y : C.Obj} (f : C.Hom X Y) :
    C.dualMap (C.dualMap f) = C.comp (C.bidual Y) (C.comp f (C.bidualInv X)) := by
  calc
    C.dualMap (C.dualMap f)
        = C.comp (C.dualMap (C.dualMap f)) (C.id (C.dual (C.dual X))) := by rw [C.comp_id]
    _ = C.comp (C.dualMap (C.dualMap f)) (C.comp (C.bidual X) (C.bidualInv X)) := by
          rw [C.bidual_inv_right]
    _ = C.comp (C.comp (C.dualMap (C.dualMap f)) (C.bidual X)) (C.bidualInv X) := by
          rw [← C.comp_assoc]
    _ = C.comp (C.comp (C.bidual Y) f) (C.bidualInv X) := by rw [C.bidual_natural]
    _ = C.comp (C.bidual Y) (C.comp f (C.bidualInv X)) := by rw [C.comp_assoc]

private theorem bidualInv_dualMap_dualMap_bidual (C : AbelianVarietyCategory)
    {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.bidualInv Y) (C.comp (C.dualMap (C.dualMap f)) (C.bidual X)) = f := by
  rw [C.bidual_natural, ← C.comp_assoc, C.bidual_inv_left, C.id_comp]

private theorem pol_psi_symm (C : AbelianVarietyCategory) {X : C.Obj}
    {lam : C.Hom X (C.dual X)} {n : Nat} {psi : C.Hom (C.dual X) X}
    (hpol : C.IsPolarization lam) (hn : n > 0)
    (hleft : C.comp psi lam = natSMul C.add C.zero n (C.id X))
    (hright : C.comp lam psi = natSMul C.add C.zero n (C.id (C.dual X))) :
    C.comp (C.bidualInv X) (C.dualMap psi) = psi := by
  have h1 : C.comp (C.dualMap psi) lam = natSMul C.add C.zero n (C.bidual X) := by
    calc
      C.comp (C.dualMap psi) lam
          = C.comp (C.dualMap psi) (C.comp (C.dualMap lam) (C.bidual X)) := by
            rw [C.pol_symm hpol]
      _ = C.comp (C.comp (C.dualMap psi) (C.dualMap lam)) (C.bidual X) := by
            rw [← C.comp_assoc]
      _ = C.comp (C.dualMap (C.comp lam psi)) (C.bidual X) := by
            rw [← C.dualMap_comp]
      _ = C.comp (C.dualMap (natSMul C.add C.zero n (C.id (C.dual X)))) (C.bidual X) := by
            rw [hright]
      _ = C.comp (natSMul C.add C.zero n (C.id (C.dual (C.dual X)))) (C.bidual X) := by
            rw [dualMap_natSMul, C.dualMap_id]
      _ = natSMul C.add C.zero n (C.bidual X) := by
            rw [natSMul_comp, C.id_comp]
  have h2 : C.comp (C.comp (C.bidualInv X) (C.dualMap psi)) lam = C.comp psi lam := by
    rw [C.comp_assoc, h1, comp_natSMul, C.bidual_inv_left, hleft]
  have h3 : natSMul C.add C.zero n (C.comp (C.bidualInv X) (C.dualMap psi)) =
      natSMul C.add C.zero n psi := by
    calc
      natSMul C.add C.zero n (C.comp (C.bidualInv X) (C.dualMap psi))
          = C.comp (C.comp (C.bidualInv X) (C.dualMap psi))
              (natSMul C.add C.zero n (C.id (C.dual X))) := by
            rw [comp_natSMul, C.comp_id]
      _ = C.comp (C.comp (C.bidualInv X) (C.dualMap psi)) (C.comp lam psi) := by
            rw [← hright]
      _ = C.comp (C.comp (C.comp (C.bidualInv X) (C.dualMap psi)) lam) psi := by
            rw [← C.comp_assoc]
      _ = C.comp (C.comp psi lam) psi := by rw [h2]
      _ = C.comp psi (C.comp lam psi) := by rw [C.comp_assoc]
      _ = natSMul C.add C.zero n psi := by rw [hright, comp_natSMul, C.comp_id]
  apply eq_of_add_neg_eq_zero C
  apply C.hom_torsion_free n hn
  rw [natSMul_add_hom, natSMul_neg_hom, h3, C.add_neg]

private theorem dualMap_psi_eq (C : AbelianVarietyCategory) {X : C.Obj}
    {psi : C.Hom (C.dual X) X}
    (hsym : C.comp (C.bidualInv X) (C.dualMap psi) = psi) :
    C.dualMap psi = C.comp (C.bidual X) psi := by
  calc
    C.dualMap psi
        = C.comp (C.id (C.dual (C.dual X))) (C.dualMap psi) := by rw [C.id_comp]
    _ = C.comp (C.comp (C.bidual X) (C.bidualInv X)) (C.dualMap psi) := by
          rw [C.bidual_inv_right]
    _ = C.comp (C.bidual X) (C.comp (C.bidualInv X) (C.dualMap psi)) := by
          rw [C.comp_assoc]
    _ = C.comp (C.bidual X) psi := by rw [hsym]

private theorem dualMap_lam_eq (C : AbelianVarietyCategory) {X : C.Obj}
    {lam : C.Hom X (C.dual X)} (hpol : C.IsPolarization lam) :
    C.dualMap lam = C.comp lam (C.bidualInv X) := by
  calc
    C.dualMap lam
        = C.comp (C.dualMap lam) (C.id (C.dual (C.dual X))) := by rw [C.comp_id]
    _ = C.comp (C.dualMap lam) (C.comp (C.bidual X) (C.bidualInv X)) := by
          rw [C.bidual_inv_right]
    _ = C.comp (C.comp (C.dualMap lam) (C.bidual X)) (C.bidualInv X) := by
          rw [← C.comp_assoc]
    _ = C.comp lam (C.bidualInv X) := by rw [C.pol_symm hpol]

private theorem isIsogeny_of_trans12 (C : AbelianVarietyCategory) {A B : C.Obj}
    (h : C.Hom (C.dual A) B)
    (hiso : IsIsogeny C (C.comp (C.bidualInv A) (C.dualMap h))) :
    IsIsogeny C h := by
  rcases hiso with ⟨n, hn, g, hleft, hright⟩
  refine ⟨n, hn, C.comp (C.dualMap g) (C.bidual B), ?_, ?_⟩
  · have hdhg : C.comp (C.dualMap h) g = natSMul C.add C.zero n (C.bidual A) := by
      calc
        C.comp (C.dualMap h) g
            = C.comp (C.id (C.dual (C.dual A))) (C.comp (C.dualMap h) g) := by rw [C.id_comp]
        _ = C.comp (C.comp (C.bidual A) (C.bidualInv A)) (C.comp (C.dualMap h) g) := by
              rw [C.bidual_inv_right]
        _ = C.comp (C.bidual A) (C.comp (C.comp (C.bidualInv A) (C.dualMap h)) g) := by
              rw [C.comp_assoc, ← C.comp_assoc (C.bidualInv A)]
        _ = C.comp (C.bidual A) (natSMul C.add C.zero n (C.id A)) := by rw [hright]
        _ = natSMul C.add C.zero n (C.bidual A) := by rw [comp_natSMul, C.comp_id]
    calc
      C.comp (C.comp (C.dualMap g) (C.bidual B)) h
          = C.comp (C.dualMap g) (C.comp (C.bidual B) h) := by rw [C.comp_assoc]
      _ = C.comp (C.dualMap g) (C.comp (C.dualMap (C.dualMap h)) (C.bidual (C.dual A))) := by
            rw [← C.bidual_natural]
      _ = C.comp (C.comp (C.dualMap g) (C.dualMap (C.dualMap h))) (C.bidual (C.dual A)) := by
            rw [← C.comp_assoc]
      _ = C.comp (C.dualMap (C.comp (C.dualMap h) g)) (C.bidual (C.dual A)) := by
            rw [← C.dualMap_comp]
      _ = C.comp (C.dualMap (natSMul C.add C.zero n (C.bidual A))) (C.bidual (C.dual A)) := by
            rw [hdhg]
      _ = natSMul C.add C.zero n (C.comp (C.dualMap (C.bidual A)) (C.bidual (C.dual A))) := by
            rw [dualMap_natSMul, natSMul_comp]
      _ = natSMul C.add C.zero n (C.id (C.dual A)) := by rw [C.bidual_dual_coh]
  · have hbid : C.comp (C.bidual B) (C.comp h (C.comp (C.dualMap g) (C.bidual B))) =
        natSMul C.add C.zero n (C.bidual B) := by
      calc
        C.comp (C.bidual B) (C.comp h (C.comp (C.dualMap g) (C.bidual B)))
            = C.comp (C.comp (C.bidual B) h) (C.comp (C.dualMap g) (C.bidual B)) := by
              rw [← C.comp_assoc]
        _ = C.comp (C.comp (C.dualMap (C.dualMap h)) (C.bidual (C.dual A)))
              (C.comp (C.dualMap g) (C.bidual B)) := by
              rw [← C.bidual_natural]
        _ = C.comp (C.comp (C.dualMap (C.dualMap h)) (C.dualMap (C.bidualInv A)))
              (C.comp (C.dualMap g) (C.bidual B)) := by
              rw [← dualMap_bidualInv]
        _ = C.comp (C.dualMap (C.comp (C.bidualInv A) (C.dualMap h)))
              (C.comp (C.dualMap g) (C.bidual B)) := by
              rw [← C.dualMap_comp]
        _ = C.comp (C.comp (C.dualMap (C.comp (C.bidualInv A) (C.dualMap h))) (C.dualMap g))
              (C.bidual B) := by
              rw [← C.comp_assoc]
        _ = C.comp (C.dualMap (C.comp g (C.comp (C.bidualInv A) (C.dualMap h)))) (C.bidual B) := by
              rw [← C.dualMap_comp]
        _ = C.comp (C.dualMap (natSMul C.add C.zero n (C.id (C.dual B)))) (C.bidual B) := by
              rw [hleft]
        _ = natSMul C.add C.zero n (C.bidual B) := by
              rw [dualMap_natSMul, C.dualMap_id, natSMul_comp, C.id_comp]
    calc
      C.comp h (C.comp (C.dualMap g) (C.bidual B))
          = C.comp (C.id B) (C.comp h (C.comp (C.dualMap g) (C.bidual B))) := by rw [C.id_comp]
      _ = C.comp (C.comp (C.bidualInv B) (C.bidual B))
            (C.comp h (C.comp (C.dualMap g) (C.bidual B))) := by
            rw [C.bidual_inv_left]
      _ = C.comp (C.bidualInv B)
            (C.comp (C.bidual B) (C.comp h (C.comp (C.dualMap g) (C.bidual B)))) := by
            rw [C.comp_assoc]
      _ = natSMul C.add C.zero n (C.id B) := by
            rw [hbid, comp_natSMul, C.bidual_inv_left]

end DualityAndPolarization

section MatrixAndDimension

private def matToHom {C : AbelianVarietyCategory} {A B : C.Obj}
    (m : DualPairMatrix C A B) : C.Hom (C.prod A (C.dual A)) (C.prod B (C.dual B)) :=
  C.add
    (C.add (C.comp C.inl (C.comp m.a11 C.fst)) (C.comp C.inl (C.comp m.a12 C.snd)))
    (C.add (C.comp C.inr (C.comp m.a21 C.fst)) (C.comp C.inr (C.comp m.a22 C.snd)))

private theorem matToHom_id (C : AbelianVarietyCategory) (A : C.Obj) :
    matToHom (DualPairMatrix.id C A) = C.id (C.prod A (C.dual A)) := by
  simp only [matToHom, DualPairMatrix.id, C.id_comp, C.zero_comp, C.comp_zero,
    add_zero, C.zero_add]
  exact C.biproduct_id

private theorem matToHom_comp {C : AbelianVarietyCategory} {A B D : C.Obj}
    (g : DualPairMatrix C B D) (f : DualPairMatrix C A B) :
    matToHom (DualPairMatrix.comp g f) = C.comp (matToHom g) (matToHom f) := by
  have hfst : C.comp C.fst (matToHom f) = C.add (C.comp f.a11 C.fst) (C.comp f.a12 C.snd) := by
    simp only [matToHom, C.comp_add, ← C.comp_assoc, C.fst_inl, C.fst_inr,
      C.id_comp, C.zero_comp, add_zero]
  have hsnd : C.comp C.snd (matToHom f) = C.add (C.comp f.a21 C.fst) (C.comp f.a22 C.snd) := by
    simp only [matToHom, C.comp_add, ← C.comp_assoc, C.snd_inl, C.snd_inr,
      C.id_comp, C.zero_comp, C.zero_add]
  have hrhs : C.comp (matToHom g) (matToHom f) =
      C.add
        (C.add
          (C.comp C.inl (C.comp g.a11 (C.comp C.fst (matToHom f))))
          (C.comp C.inl (C.comp g.a12 (C.comp C.snd (matToHom f)))))
        (C.add
          (C.comp C.inr (C.comp g.a21 (C.comp C.fst (matToHom f))))
          (C.comp C.inr (C.comp g.a22 (C.comp C.snd (matToHom f))))) := by
    simp only [matToHom, C.add_comp, C.comp_assoc]
  rw [hrhs, hfst, hsnd]
  simp only [matToHom, DualPairMatrix.comp, C.comp_add, C.add_comp, C.comp_assoc]
  congr 1
  · rw [C.add_assoc, ← C.add_assoc (C.comp _ (C.comp g.a12 _)),
      C.add_comm (C.comp _ (C.comp g.a12 _)), C.add_assoc, ← C.add_assoc]
  · rw [C.add_assoc, ← C.add_assoc (C.comp _ (C.comp g.a22 _)),
      C.add_comm (C.comp _ (C.comp g.a22 _)), C.add_assoc, ← C.add_assoc]

private theorem symplecticIso_dim_eq (C : AbelianVarietyCategory) {A B : C.Obj}
    (f : SymplecticIso C A B) : C.dim (C.dual B) = C.dim A := by
  have hL : C.comp (matToHom f.mat.dagger) (matToHom f.mat) = C.id (C.prod A (C.dual A)) := by
    rw [← matToHom_comp, f.left_inv, matToHom_id]
  have hR : C.comp (matToHom f.mat) (matToHom f.mat.dagger) = C.id (C.prod B (C.dual B)) := by
    rw [← matToHom_comp, f.right_inv, matToHom_id]
  have hdim : C.dim (C.prod A (C.dual A)) = C.dim (C.prod B (C.dual B)) :=
    C.dim_iso (matToHom f.mat) (matToHom f.mat.dagger) hL hR
  rw [C.dim_prod, C.dim_prod, C.dim_dual, C.dim_dual] at hdim
  rw [C.dim_dual]
  omega

private theorem DualPairMatrix.ext {C : AbelianVarietyCategory} {A B : C.Obj}
    {f g : DualPairMatrix C A B}
    (h11 : f.a11 = g.a11) (h12 : f.a12 = g.a12)
    (h21 : f.a21 = g.a21) (h22 : f.a22 = g.a22) : f = g := by
  cases f; cases g; cases h11; cases h12; cases h21; cases h22; rfl

private theorem add_swap4 (C : AbelianVarietyCategory) {X Y : C.Obj} (a b c d : C.Hom X Y) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]

private theorem DualPairMatrix.comp_assoc {C : AbelianVarietyCategory} {A B D E : C.Obj}
    (h : DualPairMatrix C D E) (g : DualPairMatrix C B D) (f : DualPairMatrix C A B) :
    DualPairMatrix.comp (DualPairMatrix.comp h g) f =
      DualPairMatrix.comp h (DualPairMatrix.comp g f) := by
  apply DualPairMatrix.ext <;>
  · simp only [DualPairMatrix.comp, C.add_comp, C.comp_add, C.comp_assoc]
    exact add_swap4 C _ _ _ _

private theorem DualPairMatrix.comp_id {C : AbelianVarietyCategory} {A B : C.Obj}
    (f : DualPairMatrix C A B) :
    DualPairMatrix.comp f (DualPairMatrix.id C A) = f := by
  apply DualPairMatrix.ext <;>
    simp only [DualPairMatrix.comp, DualPairMatrix.id, C.comp_id, C.comp_zero,
      add_zero, C.zero_add]

private theorem DualPairMatrix.id_comp {C : AbelianVarietyCategory} {A B : C.Obj}
    (f : DualPairMatrix C A B) :
    DualPairMatrix.comp (DualPairMatrix.id C B) f = f := by
  apply DualPairMatrix.ext <;>
    simp only [DualPairMatrix.comp, DualPairMatrix.id, C.id_comp, C.zero_comp,
      add_zero, C.zero_add]

private theorem DualPairMatrix.dagger_comp {C : AbelianVarietyCategory} {A B D : C.Obj}
    (g : DualPairMatrix C B D) (f : DualPairMatrix C A B) :
    (DualPairMatrix.comp g f).dagger = DualPairMatrix.comp f.dagger g.dagger := by
  apply DualPairMatrix.ext
  · simp only [DualPairMatrix.dagger, DualPairMatrix.comp, C.dualMap_add, C.dualMap_comp,
      C.comp_add, C.add_comp, comp_neg, neg_comp, neg_neg, C.comp_assoc]
    rw [C.add_comm]
    congr 1
    rw [← C.comp_assoc (C.bidual B), C.bidual_inv_right, C.id_comp]
  · simp only [DualPairMatrix.dagger, DualPairMatrix.comp, C.dualMap_add, C.dualMap_comp,
      C.comp_add, C.add_comp, comp_neg, neg_comp, neg_add_rev, C.comp_assoc]
    rw [C.add_comm]
    congr 1
    · rw [← C.comp_assoc (C.bidual B), C.bidual_inv_right, C.id_comp]
  · simp only [DualPairMatrix.dagger, DualPairMatrix.comp, C.dualMap_add, C.dualMap_comp,
      C.comp_add, C.add_comp, comp_neg, neg_comp, neg_add_rev, C.comp_assoc]
    rw [C.add_comm]
    congr 1
    · rw [← C.comp_assoc (C.bidual B), C.bidual_inv_right, C.id_comp]
  · simp only [DualPairMatrix.dagger, DualPairMatrix.comp, C.dualMap_add, C.dualMap_comp,
      comp_neg, neg_comp, neg_neg, C.comp_assoc]
    rw [C.add_comm]
    congr 1
    · rw [← C.comp_assoc (C.bidual B), C.bidual_inv_right, C.id_comp]

private def upperShear {C : AbelianVarietyCategory} {A : C.Obj}
    (psi : C.Hom (C.dual A) A) : DualPairMatrix C A A where
  a11 := C.id A
  a12 := psi
  a21 := C.zero
  a22 := C.id (C.dual A)

private theorem upperShear_dagger {C : AbelianVarietyCategory} {A : C.Obj}
    (psi : C.Hom (C.dual A) A)
    (hsym : C.comp (C.bidualInv A) (C.dualMap psi) = psi) :
    (upperShear psi).dagger = upperShear (C.neg psi) := by
  apply DualPairMatrix.ext
  · simp only [DualPairMatrix.dagger, upperShear, C.dualMap_id, C.id_comp, C.bidual_inv_left]
  · simp only [DualPairMatrix.dagger, upperShear, hsym]
  · simp only [DualPairMatrix.dagger, upperShear, dualMap_zero, C.zero_comp, neg_zero]
  · simp only [DualPairMatrix.dagger, upperShear, C.dualMap_id]

private theorem upperShear_comp {C : AbelianVarietyCategory} {A : C.Obj}
    (psi1 psi2 : C.Hom (C.dual A) A) :
    DualPairMatrix.comp (upperShear psi1) (upperShear psi2) =
      upperShear (C.add psi2 psi1) := by
  apply DualPairMatrix.ext
  · simp only [DualPairMatrix.comp, upperShear, C.comp_id, C.comp_zero, add_zero]
  · simp only [DualPairMatrix.comp, upperShear, C.id_comp, C.comp_id]
  · simp only [DualPairMatrix.comp, upperShear, C.zero_comp, C.id_comp, add_zero]
  · simp only [DualPairMatrix.comp, upperShear, C.zero_comp, C.comp_id, C.zero_add]

private def upperShearIso {C : AbelianVarietyCategory} {A : C.Obj}
    (psi : C.Hom (C.dual A) A)
    (hsym : C.comp (C.bidualInv A) (C.dualMap psi) = psi) : SymplecticIso C A A where
  mat := upperShear psi
  left_inv := by
    rw [upperShear_dagger psi hsym, upperShear_comp, C.add_neg]
    rfl
  right_inv := by
    rw [upperShear_dagger psi hsym, upperShear_comp, neg_add]
    rfl

private def compSymplecticIso {C : AbelianVarietyCategory} {A B D : C.Obj}
    (g : SymplecticIso C B D) (f : SymplecticIso C A B) : SymplecticIso C A D where
  mat := DualPairMatrix.comp g.mat f.mat
  left_inv := by
    rw [DualPairMatrix.dagger_comp, DualPairMatrix.comp_assoc,
      ← DualPairMatrix.comp_assoc g.mat.dagger g.mat, g.left_inv,
      DualPairMatrix.id_comp, f.left_inv]
  right_inv := by
    rw [DualPairMatrix.dagger_comp, DualPairMatrix.comp_assoc,
      ← DualPairMatrix.comp_assoc f.mat f.mat.dagger, f.right_inv,
      DualPairMatrix.id_comp, g.right_inv]

private def daggerSymplecticIso {C : AbelianVarietyCategory} {A B : C.Obj}
    (f : SymplecticIso C A B) (hdd : f.mat.dagger.dagger = f.mat) : SymplecticIso C B A where
  mat := f.mat.dagger
  left_inv := by rw [hdd, f.right_inv]
  right_inv := by rw [hdd, f.left_inv]

private theorem upperShear_dagger_dagger {C : AbelianVarietyCategory} {A : C.Obj}
    (psi : C.Hom (C.dual A) A)
    (hsym : C.comp (C.bidualInv A) (C.dualMap psi) = psi) :
    (upperShear psi).dagger.dagger = upperShear psi := by
  rw [upperShear_dagger psi hsym, upperShear_dagger (C.neg psi), neg_neg]
  rw [dualMap_neg, comp_neg, hsym]

end MatrixAndDimension

section RosatiOrthogonality

private def rosatiForm (C : AbelianVarietyCategory) {A B : C.Obj}
    (lamB : C.Hom B (C.dual B)) (psiA : C.Hom (C.dual A) A)
    (u v : C.Hom (C.dual B) (C.dual A)) : Int :=
  C.tr (C.comp lamB (C.comp (C.bidualInv B) (C.comp (C.dualMap u) (C.comp (C.bidual A) (C.comp psiA v)))))

private theorem rosatiForm_zero_right (C : AbelianVarietyCategory) {A B : C.Obj}
    (lamB : C.Hom B (C.dual B)) (psiA : C.Hom (C.dual A) A)
    (u : C.Hom (C.dual B) (C.dual A)) :
    rosatiForm C lamB psiA u C.zero = 0 := by
  simp only [rosatiForm, C.comp_zero, tr_zero]

private theorem rosatiForm_add_right (C : AbelianVarietyCategory) {A B : C.Obj}
    (lamB : C.Hom B (C.dual B)) (psiA : C.Hom (C.dual A) A)
    (u v1 v2 : C.Hom (C.dual B) (C.dual A)) :
    rosatiForm C lamB psiA u (C.add v1 v2) =
      rosatiForm C lamB psiA u v1 + rosatiForm C lamB psiA u v2 := by
  simp only [rosatiForm, C.comp_add, C.tr_add]

private theorem rosatiForm_intSMul_right (C : AbelianVarietyCategory) {A B : C.Obj}
    (lamB : C.Hom B (C.dual B)) (psiA : C.Hom (C.dual A) A)
    (u v : C.Hom (C.dual B) (C.dual A)) (z : Int) :
    rosatiForm C lamB psiA u (intSMul C.add C.zero C.neg z v) =
      z * rosatiForm C lamB psiA u v := by
  simp only [rosatiForm, comp_intSMul, tr_intSMul]

private theorem rosatiForm_finSum_right (C : AbelianVarietyCategory) {A B : C.Obj}
    (lamB : C.Hom B (C.dual B)) (psiA : C.Hom (C.dual A) A)
    (u : C.Hom (C.dual B) (C.dual A)) {n : Nat} (v : Fin n → C.Hom (C.dual B) (C.dual A)) :
    rosatiForm C lamB psiA u (finSum C.add C.zero v) =
      finSum (· + ·) 0 (fun i => rosatiForm C lamB psiA u (v i)) := by
  simp only [rosatiForm, comp_finSum, tr_finSum]

private theorem rosatiForm_symm (C : AbelianVarietyCategory) {A B : C.Obj}
    {lamB : C.Hom B (C.dual B)} {psiA : C.Hom (C.dual A) A}
    (hpolB : C.IsPolarization lamB)
    (hsymA : C.comp (C.bidualInv A) (C.dualMap psiA) = psiA)
    (u v : C.Hom (C.dual B) (C.dual A)) :
    rosatiForm C lamB psiA u v = rosatiForm C lamB psiA v u := by
  unfold rosatiForm
  rw [← C.tr_dual]
  have h1 :
      C.dualMap (C.comp lamB (C.comp (C.bidualInv B)
        (C.comp (C.dualMap u) (C.comp (C.bidual A) (C.comp psiA v))))) =
      C.comp (C.comp (C.dualMap v) (C.comp (C.bidual A) (C.comp psiA u)))
        (C.comp lamB (C.bidualInv B)) := by
    simp only [C.dualMap_comp, dualMap_bidualInv, dualMap_psi_eq C hsymA,
      dualMap_lam_eq C hpolB, C.comp_assoc]
    rw [← C.comp_assoc (C.dualMap (C.dualMap u)), C.bidual_natural u,
      ← C.comp_assoc (C.dualMap (C.bidual A)), ← C.comp_assoc (C.dualMap (C.bidual A)),
      C.bidual_dual_coh, C.id_comp]
  rw [h1, C.tr_mul_comm]
  simp only [C.comp_assoc]

private theorem symplectic_rel_12 (C : AbelianVarietyCategory) {A B : C.Obj}
    (f : SymplecticIso C A B) :
    C.comp f.mat.a11 (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) =
      C.comp f.mat.a12 (C.dualMap f.mat.a11) := by
  have h12 : (DualPairMatrix.comp f.mat f.mat.dagger).a12 = (DualPairMatrix.id C B).a12 :=
    congrArg DualPairMatrix.a12 f.right_inv
  simp only [DualPairMatrix.comp, DualPairMatrix.dagger, DualPairMatrix.id, comp_neg] at h12
  rw [C.add_comm] at h12
  exact (eq_of_add_neg_eq_zero C h12).symm

private theorem symplectic_rel_22 (C : AbelianVarietyCategory) {A B : C.Obj}
    (f : SymplecticIso C A B) :
    C.add (C.comp f.mat.a22 (C.dualMap f.mat.a11))
      (C.neg (C.comp f.mat.a21 (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)))) =
      C.id (C.dual B) := by
  have h22 : (DualPairMatrix.comp f.mat f.mat.dagger).a22 = (DualPairMatrix.id C B).a22 :=
    congrArg DualPairMatrix.a22 f.right_inv
  simp only [DualPairMatrix.comp, DualPairMatrix.dagger, DualPairMatrix.id, comp_neg] at h22
  rw [C.add_comm] at h22
  exact h22

private theorem orthogonal_vectors_step (C : AbelianVarietyCategory) {A B : C.Obj}
    (f : SymplecticIso C A B)
    {lamB : C.Hom B (C.dual B)} {psiA : C.Hom (C.dual A) A}
    (hpolB : C.IsPolarization lamB)
    (hsymA : C.comp (C.bidualInv A) (C.dualMap psiA) = psiA)
    {n1 n2 : Nat} {w1 w2 : C.Hom (C.dual B) (C.dual B)}
    (hw1 : C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) w1 =
      natSMul C.add C.zero n1 (C.comp psiA (C.comp (C.dualMap f.mat.a11) w1)))
    (hw2 : C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) w2 =
      natSMul C.add C.zero n2 (C.comp psiA (C.comp (C.dualMap f.mat.a11) w2))) :
    (n1 : Int) * rosatiForm C lamB psiA
        (C.comp (C.dualMap f.mat.a11) w1) (C.comp (C.dualMap f.mat.a11) w2) =
      (n2 : Int) * rosatiForm C lamB psiA
        (C.comp (C.dualMap f.mat.a11) w1) (C.comp (C.dualMap f.mat.a11) w2) := by
  let S : C.Hom (C.dual B) B :=
    C.comp f.mat.a11 (C.comp (C.bidualInv A) (C.dualMap f.mat.a12))
  let T : C.Hom (C.dual B) (C.dual B) :=
    C.comp lamB (C.comp (C.bidualInv B)
      (C.comp (C.dualMap w1) (C.comp (C.bidual B) (C.comp S w2))))
  have hway2 : C.tr T = (n2 : Int) * rosatiForm C lamB psiA
      (C.comp (C.dualMap f.mat.a11) w1) (C.comp (C.dualMap f.mat.a11) w2) := by
    have hT : T = natSMul C.add C.zero n2
        (C.comp lamB (C.comp (C.bidualInv B)
          (C.comp (C.dualMap (C.comp (C.dualMap f.mat.a11) w1))
            (C.comp (C.bidual A) (C.comp psiA (C.comp (C.dualMap f.mat.a11) w2)))))) := by
      simp only [T, S]
      rw [C.comp_assoc f.mat.a11, hw2, comp_natSMul, comp_natSMul, comp_natSMul,
        comp_natSMul, comp_natSMul]
      congr 1
      rw [C.dualMap_comp]
      simp only [C.comp_assoc]
      congr 3
      rw [← C.comp_assoc (C.bidual B) f.mat.a11, ← C.bidual_natural f.mat.a11, C.comp_assoc]
    rw [hT, tr_natSMul]
    rfl
  have hSdual : C.dualMap S = C.comp (C.bidual B) S := by
    have hSeq : S = C.comp f.mat.a12 (C.dualMap f.mat.a11) := symplectic_rel_12 C f
    calc
      C.dualMap S = C.dualMap (C.comp f.mat.a12 (C.dualMap f.mat.a11)) := by rw [hSeq]
      _ = C.comp (C.dualMap (C.dualMap f.mat.a11)) (C.dualMap f.mat.a12) := by
            rw [C.dualMap_comp]
      _ = C.comp (C.comp (C.bidual B) (C.comp f.mat.a11 (C.bidualInv A)))
            (C.dualMap f.mat.a12) := by rw [dualMap_dualMap_eq]
      _ = C.comp (C.bidual B) S := by simp only [S, C.comp_assoc]
  have hway1 : C.tr T = (n1 : Int) * rosatiForm C lamB psiA
      (C.comp (C.dualMap f.mat.a11) w2) (C.comp (C.dualMap f.mat.a11) w1) := by
    rw [← C.tr_dual]
    have hTdual : C.dualMap T =
        C.comp (C.comp (C.dualMap w2) (C.comp (C.bidual B) (C.comp S w1)))
          (C.comp lamB (C.bidualInv B)) := by
      simp only [T, C.dualMap_comp, dualMap_bidualInv, dualMap_lam_eq C hpolB,
        hSdual, C.comp_assoc]
      rw [← C.comp_assoc (C.dualMap (C.dualMap w1)), C.bidual_natural w1,
        ← C.comp_assoc (C.dualMap (C.bidual B)), ← C.comp_assoc (C.dualMap (C.bidual B)),
        C.bidual_dual_coh, C.id_comp]
    rw [hTdual, C.tr_mul_comm]
    have hT2 :
        C.comp (C.comp lamB (C.bidualInv B))
          (C.comp (C.dualMap w2) (C.comp (C.bidual B) (C.comp S w1))) =
        natSMul C.add C.zero n1
          (C.comp lamB (C.comp (C.bidualInv B)
            (C.comp (C.dualMap (C.comp (C.dualMap f.mat.a11) w2))
              (C.comp (C.bidual A) (C.comp psiA (C.comp (C.dualMap f.mat.a11) w1)))))) := by
      simp only [S, C.comp_assoc]
      rw [← C.comp_assoc (C.bidualInv A) (C.dualMap f.mat.a12) w1, hw1,
        comp_natSMul, comp_natSMul, comp_natSMul, comp_natSMul, comp_natSMul]
      congr 1
      rw [C.dualMap_comp]
      simp only [C.comp_assoc]
      congr 3
      rw [← C.comp_assoc (C.bidual B) f.mat.a11, ← C.bidual_natural f.mat.a11, C.comp_assoc]
    rw [hT2, tr_natSMul]
    rfl
  rw [rosatiForm_symm C hpolB hsymA] at hway1
  rw [← hway1, hway2]

end RosatiOrthogonality

/--
**Main Theorem (MO 25952 / Orlov's Factorization Property)**:
Every symplectic isomorphism `f : A × A^ -> B × B^` between abelian varieties
can be factored as `f = f₁ ∘ f₂`, where `f₁ : A × A^ -> B × B^` and
`f₂ : A × A^ -> A × A^` are symplectic isomorphisms whose `(1,2)`-entries are
isogenies.
-/
private theorem main_proof :
    ∀ (C : AbelianVarietyCategory) (A B : C.Obj) (f : SymplecticIso C A B),
      ∃ (f1 : SymplecticIso C A B) (f2 : SymplecticIso C A A),
        DualPairMatrix.comp f1.mat f2.mat = f.mat ∧
        IsIsogeny C f1.mat.a12 ∧
        IsIsogeny C f2.mat.a12 := by
  intro C A B f
  rcases C.exists_polarization A with ⟨lamA, hpolA⟩
  rcases C.exists_polarization B with ⟨lamB, hpolB⟩
  rcases C.pol_isIsogeny hpolA with ⟨nA, hnA, psiA, hpsiA_left, hpsiA_right⟩
  have hsymA : C.comp (C.bidualInv A) (C.dualMap psiA) = psiA :=
    pol_psi_symm C hpolA hnA hpsiA_left hpsiA_right
  rcases C.hom_fin_rank (C.dual B) (C.dual A) with ⟨D, hD⟩
  have hex : ∃ k : Fin (D + 1),
      IsIsogeny C (C.add f.mat.a12
        (C.neg (C.comp f.mat.a11 (natSMul C.add C.zero (k.val + 1) psiA)))) := by
    apply Classical.byContradiction
    intro hno
    have hnot : ∀ k : Fin (D + 1),
        ¬ IsIsogeny C (C.add f.mat.a12
          (C.neg (C.comp f.mat.a11 (natSMul C.add C.zero (k.val + 1) psiA)))) := by
      intro k hk
      exact hno ⟨k, hk⟩
    have hdim : C.dim (C.dual B) = C.dim A := symplecticIso_dim_eq C f
    have hker : ∀ k : Fin (D + 1), ∃ w : C.Hom (C.dual B) (C.dual B),
        w ≠ C.zero ∧
        C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) w =
          natSMul C.add C.zero (k.val + 1) (C.comp psiA (C.comp (C.dualMap f.mat.a11) w)) := by
      intro k
      let hk := C.add f.mat.a12
        (C.neg (C.comp f.mat.a11 (natSMul C.add C.zero (k.val + 1) psiA)))
      have hnt : ¬ IsIsogeny C (C.comp (C.bidualInv A) (C.dualMap hk)) := by
        intro hiso
        exact hnot k (isIsogeny_of_trans12 C hk hiso)
      rcases C.poincare_kernel_witness (C.comp (C.bidualInv A) (C.dualMap hk)) hdim hnt with
        ⟨w, hw0, hkw⟩
      refine ⟨w, hw0, ?_⟩
      have htrans : C.comp (C.bidualInv A) (C.dualMap hk) =
          C.add (C.comp (C.bidualInv A) (C.dualMap f.mat.a12))
            (C.neg (natSMul C.add C.zero (k.val + 1) (C.comp psiA (C.dualMap f.mat.a11)))) := by
        simp only [hk, C.dualMap_add, dualMap_neg, C.dualMap_comp, dualMap_natSMul,
          C.comp_add, comp_neg, comp_natSMul]
        rw [← C.comp_assoc (C.bidualInv A) (C.dualMap psiA), hsymA]
      rw [htrans, C.add_comp, neg_comp, natSMul_comp, C.comp_assoc psiA] at hkw
      exact eq_of_add_neg_eq_zero C hkw
    let w : Fin (D + 1) → C.Hom (C.dual B) (C.dual B) :=
      fun k => Classical.choose (hker k)
    have hw_spec : ∀ k, w k ≠ C.zero ∧
        C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) (w k) =
          natSMul C.add C.zero (k.val + 1) (C.comp psiA (C.comp (C.dualMap f.mat.a11) (w k))) :=
      fun k => Classical.choose_spec (hker k)
    let u : Fin (D + 1) → C.Hom (C.dual B) (C.dual A) :=
      fun k => C.comp (C.dualMap f.mat.a11) (w k)
    have hu_ne : ∀ k, u k ≠ C.zero := by
      intro k hu0
      apply (hw_spec k).1
      have h12w : C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) (w k) = C.zero := by
        rw [(hw_spec k).2]
        change natSMul C.add C.zero (k.val + 1) (C.comp psiA (u k)) = C.zero
        rw [hu0, C.comp_zero, natSMul_zero_hom]
      calc
        w k = C.comp (C.id (C.dual B)) (w k) := by rw [C.id_comp]
        _ = C.comp (C.add (C.comp f.mat.a22 (C.dualMap f.mat.a11))
              (C.neg (C.comp f.mat.a21 (C.comp (C.bidualInv A) (C.dualMap f.mat.a12))))) (w k) := by
              rw [symplectic_rel_22 C f]
        _ = C.add (C.comp f.mat.a22 (u k))
              (C.neg (C.comp f.mat.a21 (C.comp (C.comp (C.bidualInv A) (C.dualMap f.mat.a12)) (w k)))) := by
              rw [C.add_comp, neg_comp, C.comp_assoc, C.comp_assoc]
        _ = C.zero := by
              rw [hu0, h12w, C.comp_zero, C.comp_zero, neg_zero, C.zero_add]
    have hu_orth : ∀ i j : Fin (D + 1), i ≠ j → rosatiForm C lamB psiA (u i) (u j) = 0 := by
      intro i j hij
      have hmul : ((i.val + 1 : Nat) : Int) * rosatiForm C lamB psiA (u i) (u j) =
          ((j.val + 1 : Nat) : Int) * rosatiForm C lamB psiA (u i) (u j) :=
        orthogonal_vectors_step C f hpolB hsymA (hw_spec i).2 (hw_spec j).2
      have hne : ((i.val + 1 : Nat) : Int) ≠ ((j.val + 1 : Nat) : Int) := by
        intro heq
        apply hij
        apply Fin.ext
        omega
      have hdiff : (((i.val + 1 : Nat) : Int) - ((j.val + 1 : Nat) : Int)) *
          rosatiForm C lamB psiA (u i) (u j) = 0 := by
        have : (((i.val + 1 : Nat) : Int) - ((j.val + 1 : Nat) : Int)) *
            rosatiForm C lamB psiA (u i) (u j) =
            ((i.val + 1 : Nat) : Int) * rosatiForm C lamB psiA (u i) (u j) -
            ((j.val + 1 : Nat) : Int) * rosatiForm C lamB psiA (u i) (u j) :=
          Int.sub_mul _ _ _
        rw [this]
        omega
      rcases Int.mul_eq_zero.mp hdiff with h0 | h0
      · exfalso
        apply hne
        omega
      · exact h0
    rcases hD u with ⟨c, ⟨k, hck⟩, hsum⟩
    have h0 : rosatiForm C lamB psiA (u k)
        (finSum C.add C.zero (fun i => intSMul C.add C.zero C.neg (c i) (u i))) = 0 := by
      rw [hsum, rosatiForm_zero_right]
    rw [rosatiForm_finSum_right] at h0
    have hsingle :
        finSum (· + ·) 0 (fun i => rosatiForm C lamB psiA (u k) (intSMul C.add C.zero C.neg (c i) (u i))) =
        c k * rosatiForm C lamB psiA (u k) (u k) := by
      rw [finSum_int_single _ k]
      · exact rosatiForm_intSMul_right C lamB psiA (u k) (u k) (c k)
      · intro i hik
        rw [rosatiForm_intSMul_right, hu_orth k i (Ne.symm hik)]
        omega
    rw [hsingle] at h0
    have hpos : 0 < rosatiForm C lamB psiA (u k) (u k) :=
      C.pol_rosati_pos hpolA hpolB hnA hpsiA_left hpsiA_right (u k) (hu_ne k)
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact hck h1
    · omega
  rcases hex with ⟨k, hk_iso⟩
  let m : Nat := k.val + 1
  let psi : C.Hom (C.dual A) A := natSMul C.add C.zero m psiA
  have hsym_psi : C.comp (C.bidualInv A) (C.dualMap psi) = psi := by
    simp only [psi, dualMap_natSMul, comp_natSMul, hsymA]
  let f2 : SymplecticIso C A A := upperShearIso psi hsym_psi
  let f2inv : SymplecticIso C A A := daggerSymplecticIso f2 (upperShear_dagger_dagger psi hsym_psi)
  let f1 : SymplecticIso C A B := compSymplecticIso f f2inv
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · show DualPairMatrix.comp (DualPairMatrix.comp f.mat f2.mat.dagger) f2.mat = f.mat
    rw [DualPairMatrix.comp_assoc, f2.left_inv, DualPairMatrix.comp_id]
  · have ha12 : f1.mat.a12 = C.add f.mat.a12 (C.neg (C.comp f.mat.a11 psi)) := by
      change C.add (C.comp f.mat.a11 f2.mat.dagger.a12) (C.comp f.mat.a12 f2.mat.dagger.a22) = _
      have hdag : f2.mat.dagger = upperShear (C.neg psi) := upperShear_dagger psi hsym_psi
      rw [hdag]
      simp only [upperShear, C.comp_id, comp_neg, C.add_comm]
    rw [ha12]
    exact hk_iso
  · refine ⟨nA * m, Nat.mul_pos hnA (Nat.succ_pos k.val), lamA, ?_, ?_⟩
    · change C.comp lamA psi = natSMul C.add C.zero (nA * m) (C.id (C.dual A))
      rw [comp_natSMul, hpsiA_right, natSMul_mul_nat]
    · change C.comp psi lamA = natSMul C.add C.zero (nA * m) (C.id A)
      rw [natSMul_comp, hpsiA_left, natSMul_mul_nat]

end OMA.S_mo_25952

theorem OMA.solution : type_of% @OMA.S_mo_25952.main :=
  OMA.S_mo_25952.main_proof
