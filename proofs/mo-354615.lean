import OMAStatements.S_mo_354615

-- Proof by @kent234535 (Boyang Fan), recovered from closed PR #248856
-- (rejected only because it was filed before the statement PR merged).

namespace OMA.S_mo_354615.Proof

open OMA.S_mo_354615

/-! ## Section 1: Basic associative ring lemmas (pure constructive) -/

private theorem add_right_neg (R : AssocRing) (a : R.carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem add_left_cancel (R : AssocRing) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero (R : AssocRing) (a : R.carrier) :
    R.mul a R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private theorem zero_mul (R : AssocRing) (a : R.carrier) :
    R.mul R.zero a = R.zero := by
  apply add_left_cancel R (a := R.mul R.zero a)
  rw [← R.right_distrib, R.add_zero, R.add_zero]

private theorem neg_eq_of_add_eq_zero (R : AssocRing) {a b : R.carrier}
    (h : R.add a b = R.zero) : a = R.neg b := by
  apply add_left_cancel R (a := b)
  rw [R.add_comm b a, h, add_right_neg]

private theorem neg_zero (R : AssocRing) : R.neg R.zero = R.zero := by
  symm
  exact neg_eq_of_add_eq_zero R (R.add_zero R.zero)

private theorem neg_neg (R : AssocRing) (a : R.carrier) : R.neg (R.neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero R (add_right_neg R a)

private theorem neg_add (R : AssocRing) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
      R.add_assoc a (R.neg b) b, R.add_left_neg, R.add_zero, R.add_left_neg]

private theorem neg_mul (R : AssocRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero R
  rw [← R.right_distrib, R.add_left_neg, zero_mul]

private theorem mul_neg (R : AssocRing) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_left_neg, mul_zero]

private theorem neg_mul_neg (R : AssocRing) (a b : R.carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

private theorem add_swap4 (R : AssocRing) (a b c d : R.carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

/-! ## Section 2: Path evaluation lemmas -/

private theorem evalArrow_src {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) (a : ArrowAn n) :
    R.mul (φ.idem a.src) (evalArrow φ a) = evalArrow φ a := by
  cases a with
  | fwd i hi => exact φ.fwd_src i hi
  | bwd i hi => exact φ.bwd_src i hi

private theorem evalArrow_tgt {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) (a : ArrowAn n) :
    R.mul (evalArrow φ a) (φ.idem a.tgt) = evalArrow φ a := by
  cases a with
  | fwd i hi => exact φ.fwd_tgt i hi
  | bwd i hi => exact φ.bwd_tgt i hi

private theorem evalPath_src_mul {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    {u v : Fin n} {w : List (ArrowAn n)} (hw : IsValidPath u v w) :
    R.mul (φ.idem u) (evalPath φ u w) = evalPath φ u w := by
  cases w with
  | nil =>
    simp only [evalPath]
    rw [φ.idem_mul u u]
    simp
  | cons a rest =>
    simp only [evalPath]
    rw [← R.mul_assoc, ← hw.1, evalArrow_src]

private theorem evalPath_append {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    {u m v : Fin n} {p q : List (ArrowAn n)}
    (hp : IsValidPath u m p) (hq : IsValidPath m v q) :
    evalPath φ u (p ++ q) = R.mul (evalPath φ u p) (evalPath φ m q) := by
  induction p generalizing u with
  | nil =>
    cases hp
    simp only [List.nil_append, evalPath]
    exact (evalPath_src_mul φ hq).symm
  | cons a rest ih =>
    simp only [List.cons_append, evalPath]
    rw [ih hp.2, R.mul_assoc]

private theorem isValidPath_append {n : Nat} {u m v : Fin n} {p q : List (ArrowAn n)}
    (hp : IsValidPath u m p) (hq : IsValidPath m v q) :
    IsValidPath u v (p ++ q) := by
  induction p generalizing u with
  | nil =>
    cases hp
    exact hq
  | cons a rest ih =>
    exact ⟨hp.1, ih hp.2⟩

private theorem isValidPath_split {n : Nat} {u v : Fin n} {p q : List (ArrowAn n)}
    (h : IsValidPath u v (p ++ q)) :
    ∃ m : Fin n, IsValidPath u m p ∧ IsValidPath m v q := by
  induction p generalizing u with
  | nil =>
    exact ⟨u, rfl, h⟩
  | cons a rest ih =>
    obtain ⟨m, h1, h2⟩ := ih h.2
    exact ⟨m, ⟨h.1, h1⟩, h2⟩

/-! ## Section 3: Part 1 — Preprojective algebra A_n (J^n = 0 & exact Cartan sum) -/

private def signApply (R : AssocRing) (s : Bool) (x : R.carrier) : R.carrier :=
  if s then x else R.neg x

private theorem signApply_neg (R : AssocRing) (s : Bool) (x : R.carrier) :
    R.neg (signApply R s x) = signApply R (!s) x := by
  cases s with
  | true => rfl
  | false => simp [signApply, neg_neg]

private theorem signApply_mul_left (R : AssocRing) (s : Bool) (a b : R.carrier) :
    R.mul a (signApply R s b) = signApply R s (R.mul a b) := by
  cases s with
  | true => rfl
  | false => exact mul_neg R a b

private def upPath (n : Nat) (u : Nat) : (k : Nat) → (u + k < n) → List (ArrowAn n)
  | 0, _ => []
  | k + 1, h => ArrowAn.fwd u (by omega) :: upPath n (u + 1) k (by omega)

private def dnPath (n : Nat) (u : Nat) : (k : Nat) → (u < n) → (k ≤ u) → List (ArrowAn n)
  | 0, _, _ => []
  | k + 1, hu, hk => ArrowAn.bwd (u - 1) (by omega) :: dnPath n (u - 1) k (by omega) (by omega)

private theorem upPath_valid (n : Nat) (u k : Nat) (h : u + k < n) :
    IsValidPath ⟨u, by omega⟩ ⟨u + k, h⟩ (upPath n u k h) := by
  induction k generalizing u with
  | zero =>
    apply Fin.ext; simp
  | succ k ih =>
    refine ⟨rfl, ?_⟩
    have h1 := ih (u + 1) (by omega)
    have hfin : (⟨u + 1 + k, by omega⟩ : Fin n) = ⟨u + (k + 1), h⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at h1
    exact h1

private theorem dnPath_valid (n : Nat) (u k : Nat) (hu : u < n) (hk : k ≤ u) :
    IsValidPath ⟨u, hu⟩ ⟨u - k, by omega⟩ (dnPath n u k hu hk) := by
  induction k generalizing u with
  | zero =>
    apply Fin.ext; simp
  | succ k ih =>
    refine ⟨Fin.ext (by simp [ArrowAn.src]; omega), ?_⟩
    have h1 := ih (u - 1) (by omega) (by omega)
    have hfin : (⟨u - 1 - k, by omega⟩ : Fin n) = ⟨u - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at h1
    exact h1

private theorem upPath_congr (n u1 u2 k : Nat) (h1 : u1 + k < n) (h2 : u2 + k < n) (hu : u1 = u2) :
    upPath n u1 k h1 = upPath n u2 k h2 := by
  subst hu; rfl

private theorem dnPath_congr (n u1 u2 k : Nat) (hu1 : u1 < n) (hu2 : u2 < n)
    (hk1 : k ≤ u1) (hk2 : k ≤ u2) (hu : u1 = u2) :
    dnPath n u1 k hu1 hk1 = dnPath n u2 k hu2 hk2 := by
  subst hu; rfl

private theorem p1_bwd_fwd_eq {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    (hp1 : SatisfiesP1 φ) (u : Nat) (hu : u < n) (hu0 : 0 < u) :
    let hlt : u - 1 + 1 < n := by omega
    R.mul (φ.bwdVal (u - 1) hlt) (φ.fwdVal (u - 1) hlt) =
      if h : u + 1 < n then R.neg (R.mul (φ.fwdVal u h) (φ.bwdVal u h)) else R.zero := by
  have hrel := hp1 ⟨u, hu⟩
  unfold preprojElem at hrel
  dsimp only at hrel
  rw [dif_pos hu0] at hrel
  rcases Decidable.em (u + 1 < n) with h | h
  · rw [dif_pos h] at hrel ⊢
    rw [R.add_comm] at hrel
    exact neg_eq_of_add_eq_zero R hrel
  · rw [dif_neg h] at hrel ⊢
    rw [R.zero_add] at hrel
    exact hrel

private theorem p1_fwd_bwd_eq {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    (hp1 : SatisfiesP1 φ) (u : Nat) (hu1 : u + 1 < n) :
    R.mul (φ.fwdVal u hu1) (φ.bwdVal u hu1) =
      if h : 0 < u then
        have hlt : u - 1 + 1 < n := by omega
        R.neg (R.mul (φ.bwdVal (u - 1) hlt) (φ.fwdVal (u - 1) hlt))
      else R.zero := by
  have hrel := hp1 ⟨u, by omega⟩
  unfold preprojElem at hrel
  dsimp only at hrel
  rw [dif_pos hu1] at hrel
  rcases Decidable.em (0 < u) with h | h
  · rw [dif_pos h] at hrel ⊢
    exact neg_eq_of_add_eq_zero R hrel
  · rw [dif_neg h] at hrel ⊢
    rw [R.add_zero] at hrel
    exact hrel

/-- Every path of length d in A_n = kQ_n/<p> reduces to 0 or plus-or-minus an up-then-down path. -/
private theorem p1_canonical_upDown {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    (hp1 : SatisfiesP1 φ) :
    ∀ (d : Nat) (u v : Fin n) (w : List (ArrowAn n)),
      w.length = d → IsValidPath u v w →
      evalPath φ u w = R.zero ∨
      ∃ (up dn : Nat) (hpeak : u.val + up < n) (hdn : dn ≤ u.val + up) (s : Bool),
        up + dn = d ∧ u.val + up - dn = v.val ∧
        evalPath φ u w =
          signApply R s (evalPath φ u (upPath n u.val up hpeak ++ dnPath n (u.val + up) dn hpeak hdn)) := by
  intro d
  induction d with
  | zero =>
    intro u v w hlen hval
    cases w with
    | nil =>
      cases hval
      right
      refine ⟨0, 0, u.isLt, Nat.zero_le _, true, rfl, by simp, rfl⟩
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro u v w hlen hval
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      have hlen_rest : rest.length = d := by simp at hlen; exact hlen
      cases a with
      | fwd i hi =>
        rcases u with ⟨u_val, hu_lt⟩
        have hi_eq : u_val = i := (congrArg Fin.val hval.1).symm
        subst u_val
        dsimp only
        rcases ih ⟨i + 1, hi⟩ v rest hlen_rest hval.2 with hzero | ⟨up, dn, hpeak, hdn, s, hsum, hend, heval⟩
        all_goals try dsimp only at hpeak hdn hend
        · left
          simp only [evalPath, ArrowAn.tgt]
          rw [hzero, mul_zero]
        · right
          refine ⟨up + 1, dn, by omega, by omega, s, by omega, by omega, ?_⟩
          simp only [evalPath, ArrowAn.tgt] at heval ⊢
          rw [heval, signApply_mul_left]
          congr 1
          have hpath : upPath n i (up + 1) (by omega) ++ dnPath n (i + (up + 1)) dn (by omega) (by omega) =
              ArrowAn.fwd i hi :: (upPath n (i + 1) up hpeak ++ dnPath n (i + 1 + up) dn hpeak hdn) := by
            simp only [upPath, List.cons_append]
            congr 2
            exact dnPath_congr n (i + (up + 1)) (i + 1 + up) dn (by omega) hpeak (by omega) hdn (by omega)
          rw [hpath]
          rfl
      | bwd i hi =>
        have hu_lt : u.val < n := u.isLt
        have hi_eq : i + 1 = u.val := congrArg Fin.val hval.1
        have hu0 : 0 < u.val := by omega
        have hi_sub : i = u.val - 1 := by omega
        rcases ih ⟨i, Nat.lt_of_succ_lt hi⟩ v rest hlen_rest hval.2 with hzero | ⟨up, dn, hpeak, hdn, s, hsum, hend, heval⟩
        all_goals try dsimp only at hpeak hdn hend
        · left
          simp only [evalPath, ArrowAn.tgt]
          rw [hzero, mul_zero]
        · cases up with
          | zero =>
            right
            refine ⟨0, dn + 1, u.isLt, by omega, s, by omega, by omega, ?_⟩
            simp only [evalPath, ArrowAn.tgt] at heval ⊢
            rw [heval, signApply_mul_left]
            congr 1
            have hpath : upPath n u.val 0 u.isLt ++ dnPath n (u.val + 0) (dn + 1) u.isLt (by omega) =
                ArrowAn.bwd i hi :: (upPath n i 0 hpeak ++ dnPath n (i + 0) dn hpeak hdn) := by
              simp only [upPath, List.nil_append, Nat.add_zero]
              show ArrowAn.bwd (u.val - 1) _ :: dnPath n (u.val - 1) dn _ _ =
                ArrowAn.bwd i hi :: dnPath n i dn hpeak hdn
              congr 1
              · cases hi_sub; rfl
              · exact dnPath_congr n (u.val - 1) i dn (by omega) hpeak (by omega) hdn hi_sub.symm
            rw [hpath]
            rfl
          | succ up' =>
            -- w = bwd i :: (fwd i :: rest')
            let rest' := upPath n (i + 1) up' (by omega) ++ dnPath n (i + (up' + 1)) dn hpeak hdn
            have hrest_eq : upPath n i (up' + 1) hpeak ++ dnPath n (i + (up' + 1)) dn hpeak hdn =
                ArrowAn.fwd i hi :: rest' := rfl
            have heval_w : evalPath φ u (ArrowAn.bwd i hi :: rest) =
                signApply R s (R.mul (R.mul (φ.bwdVal i hi) (φ.fwdVal i hi))
                  (evalPath φ ⟨i + 1, hi⟩ rest')) := by
              simp only [evalPath, evalArrow, ArrowAn.tgt]
              rw [heval, hrest_eq]
              simp only [evalPath, evalArrow, ArrowAn.tgt]
              rw [signApply_mul_left, R.mul_assoc]
            have hbf := p1_bwd_fwd_eq φ hp1 u.val u.isLt hu0
            have hbf' : R.mul (φ.bwdVal i hi) (φ.fwdVal i hi) =
                if h : u.val + 1 < n then R.neg (R.mul (φ.fwdVal u.val h) (φ.bwdVal u.val h)) else R.zero := by
              cases hi_sub
              exact hbf
            rcases Decidable.em (u.val + 1 < n) with hu1 | hu1
            · rw [dif_pos hu1] at hbf'
              have hlen_rest' : (ArrowAn.bwd u.val hu1 :: rest').length = d := by
                have hlen_up : ∀ (a k : Nat) (hk : a + k < n), (upPath n a k hk).length = k := by
                  intro a k; induction k generalizing a with
                  | zero => intro _; rfl
                  | succ k ihk => intro hk; simp [upPath, ihk]
                have hlen_dn : ∀ (a k : Nat) (ha : a < n) (hk : k ≤ a), (dnPath n a k ha hk).length = k := by
                  intro a k; induction k generalizing a with
                  | zero => intro _ _; rfl
                  | succ k ihk => intro ha hk; simp [dnPath, ihk]
                simp only [rest', List.length_cons, List.length_append, hlen_up, hlen_dn]
                omega
              have hval_rest' : IsValidPath ⟨u.val + 1, hu1⟩ v (ArrowAn.bwd u.val hu1 :: rest') := by
                refine ⟨rfl, ?_⟩
                have hv_up := upPath_valid n (i + 1) up' (by omega)
                have hv_dn := dnPath_valid n (i + (up' + 1)) dn hpeak hdn
                have hfin1 : (⟨i + 1, by omega⟩ : Fin n) = ⟨u.val, u.isLt⟩ := Fin.ext (by dsimp; exact hi_eq)
                have hfin2 : (⟨i + 1 + up', by omega⟩ : Fin n) = ⟨i + (up' + 1), hpeak⟩ := Fin.ext (by dsimp; omega)
                have hfin3 : (⟨i + (up' + 1) - dn, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; exact hend)
                rw [hfin1, hfin2] at hv_up
                rw [hfin3] at hv_dn
                exact isValidPath_append hv_up hv_dn
              rcases ih ⟨u.val + 1, hu1⟩ v (ArrowAn.bwd u.val hu1 :: rest') hlen_rest' hval_rest' with
                  hzero2 | ⟨up2, dn2, hpeak2, hdn2, s2, hsum2, hend2, heval2⟩
              all_goals try dsimp only at hpeak2 hdn2 hend2
              · left
                rw [heval_w, hbf', neg_mul, R.mul_assoc]
                have heval_bwd : R.mul (φ.bwdVal u.val hu1) (evalPath φ ⟨i + 1, hi⟩ rest') =
                    evalPath φ ⟨u.val + 1, hu1⟩ (ArrowAn.bwd u.val hu1 :: rest') := by
                  simp only [evalPath, evalArrow, ArrowAn.tgt]
                  congr 1
                  congr 1
                  exact Fin.ext (by dsimp; exact hi_eq)
                rw [heval_bwd, hzero2, mul_zero, neg_zero]
                cases s <;> simp [signApply, neg_zero]
              · right
                refine ⟨up2 + 1, dn2, by omega, by omega, !(xor s (!s2)), by omega, by omega, ?_⟩
                rw [heval_w, hbf', neg_mul, R.mul_assoc]
                have heval_bwd : R.mul (φ.bwdVal u.val hu1) (evalPath φ ⟨i + 1, hi⟩ rest') =
                    evalPath φ ⟨u.val + 1, hu1⟩ (ArrowAn.bwd u.val hu1 :: rest') := by
                  simp only [evalPath, evalArrow, ArrowAn.tgt]
                  congr 1
                  congr 1
                  exact Fin.ext (by dsimp; exact hi_eq)
                rw [heval_bwd, heval2, signApply_mul_left, signApply_neg]
                have hsign : signApply R s (signApply R (!s2) (R.mul (φ.fwdVal u.val hu1)
                    (evalPath φ ⟨u.val + 1, hu1⟩
                      (upPath n (u.val + 1) up2 hpeak2 ++ dnPath n (u.val + 1 + up2) dn2 hpeak2 hdn2)))) =
                    signApply R (!(xor s (!s2))) (R.mul (φ.fwdVal u.val hu1)
                    (evalPath φ ⟨u.val + 1, hu1⟩
                      (upPath n (u.val + 1) up2 hpeak2 ++ dnPath n (u.val + 1 + up2) dn2 hpeak2 hdn2))) := by
                  cases s <;> cases s2 <;> simp [signApply, neg_neg]
                rw [hsign]
                congr 1
                have hpath : upPath n u.val (up2 + 1) (by omega) ++
                    dnPath n (u.val + (up2 + 1)) dn2 (by omega) (by omega) =
                    ArrowAn.fwd u.val hu1 ::
                      (upPath n (u.val + 1) up2 hpeak2 ++ dnPath n (u.val + 1 + up2) dn2 hpeak2 hdn2) := by
                  simp only [upPath, List.cons_append]
                  congr 2
                  exact dnPath_congr n (u.val + (up2 + 1)) (u.val + 1 + up2) dn2 (by omega) hpeak2 (by omega) hdn2 (by omega)
                rw [hpath]
                rfl
            · left
              rw [dif_neg hu1] at hbf'
              rw [heval_w, hbf', zero_mul]
              cases s <;> simp [signApply, neg_zero]

/-- Dual canonical form: every path of length d in A_n = kQ_n/<p> reduces to 0 or plus-or-minus a down-then-up path. -/
private theorem p1_canonical_dnUp {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R)
    (hp1 : SatisfiesP1 φ) :
    ∀ (d : Nat) (u v : Fin n) (w : List (ArrowAn n)),
      w.length = d → IsValidPath u v w →
      evalPath φ u w = R.zero ∨
      ∃ (dn up : Nat) (hdn : dn ≤ u.val) (hup : u.val - dn + up < n) (s : Bool),
        dn + up = d ∧ u.val - dn + up = v.val ∧
        evalPath φ u w =
          signApply R s (evalPath φ u (dnPath n u.val dn u.isLt hdn ++ upPath n (u.val - dn) up hup)) := by
  intro d
  induction d with
  | zero =>
    intro u v w hlen hval
    cases w with
    | nil =>
      cases hval
      right
      refine ⟨0, 0, Nat.zero_le _, u.isLt, true, rfl, by simp, rfl⟩
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro u v w hlen hval
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      have hlen_rest : rest.length = d := by simp at hlen; exact hlen
      cases a with
      | bwd i hi =>
        have hu_lt : u.val < n := u.isLt
        have hi_eq : i + 1 = u.val := congrArg Fin.val hval.1
        have hi_sub : i = u.val - 1 := by omega
        rcases ih ⟨i, Nat.lt_of_succ_lt hi⟩ v rest hlen_rest hval.2 with
            hzero | ⟨dn, up, hdn, hup, s, hsum, hend, heval⟩
        all_goals try dsimp only at hdn hup hend
        · left
          simp only [evalPath, ArrowAn.tgt]
          rw [hzero, mul_zero]
        · right
          refine ⟨dn + 1, up, by omega, by omega, s, by omega, by omega, ?_⟩
          simp only [evalPath, ArrowAn.tgt] at heval ⊢
          rw [heval, signApply_mul_left]
          congr 1
          have hpath : dnPath n u.val (dn + 1) u.isLt (by omega) ++
              upPath n (u.val - (dn + 1)) up (by omega) =
              ArrowAn.bwd i hi :: (dnPath n i dn (Nat.lt_of_succ_lt hi) hdn ++ upPath n (i - dn) up hup) := by
            simp only [dnPath, List.cons_append]
            congr 1
            · cases hi_sub; rfl
            · congr 1
              · cases hi_sub; rfl
              · exact upPath_congr n (u.val - (dn + 1)) (i - dn) up (by omega) hup (by omega)
          rw [hpath]
          rfl
      | fwd i hi =>
        rcases u with ⟨u_val, hu_lt⟩
        have hi_eq : u_val = i := (congrArg Fin.val hval.1).symm
        subst u_val
        dsimp only
        rcases ih ⟨i + 1, hi⟩ v rest hlen_rest hval.2 with
            hzero | ⟨dn, up, hdn, hup, s, hsum, hend, heval⟩
        all_goals try dsimp only at hdn hup hend
        · left
          simp only [evalPath, ArrowAn.tgt]
          rw [hzero, mul_zero]
        · cases dn with
          | zero =>
            right
            refine ⟨0, up + 1, Nat.zero_le _, by omega, s, by omega, by omega, ?_⟩
            simp only [evalPath, ArrowAn.tgt] at heval ⊢
            rw [heval, signApply_mul_left]
            congr 1
          | succ dn' =>
            let rest' := dnPath n i dn' (Nat.lt_of_succ_lt hi) (by omega) ++
                upPath n (i + 1 - (dn' + 1)) up hup
            have hrest_eq : dnPath n (i + 1) (dn' + 1) hi hdn ++ upPath n (i + 1 - (dn' + 1)) up hup =
                ArrowAn.bwd i hi :: rest' := rfl
            have heval_w : evalPath φ ⟨i, hu_lt⟩ (ArrowAn.fwd i hi :: rest) =
                signApply R s (R.mul (R.mul (φ.fwdVal i hi) (φ.bwdVal i hi))
                  (evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest')) := by
              simp only [evalPath, evalArrow, ArrowAn.tgt]
              rw [heval, hrest_eq]
              simp only [evalPath, evalArrow, ArrowAn.tgt]
              rw [signApply_mul_left, R.mul_assoc]
            have hfb := p1_fwd_bwd_eq φ hp1 i hi
            rcases Decidable.em (0 < i) with hi0 | hi0
            · rw [dif_pos hi0] at hfb
              have hlt_prev : i - 1 + 1 < n := by omega
              have hlen_rest' : (ArrowAn.fwd (i - 1) hlt_prev :: rest').length = d := by
                have hlen_up : ∀ (a k : Nat) (hk : a + k < n), (upPath n a k hk).length = k := by
                  intro a k; induction k generalizing a with
                  | zero => intro _; rfl
                  | succ k ihk => intro hk; simp [upPath, ihk]
                have hlen_dn : ∀ (a k : Nat) (ha : a < n) (hk : k ≤ a), (dnPath n a k ha hk).length = k := by
                  intro a k; induction k generalizing a with
                  | zero => intro _ _; rfl
                  | succ k ihk => intro ha hk; simp [dnPath, ihk]
                simp only [rest', List.length_cons, List.length_append, hlen_up, hlen_dn]
                omega
              have hval_rest' : IsValidPath ⟨i - 1, by omega⟩ v (ArrowAn.fwd (i - 1) hlt_prev :: rest') := by
                refine ⟨rfl, ?_⟩
                have hv_dn := dnPath_valid n i dn' (Nat.lt_of_succ_lt hi) (by omega)
                have hv_up := upPath_valid n (i + 1 - (dn' + 1)) up hup
                have hfin1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) = ⟨i - 1 + 1, hlt_prev⟩ := Fin.ext (by dsimp; omega)
                have hfin2 : (⟨i - dn', by omega⟩ : Fin n) = ⟨i + 1 - (dn' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                have hfin3 : (⟨i + 1 - (dn' + 1) + up, hup⟩ : Fin n) = v := Fin.ext (by dsimp; exact hend)
                rw [hfin1, hfin2] at hv_dn
                rw [hfin3] at hv_up
                exact isValidPath_append hv_dn hv_up
              rcases ih ⟨i - 1, by omega⟩ v (ArrowAn.fwd (i - 1) hlt_prev :: rest') hlen_rest' hval_rest' with
                  hzero2 | ⟨dn2, up2, hdn2, hup2, s2, hsum2, hend2, heval2⟩
              all_goals try dsimp only at hdn2 hup2 hend2
              · left
                rw [heval_w, hfb, neg_mul, R.mul_assoc]
                have heval_fwd : R.mul (φ.fwdVal (i - 1) hlt_prev) (evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest') =
                    evalPath φ ⟨i - 1, by omega⟩ (ArrowAn.fwd (i - 1) hlt_prev :: rest') := by
                  simp only [evalPath, evalArrow, ArrowAn.tgt]
                  congr 1
                  congr 1
                  exact Fin.ext (by dsimp; omega)
                rw [heval_fwd, hzero2, mul_zero, neg_zero]
                cases s <;> simp [signApply, neg_zero]
              · right
                refine ⟨dn2 + 1, up2, by omega, by omega, !(xor s (!s2)), by omega, by omega, ?_⟩
                rw [heval_w, hfb, neg_mul, R.mul_assoc]
                have heval_fwd : R.mul (φ.fwdVal (i - 1) hlt_prev) (evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest') =
                    evalPath φ ⟨i - 1, by omega⟩ (ArrowAn.fwd (i - 1) hlt_prev :: rest') := by
                  simp only [evalPath, evalArrow, ArrowAn.tgt]
                  congr 1
                  congr 1
                  exact Fin.ext (by dsimp; omega)
                rw [heval_fwd, heval2, signApply_mul_left, signApply_neg]
                have hsign : signApply R s (signApply R (!s2) (R.mul (φ.bwdVal (i - 1) hlt_prev)
                    (evalPath φ ⟨i - 1, by omega⟩
                      (dnPath n (i - 1) dn2 (by omega) hdn2 ++ upPath n (i - 1 - dn2) up2 hup2)))) =
                    signApply R (!(xor s (!s2))) (R.mul (φ.bwdVal (i - 1) hlt_prev)
                    (evalPath φ ⟨i - 1, by omega⟩
                      (dnPath n (i - 1) dn2 (by omega) hdn2 ++ upPath n (i - 1 - dn2) up2 hup2))) := by
                  cases s <;> cases s2 <;> simp [signApply, neg_neg]
                rw [hsign]
                congr 1
                have hpath : dnPath n i (dn2 + 1) hu_lt (by omega) ++
                    upPath n (i - (dn2 + 1)) up2 (by omega) =
                    ArrowAn.bwd (i - 1) hlt_prev ::
                      (dnPath n (i - 1) dn2 (by omega) hdn2 ++ upPath n (i - 1 - dn2) up2 hup2) := by
                  simp only [dnPath, List.cons_append]
                  congr 2
                  exact upPath_congr n (i - (dn2 + 1)) (i - 1 - dn2) up2 (by omega) hup2 (by omega)
                rw [hpath]
                rfl
            · left
              rw [dif_neg hi0] at hfb
              rw [heval_w, hfb, zero_mul]
              cases s <;> simp [signApply, neg_zero]

private theorem part1_nilp :
    ∀ (n : Nat) (_hn : 1 ≤ n) (R : AssocRing) (φ : QuiverAlgHom n R),
      SatisfiesP1 φ →
      ∀ (u v : Fin n) (w : List (ArrowAn n)),
        IsValidPath u v w → n ≤ w.length → evalPath φ u w = R.zero := by
  intro n _ R φ hp1 u v w hval hlen
  rcases p1_canonical_upDown φ hp1 w.length u v w rfl hval with h0 | ⟨up1, dn1, hpeak1, hdn1, _, hsum1, hend1, _⟩
  · exact h0
  · rcases p1_canonical_dnUp φ hp1 w.length u v w rfl hval with h0 | ⟨dn2, up2, hdn2, hup2, _, hsum2, hend2, _⟩
    · exact h0
    · omega

private theorem cartanRowSum_succ (n i m : Nat) (hi : i < n) (hm : m ≤ n) :
    cartanRowSum (n + 1) i m = cartanRowSum n i m + (if i + m ≤ n then 0 else i + m - n) := by
  induction m with
  | zero =>
    simp [cartanRowSum, Nat.le_of_lt hi]
  | succ m ih =>
    simp only [cartanRowSum, ih (Nat.le_of_succ_le hm)]
    unfold cartanEntry
    split <;> split <;> omega

private theorem cartanRowSum_border (n m : Nat) (hm : m ≤ n + 1) :
    cartanRowSum (n + 1) n m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cartanRowSum, ih (Nat.le_of_succ_le hm), cartanEntry]
    omega

private theorem cartanSumAux_succ (n k : Nat) (hk : k ≤ n) :
    2 * cartanSumAux (n + 1) k = 2 * cartanSumAux n k + k * (k + 1) := by
  induction k with
  | zero => simp [cartanSumAux]
  | succ k ih =>
    simp only [cartanSumAux]
    have hih := ih (Nat.le_of_succ_le hk)
    have hrow : cartanRowSum (n + 1) k (n + 1) = cartanRowSum n k n + k + 1 := by
      simp only [cartanRowSum]
      rw [cartanRowSum_succ n k n (by omega) (Nat.le_refl n)]
      unfold cartanEntry
      split <;> omega
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

private theorem part1_cartan : ∀ n : Nat, 6 * cartanSum n = n * (n + 1) * (n + 2) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cartanSum at ih ⊢
    simp only [cartanSumAux]
    have haux := cartanSumAux_succ n n (Nat.le_refl n)
    have hbor := cartanRowSum_border n (n + 1) (Nat.le_refl (n + 1))
    rw [hbor]
    have hexp : (n + 1) * (n + 1 + 1) * (n + 1 + 2) =
        n * (n + 1) * (n + 2) + 3 * (n * (n + 1)) + 6 * (n + 1) := by
      have h1 : (n + 1) * (n + 2) * (n + 3) = (n + 1) * (n + 2) * n + (n + 1) * (n + 2) * 3 :=
        Nat.mul_add _ n 3
      have h2 : (n + 1) * (n + 2) * n = n * (n + 1) * (n + 2) := by
        rw [Nat.mul_comm, ← Nat.mul_assoc]
      have h3 : (n + 1) * (n + 2) * 3 = 3 * (n * (n + 1)) + 6 * (n + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (n + 1) n]
        omega
      rw [h1, h2, h3]; omega
    omega

/-! ## Section 4: Part 2 — Quartic quotient B_2 = kQ_2/<p^2> (J^4 = 0) -/

private theorem part2 :
    ∀ (R : AssocRing) (φ : QuiverAlgHom 2 R),
      SatisfiesP2 φ →
      ∀ (u v : Fin 2) (w : List (ArrowAn 2)),
        IsValidPath u v w → 4 ≤ w.length → evalPath φ u w = R.zero := by
  intro R φ hp2 u v w hval hlen
  -- Peel off first 4 arrows: a1 :: a2 :: a3 :: a4 :: rest
  match w with
  | a1 :: a2 :: a3 :: a4 :: rest =>
    have hsplit : a1 :: a2 :: a3 :: a4 :: rest = [a1, a2, a3, a4] ++ rest := rfl
    obtain ⟨m, hm1, hm2⟩ := isValidPath_split (p := [a1, a2, a3, a4]) (q := rest) hval
    rw [hsplit, evalPath_append φ hm1 hm2]
    suffices h4 : evalPath φ u [a1, a2, a3, a4] = R.zero by
      rw [h4, zero_mul]
    have h0 : R.mul (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide)))
        (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide))) = R.zero := by
      have h := hp2 ⟨0, by decide⟩
      unfold preprojElem at h
      simp only [Nat.lt_irrefl, ↓reduceDIte, R.add_zero] at h
      exact h
    have h1 : R.mul (R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide)))
        (R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide))) = R.zero := by
      have h := hp2 ⟨1, by decide⟩
      unfold preprojElem at h
      simp only [Nat.lt_irrefl, ↓reduceDIte, R.zero_add] at h
      exact h
    cases a1 with
    | fwd i1 hi1 =>
      have hi1' : i1 = 0 := by omega
      subst hi1'
      cases a2 with
      | fwd i2 hi2 =>
        have hsrc := congrArg Fin.val hm1.2.1
        simp [ArrowAn.src, ArrowAn.tgt] at hsrc; omega
      | bwd i2 hi2 =>
        have hi2' : i2 = 0 := by omega
        subst hi2'
        cases a3 with
        | bwd i3 hi3 =>
          have hsrc := congrArg Fin.val hm1.2.2.1
          simp [ArrowAn.src, ArrowAn.tgt] at hsrc
        | fwd i3 hi3 =>
          have hi3' : i3 = 0 := by omega
          subst hi3'
          cases a4 with
          | fwd i4 hi4 =>
            have hsrc := congrArg Fin.val hm1.2.2.2.1
            simp [ArrowAn.src, ArrowAn.tgt] at hsrc; omega
          | bwd i4 hi4 =>
            have hi4' : i4 = 0 := by omega
            subst hi4'
            simp only [evalPath, evalArrow, ArrowAn.tgt]
            rw [φ.bwd_tgt 0 (by decide)]
            simp only [R.mul_assoc] at h0 ⊢
            exact h0
    | bwd i1 hi1 =>
      have hi1' : i1 = 0 := by omega
      subst hi1'
      cases a2 with
      | bwd i2 hi2 =>
        have hsrc := congrArg Fin.val hm1.2.1
        simp [ArrowAn.src, ArrowAn.tgt] at hsrc
      | fwd i2 hi2 =>
        have hi2' : i2 = 0 := by omega
        subst hi2'
        cases a3 with
        | fwd i3 hi3 =>
          have hsrc := congrArg Fin.val hm1.2.2.1
          simp [ArrowAn.src, ArrowAn.tgt] at hsrc; omega
        | bwd i3 hi3 =>
          have hi3' : i3 = 0 := by omega
          subst hi3'
          cases a4 with
          | bwd i4 hi4 =>
            have hsrc := congrArg Fin.val hm1.2.2.2.1
            simp [ArrowAn.src, ArrowAn.tgt] at hsrc
          | fwd i4 hi4 =>
            have hi4' : i4 = 0 := by omega
            subst hi4'
            simp only [evalPath, evalArrow, ArrowAn.tgt]
            rw [φ.fwd_tgt 0 (by decide)]
            simp only [R.mul_assoc] at h1 ⊢
            exact h1
  | [] | [_] | [_, _] | [_, _, _] => simp at hlen

/-! ## Section 5: Part 3 — Pure ring identity (deg 6 = 0) and J^13 = 0 on Q_3 -/

/-- Pure associative ring identity: if x^3 = 0, z^2 = 0, and (z - x)^3 = 0,
    then every 6-fold product of x and z vanishes. -/
private theorem ring_xz_deg6_zero (R : AssocRing) (x z : R.carrier)
    (hx3 : R.mul (R.mul x x) x = R.zero)
    (hz2 : R.mul z z = R.zero)
    (hy3 : R.mul (R.mul (R.add z (R.neg x)) (R.add z (R.neg x))) (R.add z (R.neg x)) = R.zero) :
    ∀ w : List Bool, w.length = 6 → evalWord2 R x z w = R.zero := by
  -- Step 1: Derive z x z = z x^2 + x z x + x^2 z
  have hzxz : R.mul (R.mul z x) z =
      R.add (R.mul z (R.mul x x)) (R.add (R.mul x (R.mul z x)) (R.mul (R.mul x x) z)) := by
    -- Expand (z - x)^2 = -z x - x z + x^2
    have hsq : R.mul (R.add z (R.neg x)) (R.add z (R.neg x)) =
        R.add (R.neg (R.mul z x)) (R.add (R.neg (R.mul x z)) (R.mul x x)) := by
      rw [R.right_distrib, R.left_distrib, R.left_distrib, hz2, R.zero_add]
      rw [mul_neg, neg_mul, neg_mul_neg]
    rw [hsq, R.right_distrib, R.right_distrib] at hy3
    rw [R.left_distrib, R.left_distrib, R.left_distrib] at hy3
    simp only [neg_mul, mul_neg, neg_neg] at hy3
    rw [R.mul_assoc x z z, hz2, mul_zero, neg_zero, R.zero_add] at hy3
    rw [hx3, neg_zero, R.add_zero] at hy3
    -- Now hy3 is: (-(z*x*z) + (z*x)*x) + ((x*z)*x + (x*x)*z) = 0
    rw [R.mul_assoc z x x, R.mul_assoc x z x] at hy3
    rw [R.add_assoc] at hy3
    have hneg2 : R.neg (R.mul (R.mul z x) z) =
        R.neg (R.add (R.mul z (R.mul x x)) (R.add (R.mul x (R.mul z x)) (R.mul (R.mul x x) z))) :=
      neg_eq_of_add_eq_zero R hy3
    have hfinal := congrArg R.neg hneg2
    rw [neg_neg, neg_neg] at hfinal
    exact hfinal
  -- Step 2: Derive z x z x = x z x^2 + x^2 z x
  have hzxzx : R.mul (R.mul (R.mul z x) z) x =
      R.add (R.mul x (R.mul z (R.mul x x))) (R.mul (R.mul x x) (R.mul z x)) := by
    rw [hzxz, R.right_distrib, R.right_distrib]
    rw [R.mul_assoc z (R.mul x x) x, hx3, mul_zero, R.zero_add]
    rw [R.mul_assoc x (R.mul z x) x, R.mul_assoc z x x, R.mul_assoc (R.mul x x) z x]
  -- Step 3: Derive z x^2 z = -(x z x^2 + x^2 z x)
  have hzx2z : R.mul z (R.mul (R.mul x x) z) =
      R.neg (R.add (R.mul x (R.mul z (R.mul x x))) (R.mul (R.mul x x) (R.mul z x))) := by
    have h1 := congrArg (R.mul z) hzxz
    rw [← R.mul_assoc z (R.mul z x) z, ← R.mul_assoc z z x, hz2, zero_mul, zero_mul] at h1
    rw [R.left_distrib, R.left_distrib] at h1
    rw [← R.mul_assoc z z (R.mul x x), hz2, zero_mul, R.zero_add] at h1
    rw [← R.mul_assoc z x (R.mul z x), ← R.mul_assoc (R.mul z x) z x, hzxzx] at h1
    rw [R.add_comm] at h1
    exact neg_eq_of_add_eq_zero R h1.symm
  -- Step 4: Derive x^2 z x z = x^2 z x^2
  have hx2zxz : R.mul (R.mul x x) (R.mul z (R.mul x z)) =
      R.mul (R.mul x x) (R.mul z (R.mul x x)) := by
    have h1 := congrArg (R.mul (R.mul x x)) hzxz
    rw [R.left_distrib, R.left_distrib] at h1
    rw [← R.mul_assoc (R.mul x x) x (R.mul z x), hx3, zero_mul, R.zero_add] at h1
    rw [← R.mul_assoc (R.mul x x) (R.mul x x) z, ← R.mul_assoc (R.mul x x) x x, hx3, zero_mul, zero_mul, R.add_zero] at h1
    rw [R.mul_assoc z x z] at h1
    exact h1
  -- Step 5: Derive x z x^2 z = - x^2 z x^2
  have hxzx2z : R.mul x (R.mul z (R.mul (R.mul x x) z)) =
      R.neg (R.mul (R.mul x x) (R.mul z (R.mul x x))) := by
    rw [hzx2z, mul_neg, R.left_distrib]
    rw [← R.mul_assoc x x (R.mul z (R.mul x x))]
    rw [← R.mul_assoc x (R.mul x x) (R.mul z x), ← R.mul_assoc x x x, hx3, zero_mul, R.add_zero]
  -- Step 6: Derive x^2 z x^2 z = 0 and x^2 z x^2 x = 0!
  have hx2zx2x : R.mul (R.mul (R.mul x x) (R.mul z (R.mul x x))) x = R.zero := by
    rw [R.mul_assoc (R.mul x x) (R.mul z (R.mul x x)) x, R.mul_assoc z (R.mul x x) x, hx3, mul_zero, mul_zero]
  have hx2zx2z : R.mul (R.mul (R.mul x x) (R.mul z (R.mul x x))) z = R.zero := by
    rw [R.mul_assoc (R.mul x x) (R.mul z (R.mul x x)) z, R.mul_assoc z (R.mul x x) z]
    rw [hzx2z, mul_neg, R.left_distrib]
    rw [← R.mul_assoc (R.mul x x) x (R.mul z (R.mul x x)), hx3, zero_mul, R.zero_add]
    rw [← R.mul_assoc (R.mul x x) (R.mul x x) (R.mul z x), ← R.mul_assoc (R.mul x x) x x,
        hx3, zero_mul, zero_mul, neg_zero]
  -- Step 7: Show every length-5 word in {x, z} is in {0, +(x^2 z x^2), -(x^2 z x^2)}!
  -- Actually, since 2^5 = 32 is tiny, prove directly that every length-5 word is 0 or +M or -M
  -- where M = x^2 z x^2, and then multiplying by x or z gives 0!
  let M := R.mul (R.mul x x) (R.mul z (R.mul x x))
  have hM_mul : ∀ b : Bool, R.mul M (if b then z else x) = R.zero := by
    intro b; cases b with
    | false => exact hx2zx2x
    | true => exact hx2zx2z
  -- Helper: any word containing zz or xxx vanishes!
  have hdeg5 : ∀ (b1 b2 b3 b4 b5 : Bool),
      let v := R.mul (if b1 then z else x)
               (R.mul (if b2 then z else x)
               (R.mul (if b3 then z else x)
               (R.mul (if b4 then z else x) (if b5 then z else x))))
      v = R.zero ∨ v = M ∨ v = R.neg M := by
    -- Useful extra identities for the remaining non-trivial length-5 words:
    -- z x^2 z x = -M
    have hzx2zx : R.mul z (R.mul x (R.mul x (R.mul z x))) = R.neg M := by
      have h1 : R.mul z (R.mul x (R.mul x (R.mul z x))) =
          R.mul (R.mul z (R.mul (R.mul x x) z)) x := by
        simp only [R.mul_assoc]
      rw [h1, hzx2z, neg_mul, R.right_distrib]
      rw [R.mul_assoc x (R.mul z (R.mul x x)) x, R.mul_assoc z (R.mul x x) x, hx3, mul_zero, mul_zero, R.zero_add]
      rw [R.mul_assoc (R.mul x x) (R.mul z x) x, R.mul_assoc z x x]
    -- x z x z x = M
    have hxzxzx : R.mul x (R.mul z (R.mul x (R.mul z x))) = M := by
      have h1 : R.mul x (R.mul z (R.mul x (R.mul z x))) =
          R.mul x (R.mul (R.mul (R.mul z x) z) x) := by
        simp only [R.mul_assoc]
      rw [h1, hzxzx, R.left_distrib]
      rw [← R.mul_assoc x x (R.mul z (R.mul x x))]
      rw [← R.mul_assoc x (R.mul x x) (R.mul z x), ← R.mul_assoc x x x, hx3, zero_mul, R.add_zero]
    -- z x z x^2 = M
    have hzxzx2 : R.mul z (R.mul x (R.mul z (R.mul x x))) = M := by
      have h1 : R.mul z (R.mul x (R.mul z (R.mul x x))) =
          R.mul (R.mul (R.mul z x) z) (R.mul x x) := by
        simp only [R.mul_assoc]
      rw [h1, hzxz, R.right_distrib, R.right_distrib]
      rw [R.mul_assoc z (R.mul x x) (R.mul x x), ← R.mul_assoc (R.mul x x) x x, hx3, zero_mul, mul_zero, R.zero_add]
      rw [R.mul_assoc x (R.mul z x) (R.mul x x), R.mul_assoc z x (R.mul x x), ← R.mul_assoc x x x, hx3, mul_zero, mul_zero, R.zero_add]
      rw [R.mul_assoc (R.mul x x) z (R.mul x x)]
    -- z x z x z = 0
    have hzxzxz : R.mul z (R.mul x (R.mul z (R.mul x z))) = R.zero := by
      have h1 : R.mul z (R.mul x (R.mul z (R.mul x z))) =
          R.mul (R.mul (R.mul (R.mul z x) z) x) z := by
        rw [R.mul_assoc, R.mul_assoc, R.mul_assoc]
      rw [h1, hzxzx, R.right_distrib]
      rw [R.mul_assoc x (R.mul z (R.mul x x)) z, R.mul_assoc z (R.mul x x) z, hxzx2z]
      rw [R.mul_assoc (R.mul x x) (R.mul z x) z, R.mul_assoc z x z, hx2zxz]
      exact R.add_left_neg M
    intro b1 b2 b3 b4 b5
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · -- x x x x x
      left; rw [← R.mul_assoc x x, ← R.mul_assoc (R.mul x x) x, hx3, zero_mul]
    · -- x x x x z
      left; rw [← R.mul_assoc x x, ← R.mul_assoc (R.mul x x) x, hx3, zero_mul]
    · -- x x x z x
      left; rw [← R.mul_assoc x x, ← R.mul_assoc (R.mul x x) x, hx3, zero_mul]
    · -- x x x z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- x x z x x = M
      right; left; rw [← R.mul_assoc x x]
    · -- x x z x z = M
      right; left; rw [← R.mul_assoc x x]; exact hx2zxz
    · -- x x z z x
      left; rw [← R.mul_assoc z z x, hz2, zero_mul, mul_zero, mul_zero]
    · -- x x z z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- x z x x x
      left; rw [← R.mul_assoc x x x, hx3, mul_zero, mul_zero]
    · -- x z x x z = -M
      right; right; rw [← R.mul_assoc x x z]; exact hxzx2z
    · -- x z x z x = M
      right; left; exact hxzxzx
    · -- x z x z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- x z z x x
      left; rw [← R.mul_assoc z z, hz2, zero_mul, mul_zero]
    · -- x z z x z
      left; rw [← R.mul_assoc z z, hz2, zero_mul, mul_zero]
    · -- x z z z x
      left; rw [← R.mul_assoc z z, hz2, zero_mul, mul_zero]
    · -- x z z z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- z x x x x
      left; rw [← R.mul_assoc x x, ← R.mul_assoc (R.mul x x) x, hx3, zero_mul, mul_zero]
    · -- z x x x z
      left; rw [← R.mul_assoc x x, ← R.mul_assoc (R.mul x x) x, hx3, zero_mul, mul_zero]
    · -- z x x z x = -M
      right; right; exact hzx2zx
    · -- z x x z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- z x z x x = M
      right; left; exact hzxzx2
    · -- z x z x z = 0
      left; exact hzxzxz
    · -- z x z z x
      left; rw [← R.mul_assoc z z x, hz2, zero_mul, mul_zero, mul_zero]
    · -- z x z z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- z z x x x
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z x x z
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z x z x
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z x z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
    · -- z z z x x
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z z x z
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z z z x
      left; rw [← R.mul_assoc z z, hz2, zero_mul]
    · -- z z z z z
      left; rw [hz2, mul_zero, mul_zero, mul_zero]
  -- Step 8: Every length-6 word is (length-5 word) * (x or z) = 0!
  intro w hlen
  match w with
  | [b1, b2, b3, b4, b5, b6] =>
    have hEval : evalWord2 R x z [b1, b2, b3, b4, b5, b6] =
        R.mul (R.mul (if b1 then z else x)
               (R.mul (if b2 then z else x)
               (R.mul (if b3 then z else x)
               (R.mul (if b4 then z else x) (if b5 then z else x)))))
              (if b6 then z else x) := by
      have h1 : ∀ (a : Bool) (r : List Bool), evalWord2 R x z (a :: r) =
          R.mul (if a then z else x) (evalWord2 R x z r) := by
        intro a r; cases a <;> rfl
      rw [h1, h1, h1, h1, h1, h1]
      simp only [evalWord2, R.mul_one, R.mul_assoc]
    rw [hEval]
    rcases hdeg5 b1 b2 b3 b4 b5 with h0 | hpos | hneg
    · rw [h0, zero_mul]
    · rw [hpos, hM_mul]
    · rw [hneg, neg_mul, hM_mul, neg_zero]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

private theorem evalWord2_sub_zero (R : AssocRing) (x z : R.carrier)
    (k : Nat) (hk : ∀ u : List Bool, u.length = k → evalWord2 R x z u = R.zero) :
    ∀ (pre w : List Bool), pre.length + w.length = k →
      R.mul (evalWord2 R x z pre) (evalWord2 R x (R.add z (R.neg x)) w) = R.zero := by
  intro pre w
  induction w generalizing pre with
  | nil =>
    intro hlen
    simp only [evalWord2, R.mul_one]
    exact hk pre (by simp at hlen; exact hlen)
  | cons b rest ih =>
    intro hlen
    have hpre_mul : ∀ (p : List Bool) (c : Bool),
        R.mul (evalWord2 R x z p) (if c then z else x) = evalWord2 R x z (p ++ [c]) := by
      intro p c
      induction p with
      | nil =>
        cases c <;> simp [evalWord2, R.one_mul, R.mul_one]
      | cons a ps ihp =>
        cases a <;> simp only [List.cons_append, evalWord2, R.mul_assoc, ihp]
    cases b with
    | false =>
      simp only [evalWord2]
      rw [← R.mul_assoc]
      have hm := hpre_mul pre false
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      rw [hm]
      exact ih (pre ++ [false]) (by simp at hlen ⊢; omega)
    | true =>
      simp only [evalWord2]
      rw [← R.mul_assoc, R.left_distrib, R.right_distrib, mul_neg, neg_mul]
      have hm1 := hpre_mul pre true
      have hm0 := hpre_mul pre false
      simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm0
      rw [hm1, hm0]
      rw [ih (pre ++ [true]) (by simp at hlen ⊢; omega)]
      rw [ih (pre ++ [false]) (by simp at hlen ⊢; omega)]
      rw [neg_zero, R.add_zero]

private theorem part3_ring_identity :
    ∀ (R : AssocRing) (x y : R.carrier),
      R.mul (R.mul x x) x = R.zero →
      R.mul (R.mul y y) y = R.zero →
      R.mul (R.add x y) (R.add x y) = R.zero →
      ∀ w : List Bool, w.length = 6 → evalWord2 R x y w = R.zero := by
  intro R x y hx3 hy3 hxy2 w hlen
  let z := R.add x y
  have hy_eq : y = R.add z (R.neg x) := by
    dsimp only [z]
    rw [R.add_comm x y, R.add_assoc, add_right_neg, R.add_zero]
  rw [hy_eq] at hy3 ⊢
  have hxz := ring_xz_deg6_zero R x z hx3 hxy2 hy3
  have h := evalWord2_sub_zero R x z 6 hxz [] w (by simp [hlen])
  simp only [evalWord2, R.one_mul] at h
  exact h

private theorem q3_loop_decompose {R : AssocRing} (φ : QuiverAlgHom 3 R)
    (k : Nat) (w : List (ArrowAn 3))
    (hlen : w.length = 2 * k) (hval : IsValidPath ⟨1, by decide⟩ ⟨1, by decide⟩ w) :
    let x := R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide))
    let y := R.mul (φ.fwdVal 1 (by decide)) (φ.bwdVal 1 (by decide))
    ∃ bs : List Bool, bs.length = k ∧
      evalPath φ ⟨1, by decide⟩ w = R.mul (evalWord2 R x y bs) (φ.idem ⟨1, by decide⟩) := by
  intro x y
  induction k generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact ⟨[], rfl, by simp [evalPath, evalWord2, R.one_mul]⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    match w with
    | a1 :: a2 :: rest =>
      have hlen_r : rest.length = 2 * k := by simp at hlen; omega
      cases a1 with
      | bwd i1 hi1 =>
        have hi1' : i1 = 0 := by
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this; omega
        subst hi1'
        cases a2 with
        | bwd i2 hi2 =>
          have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this
        | fwd i2 hi2 =>
          have hi2' : i2 = 0 := by
            have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
          subst hi2'
          obtain ⟨bs, hbs_len, hbs_eq⟩ := ih rest hlen_r hval.2.2
          refine ⟨false :: bs, by simp [hbs_len], ?_⟩
          simp only [evalPath, evalArrow, ArrowAn.tgt, evalWord2]
          rw [hbs_eq, R.mul_assoc, R.mul_assoc]
      | fwd i1 hi1 =>
        have hi1' : i1 = 1 := by
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this; omega
        subst hi1'
        cases a2 with
        | fwd i2 hi2 =>
          have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
        | bwd i2 hi2 =>
          have hi2' : i2 = 1 := by
            have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
          subst hi2'
          obtain ⟨bs, hbs_len, hbs_eq⟩ := ih rest hlen_r hval.2.2
          refine ⟨true :: bs, by simp [hbs_len], ?_⟩
          simp only [evalPath, evalArrow, ArrowAn.tgt, evalWord2]
          rw [hbs_eq, R.mul_assoc, R.mul_assoc]
    | [] => simp at hlen
    | [_] => simp at hlen; omega

private theorem q3_even_from_one_ends_at_one (k : Nat) (v : Fin 3) (w : List (ArrowAn 3))
    (hlen : w.length = 2 * k) (hval : IsValidPath ⟨1, by decide⟩ v w) :
    v = ⟨1, by decide⟩ := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => exact hval.symm
    | cons _ _ => simp at hlen
  | succ k ih =>
    match w with
    | a1 :: a2 :: rest =>
      have hlen_r : rest.length = 2 * k := by simp at hlen; omega
      cases a1 with
      | bwd i1 hi1 =>
        have hi1' : i1 = 0 := by
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this; omega
        subst hi1'
        cases a2 with
        | bwd i2 hi2 =>
          have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this
        | fwd i2 hi2 =>
          have hi2' : i2 = 0 := by
            have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
          subst hi2'
          exact ih rest hlen_r hval.2.2
      | fwd i1 hi1 =>
        have hi1' : i1 = 1 := by
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this; omega
        subst hi1'
        cases a2 with
        | fwd i2 hi2 =>
          have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
        | bwd i2 hi2 =>
          have hi2' : i2 = 1 := by
            have := congrArg Fin.val hval.2.1; simp [ArrowAn.src, ArrowAn.tgt] at this; omega
          subst hi2'
          exact ih rest hlen_r hval.2.2
    | [] => simp at hlen
    | [_] => simp at hlen; omega

private theorem part3_q3_nilp :
    ∀ (R : AssocRing) (φ : QuiverAlgHom 3 R),
      SatisfiesP2 φ →
      ∀ (u v : Fin 3) (w : List (ArrowAn 3)),
        IsValidPath u v w → 13 ≤ w.length → evalPath φ u w = R.zero := by
  intro R φ hp2 u v w hval hlen
  let x := R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide))
  let y := R.mul (φ.fwdVal 1 (by decide)) (φ.bwdVal 1 (by decide))
  have hx3 : R.mul (R.mul x x) x = R.zero := by
    have hp0 : R.mul (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide)))
        (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide))) = R.zero := by
      have h := hp2 ⟨0, by decide⟩
      unfold preprojElem at h
      simp only [Nat.lt_irrefl, ↓reduceDIte, R.add_zero] at h
      exact h
    dsimp only [x]
    calc R.mul (R.mul (R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide))) (R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide))))
               (R.mul (φ.bwdVal 0 (by decide)) (φ.fwdVal 0 (by decide)))
        = R.mul (φ.bwdVal 0 (by decide))
            (R.mul (R.mul (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide)))
                          (R.mul (φ.fwdVal 0 (by decide)) (φ.bwdVal 0 (by decide))))
                   (φ.fwdVal 0 (by decide))) := by simp only [R.mul_assoc]
      _ = R.zero := by rw [hp0, zero_mul, mul_zero]
  have hy3 : R.mul (R.mul y y) y = R.zero := by
    have hp2v : R.mul (R.mul (φ.bwdVal 1 (by decide)) (φ.fwdVal 1 (by decide)))
        (R.mul (φ.bwdVal 1 (by decide)) (φ.fwdVal 1 (by decide))) = R.zero := by
      have h := hp2 ⟨2, by decide⟩
      unfold preprojElem at h
      simp only [Nat.lt_irrefl, ↓reduceDIte, R.zero_add] at h
      exact h
    dsimp only [y]
    calc R.mul (R.mul (R.mul (φ.fwdVal 1 (by decide)) (φ.bwdVal 1 (by decide))) (R.mul (φ.fwdVal 1 (by decide)) (φ.bwdVal 1 (by decide))))
               (R.mul (φ.fwdVal 1 (by decide)) (φ.bwdVal 1 (by decide)))
        = R.mul (φ.fwdVal 1 (by decide))
            (R.mul (R.mul (R.mul (φ.bwdVal 1 (by decide)) (φ.fwdVal 1 (by decide)))
                          (R.mul (φ.bwdVal 1 (by decide)) (φ.fwdVal 1 (by decide))))
                   (φ.bwdVal 1 (by decide))) := by simp only [R.mul_assoc]
      _ = R.zero := by rw [hp2v, zero_mul, mul_zero]
  have hxy2 : R.mul (R.add x y) (R.add x y) = R.zero := by
    have h := hp2 ⟨1, by decide⟩
    unfold preprojElem at h
    dsimp only at h
    rw [R.add_comm] at h
    exact h
  -- Any path of length >= 12 starting at vertex 1 vanishes!
  have hfrom1 : ∀ (v' : Fin 3) (p : List (ArrowAn 3)),
      IsValidPath ⟨1, by decide⟩ v' p → 12 ≤ p.length → evalPath φ ⟨1, by decide⟩ p = R.zero := by
    intro v' p hp hplen
    have hsplit : p = p.take 12 ++ p.drop 12 := (List.take_append_drop 12 p).symm
    rw [hsplit] at hp ⊢
    obtain ⟨m, hm1, hm2⟩ := isValidPath_split hp
    rw [evalPath_append φ hm1 hm2]
    have htake_len : (p.take 12).length = 12 := by
      rw [List.length_take]; omega
    have hm_eq : m = ⟨1, by decide⟩ := q3_even_from_one_ends_at_one 6 m (p.take 12) htake_len hm1
    subst hm_eq
    obtain ⟨bs, hbs_len, hbs_eq⟩ := q3_loop_decompose φ 6 (p.take 12) htake_len hm1
    rw [hbs_eq, part3_ring_identity R x y hx3 hy3 hxy2 bs hbs_len, zero_mul, zero_mul]
  -- Now split on u : Fin 3
  rcases u with ⟨u, hu⟩
  have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · cases w with
    | nil => simp at hlen
    | cons a rest =>
      have htgt : a.tgt = ⟨1, by decide⟩ := by
        cases a with
        | fwd i hi =>
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this
          apply Fin.ext; simp [ArrowAn.tgt]; omega
        | bwd i hi =>
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this
      simp only [evalPath]
      have hrest := hval.2
      rw [htgt] at hrest ⊢
      rw [hfrom1 v rest hrest (by simp at hlen; omega), mul_zero]
  · exact hfrom1 v w hval (by omega)
  · cases w with
    | nil => simp at hlen
    | cons a rest =>
      have htgt : a.tgt = ⟨1, by decide⟩ := by
        cases a with
        | fwd i hi =>
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this; omega
        | bwd i hi =>
          have := congrArg Fin.val hval.1; simp [ArrowAn.src] at this
          apply Fin.ext; simp [ArrowAn.tgt]; omega
      simp only [evalPath]
      have hrest := hval.2
      rw [htgt] at hrest ⊢
      rw [hfrom1 v rest hrest (by simp at hlen; omega), mul_zero]

/-! ## Section 6: 6x6 Matrix Ring over ANY AssocRing R (pure constructive) -/

private def fin6Sum (R : AssocRing) (f : Fin 6 → R.carrier) : R.carrier :=
  R.add (R.add (R.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
               (R.add (f ⟨2, by decide⟩) (f ⟨3, by decide⟩)))
        (R.add (f ⟨4, by decide⟩) (f ⟨5, by decide⟩))

private theorem fin6Sum_add (R : AssocRing) (f g : Fin 6 → R.carrier) :
    fin6Sum R (fun k => R.add (f k) (g k)) = R.add (fin6Sum R f) (fin6Sum R g) := by
  unfold fin6Sum
  rw [add_swap4 R (f ⟨0, _⟩) (g ⟨0, _⟩) (f ⟨1, _⟩) (g ⟨1, _⟩)]
  rw [add_swap4 R (f ⟨2, _⟩) (g ⟨2, _⟩) (f ⟨3, _⟩) (g ⟨3, _⟩)]
  rw [add_swap4 R (f ⟨4, _⟩) (g ⟨4, _⟩) (f ⟨5, _⟩) (g ⟨5, _⟩)]
  rw [add_swap4 R (R.add (f ⟨0, _⟩) (f ⟨1, _⟩)) (R.add (g ⟨0, _⟩) (g ⟨1, _⟩))
                  (R.add (f ⟨2, _⟩) (f ⟨3, _⟩)) (R.add (g ⟨2, _⟩) (g ⟨3, _⟩))]
  rw [add_swap4 R _ _ (R.add (f ⟨4, _⟩) (f ⟨5, _⟩)) (R.add (g ⟨4, _⟩) (g ⟨5, _⟩))]

private theorem fin6Sum_mul_left (R : AssocRing) (a : R.carrier) (f : Fin 6 → R.carrier) :
    R.mul a (fin6Sum R f) = fin6Sum R (fun k => R.mul a (f k)) := by
  unfold fin6Sum
  simp only [R.left_distrib]

private theorem fin6Sum_mul_right (R : AssocRing) (f : Fin 6 → R.carrier) (a : R.carrier) :
    R.mul (fin6Sum R f) a = fin6Sum R (fun k => R.mul (f k) a) := by
  unfold fin6Sum
  simp only [R.right_distrib]

private theorem fin6Sum_comm (R : AssocRing) (f : Fin 6 → Fin 6 → R.carrier) :
    fin6Sum R (fun i => fin6Sum R (fun j => f i j)) =
      fin6Sum R (fun j => fin6Sum R (fun i => f i j)) := by
  show R.add (R.add (R.add (fin6Sum R (fun j => f ⟨0, by decide⟩ j)) (fin6Sum R (fun j => f ⟨1, by decide⟩ j)))
                    (R.add (fin6Sum R (fun j => f ⟨2, by decide⟩ j)) (fin6Sum R (fun j => f ⟨3, by decide⟩ j))))
             (R.add (fin6Sum R (fun j => f ⟨4, by decide⟩ j)) (fin6Sum R (fun j => f ⟨5, by decide⟩ j))) = _
  rw [← fin6Sum_add, ← fin6Sum_add, ← fin6Sum_add, ← fin6Sum_add, ← fin6Sum_add]
  rfl

private theorem fin6Sum_single (R : AssocRing) (i : Fin 6) (f : Fin 6 → R.carrier)
    (h : ∀ j : Fin 6, j ≠ i → f j = R.zero) :
    fin6Sum R f = f i := by
  unfold fin6Sum
  rcases i with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h ⟨1, by decide⟩ (fun h => by injection h; omega), h ⟨2, by decide⟩ (fun h => by injection h; omega),
        h ⟨3, by decide⟩ (fun h => by injection h; omega), h ⟨4, by decide⟩ (fun h => by injection h; omega), h ⟨5, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero]
  · rw [h ⟨0, by decide⟩ (fun h => by injection h; omega), h ⟨2, by decide⟩ (fun h => by injection h; omega),
        h ⟨3, by decide⟩ (fun h => by injection h; omega), h ⟨4, by decide⟩ (fun h => by injection h; omega), h ⟨5, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero, R.zero_add]
  · rw [h ⟨0, by decide⟩ (fun h => by injection h; omega), h ⟨1, by decide⟩ (fun h => by injection h; omega),
        h ⟨3, by decide⟩ (fun h => by injection h; omega), h ⟨4, by decide⟩ (fun h => by injection h; omega), h ⟨5, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero, R.zero_add]
  · rw [h ⟨0, by decide⟩ (fun h => by injection h; omega), h ⟨1, by decide⟩ (fun h => by injection h; omega),
        h ⟨2, by decide⟩ (fun h => by injection h; omega), h ⟨4, by decide⟩ (fun h => by injection h; omega), h ⟨5, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero, R.zero_add]
  · rw [h ⟨0, by decide⟩ (fun h => by injection h; omega), h ⟨1, by decide⟩ (fun h => by injection h; omega),
        h ⟨2, by decide⟩ (fun h => by injection h; omega), h ⟨3, by decide⟩ (fun h => by injection h; omega), h ⟨5, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero, R.zero_add]
  · rw [h ⟨0, by decide⟩ (fun h => by injection h; omega), h ⟨1, by decide⟩ (fun h => by injection h; omega),
        h ⟨2, by decide⟩ (fun h => by injection h; omega), h ⟨3, by decide⟩ (fun h => by injection h; omega), h ⟨4, by decide⟩ (fun h => by injection h; omega)]
    simp only [R.add_zero, R.zero_add]

private def mat6Ring (R : AssocRing) : AssocRing where
  carrier := Fin 6 → Fin 6 → R.carrier
  zero := fun _ _ => R.zero
  one := fun i j => if i = j then R.one else R.zero
  add := fun A B i j => R.add (A i j) (B i j)
  neg := fun A i j => R.neg (A i j)
  mul := fun A B i j => fin6Sum R (fun k => R.mul (A i k) (B k j))
  add_assoc := fun A B C => funext fun i => funext fun j => R.add_assoc (A i j) (B i j) (C i j)
  zero_add := fun A => funext fun i => funext fun j => R.zero_add (A i j)
  add_zero := fun A => funext fun i => funext fun j => R.add_zero (A i j)
  add_comm := fun A B => funext fun i => funext fun j => R.add_comm (A i j) (B i j)
  add_left_neg := fun A => funext fun i => funext fun j => R.add_left_neg (A i j)
  mul_assoc := fun A B C => by
    funext i j
    have h1 : fin6Sum R (fun l => R.mul (fin6Sum R (fun k => R.mul (A i k) (B k l))) (C l j)) =
        fin6Sum R (fun l => fin6Sum R (fun k => R.mul (R.mul (A i k) (B k l)) (C l j))) := by
      congr 1; funext l; exact fin6Sum_mul_right R _ (C l j)
    have h2 : fin6Sum R (fun k => R.mul (A i k) (fin6Sum R (fun l => R.mul (B k l) (C l j)))) =
        fin6Sum R (fun k => fin6Sum R (fun l => R.mul (R.mul (A i k) (B k l)) (C l j))) := by
      congr 1; funext k
      rw [fin6Sum_mul_left]
      congr 1; funext l; exact (R.mul_assoc _ _ _).symm
    rw [h1, h2, fin6Sum_comm]
  one_mul := fun A => by
    funext i j
    have h := fin6Sum_single R i (fun k => R.mul (if i = k then R.one else R.zero) (A k j))
      (fun k hki => by rw [if_neg (Ne.symm hki), zero_mul])
    rw [h, if_pos rfl, R.one_mul]
  mul_one := fun A => by
    funext i j
    have h := fin6Sum_single R j (fun k => R.mul (A i k) (if k = j then R.one else R.zero))
      (fun k hkj => by rw [if_neg hkj, mul_zero])
    rw [h, if_pos rfl, R.mul_one]
  left_distrib := fun A B C => by
    funext i j
    have h : (fun k => R.mul (A i k) (R.add (B k j) (C k j))) =
        (fun k => R.add (R.mul (A i k) (B k j)) (R.mul (A i k) (C k j))) :=
      funext fun k => R.left_distrib _ _ _
    rw [h, fin6Sum_add]
  right_distrib := fun A B C => by
    funext i j
    have h : (fun k => R.mul (R.add (A i k) (B i k)) (C k j)) =
        (fun k => R.add (R.mul (A i k) (C k j)) (R.mul (B i k) (C k j))) :=
      funext fun k => R.right_distrib _ _ _
    rw [h, fin6Sum_add]

private def scalarHom (R : AssocRing) : RingHom R (mat6Ring R) where
  toFun := fun r i j => if i = j then r else R.zero
  map_zero := funext fun i => funext fun j => by
    rcases Decidable.em (i = j) with h | h <;> simp [h, mat6Ring]
  map_one := rfl
  map_add := fun a b => funext fun i => funext fun j => by
    rcases Decidable.em (i = j) with h | h <;> simp [h, mat6Ring, R.add_zero]
  map_mul := fun a b => funext fun i => funext fun j => by
    change (if i = j then R.mul a b else R.zero) =
      fin6Sum R (fun k => R.mul (if i = k then a else R.zero) (if k = j then b else R.zero))
    rw [fin6Sum_single R i _ (fun k hki => by rw [if_neg (Ne.symm hki), zero_mul])]
    rw [if_pos rfl]
    rcases Decidable.em (i = j) with h | h
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]

/-! ## Section 7: Part 4 — Sharp Phase Transition (B_n infinite-dim for all n >= 4) -/

private def eBlock0 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 0 ∧ j.val = 0 then 1 else 0

private def eBlock1 : Fin 6 → Fin 6 → Int := fun i j =>
  if (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 2) then 1 else 0

private def eBlock2 : Fin 6 → Fin 6 → Int := fun i j =>
  if (i.val = 3 ∧ j.val = 3) ∨ (i.val = 4 ∧ j.val = 4) then 1 else 0

private def eBlock3 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 5 ∧ j.val = 5 then 1 else 0

private def mFwd0 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 0 ∧ j.val = 2 then -1 else 0

private def mBwd0 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 1 ∧ j.val = 0 then 1 else 0

private def mFwd1 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 1 ∧ j.val = 3 then -1
  else if i.val = 1 ∧ j.val = 4 then 1
  else if i.val = 2 ∧ j.val = 4 then -1
  else 0

private def mBwd1 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 3 ∧ j.val = 1 then -1
  else if i.val = 3 ∧ j.val = 2 then -1
  else if i.val = 4 ∧ j.val = 1 then -1
  else 0

private def mFwd2 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 3 ∧ j.val = 5 then 1 else 0

private def mBwd2 : Fin 6 → Fin 6 → Int := fun i j =>
  if i.val = 5 ∧ j.val = 4 then -1 else 0

private def mSwap1 : Fin 6 → Fin 6 → Int := fun i j =>
  if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 1 else 0

private def natCastR (R : AssocRing) : Nat → R.carrier
  | 0 => R.zero
  | k + 1 => R.add (natCastR R k) R.one

private def intCastR (R : AssocRing) : Int → R.carrier
  | Int.ofNat k => natCastR R k
  | Int.negSucc k => R.neg (natCastR R (k + 1))

private theorem natCastR_add (R : AssocRing) (m n : Nat) :
    natCastR R (m + n) = R.add (natCastR R m) (natCastR R n) := by
  induction n with
  | zero => simp only [Nat.add_zero, natCastR, R.add_zero]
  | succ n ih =>
    show natCastR R ((m + n) + 1) = R.add (natCastR R m) (R.add (natCastR R n) R.one)
    simp only [natCastR, ih, R.add_assoc]

private theorem intCastR_add (R : AssocRing) (a b : Int) :
    intCastR R (a + b) = R.add (intCastR R a) (intCastR R b) := by
  have hsub : ∀ m n : Nat, intCastR R ((m : Int) - (n : Int)) =
      R.add (natCastR R m) (R.neg (natCastR R n)) := by
    intro m n
    rcases Decidable.em (n ≤ m) with hle | hlt
    · have h1 : (m : Int) - (n : Int) = Int.ofNat (m - n) := by
        show (m : Int) - (n : Int) = ((m - n : Nat) : Int); omega
      rw [h1]
      show natCastR R (m - n) = R.add (natCastR R m) (R.neg (natCastR R n))
      apply add_left_cancel R (a := natCastR R n)
      rw [R.add_comm (natCastR R n) (R.add (natCastR R m) (R.neg (natCastR R n)))]
      rw [R.add_assoc, R.add_left_neg, R.add_zero]
      rw [R.add_comm, ← natCastR_add R (m - n) n]
      congr 1; omega
    · have hn : n = (n - m) + m := by omega
      have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
        rw [Int.negSucc_eq]; omega
      rw [h1]
      have h2 : n - m - 1 + 1 = n - m := by omega
      show R.neg (natCastR R (n - m - 1 + 1)) = R.add (natCastR R m) (R.neg (natCastR R n))
      rw [h2]
      apply add_left_cancel R (a := natCastR R n)
      rw [R.add_comm (natCastR R n) (R.add (natCastR R m) (R.neg (natCastR R n)))]
      rw [R.add_assoc, R.add_left_neg, R.add_zero]
      have hnm : natCastR R n = R.add (natCastR R (n - m)) (natCastR R m) := by
        rw [← natCastR_add]; congr 1
      rw [hnm, R.add_comm (natCastR R (n - m)) (natCastR R m), R.add_assoc, add_right_neg, R.add_zero]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show natCastR R (m + n) = R.add (natCastR R m) (natCastR R n)
      exact natCastR_add R m n
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        show (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int)
        rw [Int.negSucc_eq]; omega
      rw [h1]
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        show Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        rw [Int.negSucc_eq]; omega
      rw [h1, hsub n (m + 1), R.add_comm]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      show R.neg (natCastR R (m + n + 1 + 1)) = R.add (R.neg (natCastR R (m + 1))) (R.neg (natCastR R (n + 1)))
      rw [h2, natCastR_add R (m + 1) (n + 1), neg_add]

private theorem intCastR_neg (R : AssocRing) (a : Int) :
    intCastR R (-a) = R.neg (intCastR R a) := by
  apply neg_eq_of_add_eq_zero R
  rw [← intCastR_add]
  have h : -a + a = 0 := by omega
  rw [h]; rfl

private theorem intCastR_mul (R : AssocRing) (a b : Int) :
    intCastR R (a * b) = R.mul (intCastR R a) (intCastR R b) := by
  have hnat : ∀ m : Nat, ∀ y : Int,
      intCastR R (Int.ofNat m * y) = R.mul (natCastR R m) (intCastR R y) := by
    intro m y
    induction m with
    | zero =>
      have h0 : Int.ofNat 0 * y = 0 := Int.zero_mul y
      rw [h0]
      show R.zero = R.mul R.zero (intCastR R y)
      exact (zero_mul R _).symm
    | succ m ih =>
      have h1 : Int.ofNat (m + 1) * y = Int.ofNat m * y + y := by
        show ((m : Int) + 1) * y = (m : Int) * y + y
        rw [Int.add_mul, Int.one_mul]
      rw [h1, intCastR_add, ih]
      simp only [natCastR, R.right_distrib, R.one_mul]
  cases a with
  | ofNat m => exact hnat m b
  | negSucc m =>
    have h1 : Int.negSucc m * b = -(Int.ofNat (m + 1) * b) := by
      show (-(Int.ofNat (m + 1))) * b = -(Int.ofNat (m + 1) * b)
      exact Int.neg_mul _ _
    rw [h1, intCastR_neg, hnat (m + 1) b, ← neg_mul]
    rfl

/-- Lift ANY 6x6 integer matrix to mat6Ring R via the canonical ring homomorphism intCastR! -/
private def liftMat6 (R : AssocRing) (A : Fin 6 → Fin 6 → Int) : (mat6Ring R).carrier :=
  fun i j => intCastR R (A i j)

private def intMat6Mul (A B : Fin 6 → Fin 6 → Int) : Fin 6 → Fin 6 → Int :=
  fun i j =>
    ((A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j + A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j) +
     (A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j + A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j)) +
    (A i ⟨4, by decide⟩ * B ⟨4, by decide⟩ j + A i ⟨5, by decide⟩ * B ⟨5, by decide⟩ j)

private def intMat6Add (A B : Fin 6 → Fin 6 → Int) : Fin 6 → Fin 6 → Int :=
  fun i j => A i j + B i j

private theorem liftMat6_add (R : AssocRing) (A B : Fin 6 → Fin 6 → Int) :
    (mat6Ring R).add (liftMat6 R A) (liftMat6 R B) = liftMat6 R (intMat6Add A B) := by
  funext i j
  exact (intCastR_add R (A i j) (B i j)).symm

private theorem liftMat6_mul (R : AssocRing) (A B : Fin 6 → Fin 6 → Int) :
    (mat6Ring R).mul (liftMat6 R A) (liftMat6 R B) = liftMat6 R (intMat6Mul A B) := by
  funext i j
  change fin6Sum R (fun k => R.mul (intCastR R (A i k)) (intCastR R (B k j))) =
    intCastR R (intMat6Mul A B i j)
  unfold fin6Sum intMat6Mul
  simp only [← intCastR_mul, ← intCastR_add]

private def intMat6Zero : Fin 6 → Fin 6 → Int := fun _ _ => 0

private theorem liftMat6_zero (R : AssocRing) :
    liftMat6 R intMat6Zero = (mat6Ring R).zero := rfl

private theorem liftMat6_eq_of_decide (R : AssocRing) {A B : Fin 6 → Fin 6 → Int}
    (h : ∀ i j : Fin 6, A i j = B i j) : liftMat6 R A = liftMat6 R B :=
  congrArg (liftMat6 R) (funext fun i => funext fun j => h i j)

/-- Explicit (1, 2, 2, 1) block realization of kQ_n in mat6Ring R (for all n >= 4). -/
private def infRep (n : Nat) (_hn : 4 ≤ n) (R : AssocRing) : QuiverAlgHom n (mat6Ring R) where
  idem := fun v =>
    if v.val = 0 then liftMat6 R eBlock0
    else if v.val = 1 then liftMat6 R eBlock1
    else if v.val = 2 then liftMat6 R eBlock2
    else if v.val = 3 then liftMat6 R eBlock3
    else (mat6Ring R).zero
  fwdVal := fun i _ =>
    if i = 0 then liftMat6 R mFwd0
    else if i = 1 then liftMat6 R mFwd1
    else if i = 2 then liftMat6 R mFwd2
    else (mat6Ring R).zero
  bwdVal := fun i _ =>
    if i = 0 then liftMat6 R mBwd0
    else if i = 1 then liftMat6 R mBwd1
    else if i = 2 then liftMat6 R mBwd2
    else (mat6Ring R).zero
  idem_mul := fun u v => by
    have hz : ∀ A, (mat6Ring R).mul A (mat6Ring R).zero = (mat6Ring R).zero := mul_zero (mat6Ring R)
    have lz : ∀ A, (mat6Ring R).mul (mat6Ring R).zero A = (mat6Ring R).zero := zero_mul (mat6Ring R)
    rcases Decidable.em (u.val = 0) with hu0 | hu0 <;>
    rcases Decidable.em (u.val = 1) with hu1 | hu1 <;>
    rcases Decidable.em (u.val = 2) with hu2 | hu2 <;>
    rcases Decidable.em (u.val = 3) with hu3 | hu3 <;>
    rcases Decidable.em (v.val = 0) with hv0 | hv0 <;>
    rcases Decidable.em (v.val = 1) with hv1 | hv1 <;>
    rcases Decidable.em (v.val = 2) with hv2 | hv2 <;>
    rcases Decidable.em (v.val = 3) with hv3 | hv3 <;>
    try omega
    all_goals
      simp [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, hz, lz]
      first
      | done
      | (rcases Decidable.em (u = v) with huv | huv <;> simp [huv]; done)
      | (have heq : u = v := Fin.ext (by omega)
         simp [heq, liftMat6_mul]
         try (apply liftMat6_eq_of_decide; decide))
      | (have hne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
         simp [hne, liftMat6_mul, ← liftMat6_zero]
         try (apply liftMat6_eq_of_decide; decide))
  fwd_src := fun i hi => by
    rcases Decidable.em (i = 0) with h0 | h0
    · subst h0; simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · rcases Decidable.em (i = 1) with h1 | h1
      · subst h1; simp [liftMat6_mul]
        apply liftMat6_eq_of_decide; decide
      · rcases Decidable.em (i = 2) with h2 | h2
        · subst h2; simp [liftMat6_mul]
          apply liftMat6_eq_of_decide; decide
        · simp only [h0, h1, h2, ↓reduceIte, mul_zero (mat6Ring R)]
  fwd_tgt := fun i hi => by
    rcases Decidable.em (i = 0) with h0 | h0
    · subst h0; simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · rcases Decidable.em (i = 1) with h1 | h1
      · subst h1; simp [liftMat6_mul]
        apply liftMat6_eq_of_decide; decide
      · rcases Decidable.em (i = 2) with h2 | h2
        · subst h2; simp [liftMat6_mul]
          apply liftMat6_eq_of_decide; decide
        · simp only [h0, h1, h2, ↓reduceIte, zero_mul (mat6Ring R)]
  bwd_src := fun i hi => by
    rcases Decidable.em (i = 0) with h0 | h0
    · subst h0; simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · rcases Decidable.em (i = 1) with h1 | h1
      · subst h1; simp [liftMat6_mul]
        apply liftMat6_eq_of_decide; decide
      · rcases Decidable.em (i = 2) with h2 | h2
        · subst h2; simp [liftMat6_mul]
          apply liftMat6_eq_of_decide; decide
        · simp only [h0, h1, h2, ↓reduceIte, mul_zero (mat6Ring R)]
  bwd_tgt := fun i hi => by
    rcases Decidable.em (i = 0) with h0 | h0
    · subst h0; simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · rcases Decidable.em (i = 1) with h1 | h1
      · subst h1; simp [liftMat6_mul]
        apply liftMat6_eq_of_decide; decide
      · rcases Decidable.em (i = 2) with h2 | h2
        · subst h2; simp [liftMat6_mul]
          apply liftMat6_eq_of_decide; decide
        · simp only [h0, h1, h2, ↓reduceIte, zero_mul (mat6Ring R)]

private theorem infRep_satisfiesP2 (n : Nat) (hn : 4 ≤ n) (R : AssocRing) :
    SatisfiesP2 (infRep n hn R) := by
  intro v
  unfold preprojElem infRep
  dsimp only
  rcases Decidable.em (v.val = 0) with hv0 | hv0
  · rw [hv0]
    have hlt : 0 + 1 < n := by omega
    simp only [hlt, ↓reduceDIte, Nat.lt_irrefl, ↓reduceIte, (mat6Ring R).add_zero]
    rw [liftMat6_mul, liftMat6_mul, ← liftMat6_zero]
    apply liftMat6_eq_of_decide; decide
  · rcases Decidable.em (v.val = 1) with hv1 | hv1
    · rw [hv1]
      have hlt : 1 + 1 < n := by omega
      have hpos : 0 < 1 := by decide
      simp [hlt, hpos, liftMat6_mul, liftMat6_add, ← liftMat6_zero]
      apply liftMat6_eq_of_decide; decide
    · rcases Decidable.em (v.val = 2) with hv2 | hv2
      · rw [hv2]
        have hlt : 2 + 1 < n := by omega
        have hpos : 0 < 2 := by decide
        simp [hlt, hpos, liftMat6_mul, liftMat6_add, ← liftMat6_zero]
        apply liftMat6_eq_of_decide; decide
      · rcases Decidable.em (v.val = 3) with hv3 | hv3
        · rw [hv3]
          have hpos : 0 < 3 := by decide
          rcases Decidable.em (3 + 1 < n) with hlt | hlt
          · simp [hlt, hpos, liftMat6_mul, liftMat6_add, ← liftMat6_zero]
            apply liftMat6_eq_of_decide; decide
          · simp [hlt, hpos, liftMat6_mul, liftMat6_add, ← liftMat6_zero]
            apply liftMat6_eq_of_decide; decide
        · have hv4 : 4 ≤ v.val := by omega
          have hsub : v.val - 1 ≠ 0 ∧ v.val - 1 ≠ 1 ∧ v.val - 1 ≠ 2 := by omega
          have hright : (if h : v.val + 1 < n then
              (mat6Ring R).mul (if v.val = 0 then liftMat6 R mFwd0
                else if v.val = 1 then liftMat6 R mFwd1
                else if v.val = 2 then liftMat6 R mFwd2
                else (mat6Ring R).zero)
              (if v.val = 0 then liftMat6 R mBwd0
                else if v.val = 1 then liftMat6 R mBwd1
                else if v.val = 2 then liftMat6 R mBwd2
                else (mat6Ring R).zero)
              else (mat6Ring R).zero) = (mat6Ring R).zero := by
            rcases Decidable.em (v.val + 1 < n) with hlt | hlt
            · simp only [hlt, ↓reduceDIte, hv0, hv1, hv2, ↓reduceIte, zero_mul (mat6Ring R)]
            · simp only [hlt, ↓reduceDIte]
          have hleft : (if h : 0 < v.val then
              (mat6Ring R).mul (if v.val - 1 = 0 then liftMat6 R mBwd0
                else if v.val - 1 = 1 then liftMat6 R mBwd1
                else if v.val - 1 = 2 then liftMat6 R mBwd2
                else (mat6Ring R).zero)
              (if v.val - 1 = 0 then liftMat6 R mFwd0
                else if v.val - 1 = 1 then liftMat6 R mFwd1
                else if v.val - 1 = 2 then liftMat6 R mFwd2
                else (mat6Ring R).zero)
              else (mat6Ring R).zero) = (mat6Ring R).zero := by
            have hpos : 0 < v.val := by omega
            simp only [hpos, ↓reduceDIte, hsub.1, hsub.2.1, hsub.2.2, ↓reduceIte, zero_mul (mat6Ring R)]
          rw [hright, hleft, (mat6Ring R).add_zero, zero_mul (mat6Ring R)]

private theorem infRep_loop_eval (n : Nat) (hn : 4 ≤ n) (R : AssocRing) (k : Nat) :
    evalPath (infRep n hn R) ⟨1, by omega⟩ (loopAtOne n hn k) =
      if k % 2 = 0 then liftMat6 R eBlock1 else liftMat6 R mSwap1 := by
  induction k with
  | zero =>
    simp [loopAtOne, evalPath, infRep]
  | succ k ih =>
    simp only [loopAtOne, evalPath, evalArrow, ArrowAn.tgt]
    rw [ih]
    have hf1 : (infRep n hn R).fwdVal 1 (by omega) = liftMat6 R mFwd1 := rfl
    have hb1 : (infRep n hn R).bwdVal 1 (by omega) = liftMat6 R mBwd1 := rfl
    rw [hf1, hb1]
    rcases Decidable.em (k % 2 = 0) with hev | hodd
    · have hnext : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos hev, if_neg hnext, ← (mat6Ring R).mul_assoc, liftMat6_mul, liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · have hnext : (k + 1) % 2 = 0 := by omega
      rw [if_neg hodd, if_pos hnext, ← (mat6Ring R).mul_assoc, liftMat6_mul, liftMat6_mul]
      apply liftMat6_eq_of_decide; decide

private theorem loopAtOne_valid_len (n : Nat) (hn : 4 ≤ n) (k : Nat) :
    IsValidPath ⟨1, by omega⟩ ⟨1, by omega⟩ (loopAtOne n hn k) ∧
    (loopAtOne n hn k).length = 2 * k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨⟨rfl, rfl, ih.1⟩, ?_⟩
    simp only [loopAtOne, List.length_cons, ih.2]
    omega

private theorem part4 :
    ∀ (n : Nat) (hn : 4 ≤ n) (R : AssocRing),
      R.one ≠ R.zero →
      ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom n S),
        SatisfiesP2 φ ∧
        ∀ k : Nat,
          IsValidPath ⟨1, by omega⟩ ⟨1, by omega⟩ (loopAtOne n hn k) ∧
          (loopAtOne n hn k).length = 2 * k ∧
          evalPath φ ⟨1, by omega⟩ (loopAtOne n hn k) ≠ S.zero := by
  intro n hn R hne
  refine ⟨mat6Ring R, scalarHom R, infRep n hn R, infRep_satisfiesP2 n hn R, fun k => ?_⟩
  obtain ⟨hv, hl⟩ := loopAtOne_valid_len n hn k
  refine ⟨hv, hl, ?_⟩
  rw [infRep_loop_eval n hn R k]
  intro heq
  rcases Decidable.em (k % 2 = 0) with hev | hodd
  · rw [if_pos hev] at heq
    have hentry := congrArg (fun M => M ⟨1, by decide⟩ ⟨1, by decide⟩) heq
    change R.add R.zero R.one = R.zero at hentry
    rw [R.zero_add] at hentry
    exact hne hentry
  · rw [if_neg hodd] at heq
    have hentry := congrArg (fun M => M ⟨1, by decide⟩ ⟨2, by decide⟩) heq
    change R.add R.zero R.one = R.zero at hentry
    rw [R.zero_add] at hentry
    exact hne hentry

/-! ## Section 8: Part 5 — Non-degenerate positive and negative witnesses -/

private def wA3Fwd0 : Fin 6 → Fin 6 → Int := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
private def wA3Fwd1 : Fin 6 → Fin 6 → Int := fun i j => if i.val = 1 ∧ j.val = 2 then 1 else 0
private def wE0 : Fin 6 → Fin 6 → Int := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
private def wE1 : Fin 6 → Fin 6 → Int := fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
private def wE2 : Fin 6 → Fin 6 → Int := fun i j => if i.val = 2 ∧ j.val = 2 then 1 else 0

private def witnessA3 (R : AssocRing) : QuiverAlgHom 3 (mat6Ring R) where
  idem := fun v =>
    if v.val = 0 then liftMat6 R wE0
    else if v.val = 1 then liftMat6 R wE1
    else liftMat6 R wE2
  fwdVal := fun i _ => if i = 0 then liftMat6 R wA3Fwd0 else liftMat6 R wA3Fwd1
  bwdVal := fun _ _ => (mat6Ring R).zero
  idem_mul := fun u v => by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      simp [liftMat6_mul, ← liftMat6_zero]
    all_goals (apply liftMat6_eq_of_decide; decide)
  fwd_src := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [liftMat6_mul]
    all_goals (apply liftMat6_eq_of_decide; decide)
  fwd_tgt := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [liftMat6_mul]
    all_goals (apply liftMat6_eq_of_decide; decide)
  bwd_src := fun _ _ => mul_zero (mat6Ring R) _
  bwd_tgt := fun _ _ => zero_mul (mat6Ring R) _

private def witnessB3 (R : AssocRing) : QuiverAlgHom 3 (mat6Ring R) where
  idem := fun v =>
    if v.val = 0 then liftMat6 R eBlock0
    else if v.val = 1 then liftMat6 R eBlock1
    else liftMat6 R eBlock2
  fwdVal := fun i _ => if i = 0 then liftMat6 R mFwd0 else (mat6Ring R).zero
  bwdVal := fun i _ => if i = 0 then liftMat6 R mBwd0 else (mat6Ring R).zero
  idem_mul := fun u v => by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      simp [liftMat6_mul, ← liftMat6_zero]
    all_goals (apply liftMat6_eq_of_decide; decide)
  fwd_src := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · simp [mul_zero (mat6Ring R)]
  fwd_tgt := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · simp [zero_mul (mat6Ring R)]
  bwd_src := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · simp [mul_zero (mat6Ring R)]
  bwd_tgt := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [liftMat6_mul]
      apply liftMat6_eq_of_decide; decide
    · simp [zero_mul (mat6Ring R)]

private theorem part5 :
    cartanSum 3 = 10 ∧
    cartanSum 4 = 20 ∧
    (∀ R : AssocRing, R.one ≠ R.zero →
      ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom 3 S),
        SatisfiesP1 φ ∧
        evalPath φ ⟨0, by decide⟩ [ArrowAn.fwd 0 (by decide), ArrowAn.fwd 1 (by decide)] ≠ S.zero) ∧
    (∀ R : AssocRing, R.one ≠ R.zero →
      ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom 3 S),
        SatisfiesP2 φ ∧
        preprojElem φ ⟨1, by decide⟩ ≠ S.zero) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro R hne
    refine ⟨mat6Ring R, scalarHom R, witnessA3 R, ?_, ?_⟩
    · intro v
      unfold preprojElem witnessA3
      rcases v with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        simp [mul_zero (mat6Ring R), zero_mul (mat6Ring R), (mat6Ring R).add_zero]
    · intro heq
      simp [evalPath, evalArrow, ArrowAn.tgt, witnessA3, liftMat6_mul] at heq
      have hentry := congrArg (fun M => M ⟨0, by decide⟩ ⟨2, by decide⟩) heq
      change intCastR R (intMat6Mul wA3Fwd0 (intMat6Mul wA3Fwd1 wE2) ⟨0, by decide⟩ ⟨2, by decide⟩) = R.zero at hentry
      have hval : intMat6Mul wA3Fwd0 (intMat6Mul wA3Fwd1 wE2) ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by decide
      rw [hval] at hentry
      change R.add R.zero R.one = R.zero at hentry
      rw [R.zero_add] at hentry
      exact hne hentry
  · intro R hne
    refine ⟨mat6Ring R, scalarHom R, witnessB3 R, ?_, ?_⟩
    · intro v
      unfold preprojElem witnessB3
      rcases v with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [liftMat6_mul, liftMat6_add, ← liftMat6_zero]
        apply liftMat6_eq_of_decide; decide
      · simp [liftMat6_mul, liftMat6_add, ← liftMat6_zero]
        apply liftMat6_eq_of_decide; decide
      · simp [mul_zero (mat6Ring R), (mat6Ring R).add_zero]
    · intro heq
      unfold preprojElem witnessB3 at heq
      simp [mul_zero (mat6Ring R), (mat6Ring R).zero_add, liftMat6_mul] at heq
      have hentry := congrArg (fun M => M ⟨1, by decide⟩ ⟨2, by decide⟩) heq
      change intCastR R (intMat6Mul mBwd0 mFwd0 ⟨1, by decide⟩ ⟨2, by decide⟩) = R.zero at hentry
      have hval : intMat6Mul mBwd0 mFwd0 ⟨1, by decide⟩ ⟨2, by decide⟩ = -1 := by decide
      rw [hval] at hentry
      change R.neg (R.add R.zero R.one) = R.zero at hentry
      rw [R.zero_add] at hentry
      have h1 := congrArg R.neg hentry
      rw [neg_neg, neg_zero] at h1
      exact hne h1

end OMA.S_mo_354615.Proof

theorem OMA.solution : type_of% @OMA.S_mo_354615.main :=
  ⟨⟨OMA.S_mo_354615.Proof.part1_nilp, OMA.S_mo_354615.Proof.part1_cartan⟩,
   OMA.S_mo_354615.Proof.part2,
   ⟨OMA.S_mo_354615.Proof.part3_ring_identity, OMA.S_mo_354615.Proof.part3_q3_nilp⟩,
   OMA.S_mo_354615.Proof.part4,
   OMA.S_mo_354615.Proof.part5⟩
