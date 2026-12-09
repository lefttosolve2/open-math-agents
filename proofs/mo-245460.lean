import OMAStatements.S_mo_245460

namespace OMA.P_mo_245460

open OMA.S_mo_245460

section AbGroupHelpers

private theorem ab_add_right_neg (G : AbGroup) (a : G.Carrier) :
    G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_neg_unique (G : AbGroup) {a b : G.Carrier} (h : G.add a b = G.zero) :
    b = G.neg a := by
  calc b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [G.add_left_neg]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) G.zero := by rw [h]
    _ = G.neg a := G.add_zero _

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (ab_neg_unique G (G.zero_add G.zero)).symm

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a :=
  (ab_neg_unique G (G.add_left_neg a)).symm

private theorem ab_neg_add (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_neg_unique G
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
        rw [← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [ab_add_right_neg]
    _ = G.add a (G.neg a) := by rw [G.add_zero]
    _ = G.zero := ab_add_right_neg G a

private theorem ab_add_left_comm (G : AbGroup) (a b c : G.Carrier) :
    G.add a (G.add b c) = G.add b (G.add a c) := by
  rw [← G.add_assoc, G.add_comm a b, G.add_assoc]

private theorem ab_add_right_comm (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a b) c = G.add (G.add a c) b := by
  rw [G.add_assoc, G.add_comm b c, ← G.add_assoc]

private theorem ab_add_add_add_comm (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ab_add_left_comm G b c d, ← G.add_assoc]

private theorem ab_sub_zero (G : AbGroup) (a : G.Carrier) : abSub G a G.zero = a := by
  dsimp only [abSub]
  rw [ab_neg_zero, G.add_zero]

private theorem ab_zero_sub (G : AbGroup) (a : G.Carrier) : abSub G G.zero a = G.neg a := by
  dsimp only [abSub]
  exact G.zero_add _

private theorem ab_sub_self (G : AbGroup) (a : G.Carrier) : abSub G a a = G.zero :=
  ab_add_right_neg G a

private theorem ab_sub_add_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (abSub G a b) b = a := by
  dsimp only [abSub]
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

private theorem ab_add_sub_cancel (G : AbGroup) (a b : G.Carrier) :
    abSub G (G.add a b) b = a := by
  dsimp only [abSub]
  rw [G.add_assoc, ab_add_right_neg, G.add_zero]

private theorem ab_eq_sub_of_add_eq (G : AbGroup) {a b c : G.Carrier} (h : G.add a b = c) :
    a = abSub G c b := by
  rw [← h, ab_add_sub_cancel]

private theorem ab_eq_sub_of_add_eq' (G : AbGroup) {a b c : G.Carrier} (h : G.add a b = c) :
    b = abSub G c a := by
  rw [← h, G.add_comm, ab_add_sub_cancel]

private theorem ab_sub_sub_cancel_left (G : AbGroup) (a b : G.Carrier) :
    abSub G a (abSub G a b) = b := by
  dsimp only [abSub]
  rw [ab_neg_add, ab_neg_neg, ← G.add_assoc, ab_add_right_neg, G.zero_add]

private theorem ab_sub_add_sub (G : AbGroup) (a b c d : G.Carrier) :
    abSub G (G.add a c) (G.add b d) = G.add (abSub G a b) (abSub G c d) := by
  dsimp only [abSub]
  rw [ab_neg_add, ab_add_add_add_comm]

private theorem ab_map_sub {G H : AbGroup} (f : AddHom G H) (a b : G.Carrier) :
    f.toFun (abSub G a b) = abSub H (f.toFun a) (f.toFun b) := by
  dsimp only [abSub]
  rw [f.map_add, f.map_neg]

private theorem oneSubLam_zero (D : CyclicCochainData) (n : Nat) :
    oneSubLam D n (D.C n).zero = (D.C n).zero := by
  dsimp only [oneSubLam]
  rw [(D.lam n).map_zero, ab_sub_zero]

private theorem oneSubLam_add (D : CyclicCochainData) (n : Nat) (a b : (D.C n).Carrier) :
    oneSubLam D n ((D.C n).add a b) = (D.C n).add (oneSubLam D n a) (oneSubLam D n b) := by
  dsimp only [oneSubLam]
  rw [(D.lam n).map_add, ab_sub_add_sub]

private theorem oneSubLam_neg (D : CyclicCochainData) (n : Nat) (a : (D.C n).Carrier) :
    oneSubLam D n ((D.C n).neg a) = (D.C n).neg (oneSubLam D n a) := by
  dsimp only [oneSubLam, abSub]
  rw [(D.lam n).map_neg, ab_neg_add]

private theorem oneSubLam_sub (D : CyclicCochainData) (n : Nat) (a b : (D.C n).Carrier) :
    oneSubLam D n (abSub (D.C n) a b) = abSub (D.C n) (oneSubLam D n a) (oneSubLam D n b) := by
  dsimp only [abSub]
  rw [oneSubLam_add, oneSubLam_neg]

private theorem B0op_zero (D : CyclicCochainData) (n : Nat) :
    B0op D n (D.C (n + 1)).zero = (D.C n).zero := by
  dsimp only [B0op]
  rw [oneSubLam_zero, (D.s n).map_zero]

private theorem B0op_add (D : CyclicCochainData) (n : Nat) (a b : (D.C (n + 1)).Carrier) :
    B0op D n ((D.C (n + 1)).add a b) = (D.C n).add (B0op D n a) (B0op D n b) := by
  dsimp only [B0op]
  rw [oneSubLam_add, (D.s n).map_add]

private theorem Bop_zero (D : CyclicCochainData) (n : Nat) :
    Bop D n (D.C (n + 1)).zero = (D.C n).zero := by
  dsimp only [Bop]
  rw [B0op_zero, (D.norm n).map_zero]

private theorem Bop_add (D : CyclicCochainData) (n : Nat) (a b : (D.C (n + 1)).Carrier) :
    Bop D n ((D.C (n + 1)).add a b) = (D.C n).add (Bop D n a) (Bop D n b) := by
  dsimp only [Bop]
  rw [B0op_add, (D.norm n).map_add]

end AbGroupHelpers

section CyclicIdentities

private theorem oneSubLam_b (D : CyclicCochainData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubLam D (n + 1) ((D.b n).toFun x) = (D.b' n).toFun (oneSubLam D n x) :=
  D.one_sub_lam_b n x

private theorem oneSubLam_norm (D : CyclicCochainData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubLam D n ((D.norm n).toFun x) = (D.C n).zero :=
  D.one_sub_lam_norm n x

private theorem norm_oneSubLam (D : CyclicCochainData) (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun (oneSubLam D n x) = (D.C n).zero :=
  D.norm_one_sub_lam n x

private theorem totB_arg_eq (D : CyclicCochainData) {n : Nat} (x : TotB D n)
    {r1 r2 m : Nat} (hr : r1 = r2) (h1 : 2 * r1 + m = n) (h2 : 2 * r2 + m = n) :
    x r1 m h1 = x r2 m h2 := by
  subst hr; rfl

private theorem totC_arg_eq (D : CyclicCochainData) {n : Nat} (y : TotC D n)
    {p1 p2 q : Nat} (hp : p1 = p2) (h1 : p1 + q = n) (h2 : p2 + q = n) :
    y p1 q h1 = y p2 q h2 := by
  subst hp; rfl

private theorem B0op_norm (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    B0op D n ((D.norm (n + 1)).toFun x) = (D.C n).zero := by
  dsimp only [B0op, oneSubLam]
  rw [D.one_sub_lam_norm, (D.s n).map_zero]

private theorem Bop_norm (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    Bop D n ((D.norm (n + 1)).toFun x) = (D.C n).zero := by
  dsimp only [Bop]
  rw [B0op_norm, (D.norm n).map_zero]

private theorem B0op_Bop (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    B0op D n (Bop D (n + 1) x) = (D.C n).zero :=
  B0op_norm D n (B0op D (n + 1) x)

private theorem Bop_Bop (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    Bop D n (Bop D (n + 1) x) = (D.C n).zero :=
  Bop_norm D n (B0op D (n + 1) x)

private theorem Bop_b_zero (D : CyclicCochainData) (x : (D.C 0).Carrier) :
    Bop D 0 ((D.b 0).toFun x) = (D.C 0).zero := by
  dsimp only [Bop, B0op, oneSubLam]
  rw [D.one_sub_lam_b, D.s_b'_zero, D.norm_one_sub_lam]

private theorem b_Bop_add_Bop_b (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    (D.C (n + 1)).add ((D.b n).toFun (Bop D n x)) (Bop D (n + 1) ((D.b (n + 1)).toFun x)) =
      (D.C (n + 1)).zero := by
  dsimp only [Bop, B0op, oneSubLam]
  rw [← D.norm_b', D.one_sub_lam_b, ← (D.norm (n + 1)).map_add, D.b'_s_add_s_b',
    D.norm_one_sub_lam]

private theorem B0op_b_zero (D : CyclicCochainData) (x : (D.C 0).Carrier) :
    B0op D 0 ((D.b 0).toFun x) = oneSubLam D 0 x := by
  dsimp only [B0op, oneSubLam]
  rw [D.one_sub_lam_b, D.s_b'_zero]

private theorem oneSubLam_sub_b'_B0 (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    abSub (D.C (n + 1)) (oneSubLam D (n + 1) x) ((D.b' n).toFun (B0op D n x)) =
      B0op D (n + 1) ((D.b (n + 1)).toFun x) := by
  dsimp only [B0op, oneSubLam]
  rw [D.one_sub_lam_b]
  symm
  exact ab_eq_sub_of_add_eq' (D.C (n + 1)) (D.b'_s_add_s_b' n _)

private theorem norm_sub_norm_s_b'_zero (D : CyclicCochainData) (x : (D.C 0).Carrier) :
    abSub (D.C 0) ((D.norm 0).toFun x) ((D.norm 0).toFun ((D.s 0).toFun ((D.b' 0).toFun x))) =
      (D.C 0).zero := by
  rw [D.s_b'_zero, ab_sub_self]

private theorem norm_sub_norm_s_b' (D : CyclicCochainData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    abSub (D.C (n + 1)) ((D.norm (n + 1)).toFun x)
        ((D.norm (n + 1)).toFun ((D.s (n + 1)).toFun ((D.b' (n + 1)).toFun x))) =
      (D.b n).toFun ((D.norm n).toFun ((D.s n).toFun x)) := by
  rw [← D.norm_b', ← ab_map_sub (D.norm (n + 1))]
  congr 1
  symm
  exact ab_eq_sub_of_add_eq (D.C (n + 1)) (D.b'_s_add_s_b' n x)

private theorem s3_b'_zero (D : CyclicCochainData) (z : (D.C 2).Carrier) :
    (D.s 0).toFun ((D.s 1).toFun ((D.s 2).toFun ((D.b' 2).toFun z))) =
      (D.s 0).toFun ((D.s 1).toFun z) := by
  have h1 : (D.s 2).toFun ((D.b' 2).toFun z) =
      abSub (D.C 2) z ((D.b' 1).toFun ((D.s 1).toFun z)) :=
    ab_eq_sub_of_add_eq' (D.C 2) (D.b'_s_add_s_b' 1 z)
  have h2 : (D.s 1).toFun ((D.b' 1).toFun ((D.s 1).toFun z)) =
      abSub (D.C 1) ((D.s 1).toFun z) ((D.b' 0).toFun ((D.s 0).toFun ((D.s 1).toFun z))) :=
    ab_eq_sub_of_add_eq' (D.C 1) (D.b'_s_add_s_b' 0 ((D.s 1).toFun z))
  rw [h1, ab_map_sub (D.s 1), h2, ab_sub_sub_cancel_left, D.s_b'_zero]

private theorem b'_s3_add_s3_b' (D : CyclicCochainData) (m : Nat) (z : (D.C (m + 3)).Carrier) :
    (D.C (m + 1)).add
      ((D.b' m).toFun ((D.s m).toFun ((D.s (m + 1)).toFun ((D.s (m + 2)).toFun z))))
      ((D.s (m + 1)).toFun ((D.s (m + 2)).toFun ((D.s (m + 3)).toFun ((D.b' (m + 3)).toFun z)))) =
      (D.s (m + 1)).toFun ((D.s (m + 2)).toFun z) := by
  have h1 : (D.s (m + 3)).toFun ((D.b' (m + 3)).toFun z) =
      abSub (D.C (m + 3)) z ((D.b' (m + 2)).toFun ((D.s (m + 2)).toFun z)) :=
    ab_eq_sub_of_add_eq' (D.C (m + 3)) (D.b'_s_add_s_b' (m + 2) z)
  have h2 : (D.s (m + 2)).toFun ((D.b' (m + 2)).toFun ((D.s (m + 2)).toFun z)) =
      abSub (D.C (m + 2)) ((D.s (m + 2)).toFun z)
        ((D.b' (m + 1)).toFun ((D.s (m + 1)).toFun ((D.s (m + 2)).toFun z))) :=
    ab_eq_sub_of_add_eq' (D.C (m + 2)) (D.b'_s_add_s_b' (m + 1) ((D.s (m + 2)).toFun z))
  rw [h1, ab_map_sub (D.s (m + 2)), h2, ab_sub_sub_cancel_left]
  exact D.b'_s_add_s_b' m ((D.s (m + 1)).toFun ((D.s (m + 2)).toFun z))

end CyclicIdentities

section Part1_Complexes

private theorem deltaC_add (D : CyclicCochainData) (n : Nat) (y1 y2 : TotC D n) :
    deltaC D n (totCAdd D n y1 y2) = totCAdd D (n + 1) (deltaC D n y1) (deltaC D n y2) := by
  funext p q hpq
  match p, q with
  | 0, 0 => omega
  | 0, q' + 1 =>
    dsimp only [deltaC, totCAdd]
    exact (D.b q').map_add _ _
  | p' + 1, 0 =>
    dsimp only [deltaC, totCAdd]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      simp only [hp, ite_true]
      exact oneSubLam_add D 0 _ _
    | inr hp =>
      simp only [hp, ite_false]
      exact (D.norm 0).map_add _ _
  | p' + 1, q' + 1 =>
    dsimp only [deltaC, totCAdd]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      simp only [hp, ite_true]
      rw [oneSubLam_add, (D.b' q').map_add, ab_sub_add_sub]
    | inr hp =>
      simp only [hp, ite_false]
      rw [(D.norm (q' + 1)).map_add, (D.b q').map_add, ab_add_add_add_comm]

private theorem deltaC_sq (D : CyclicCochainData) (n : Nat) (y : TotC D n) :
    deltaC D (n + 1) (deltaC D n y) = totCZero D (n + 2) := by
  funext p q hpq
  match p, q with
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, q' + 2 =>
    dsimp only [deltaC, totCZero]
    exact D.b_sq q' _
  | 1, 0 => omega
  | 1, 1 =>
    dsimp only [deltaC, totCZero]
    simp only [Nat.zero_mod, ite_true]
    rw [oneSubLam_b, ab_sub_self]
  | 1, q' + 2 =>
    dsimp only [deltaC, totCZero]
    simp only [Nat.zero_mod, ite_true]
    rw [oneSubLam_b, ab_map_sub (D.b' (q' + 1)), D.b'_sq, ab_sub_zero, ab_sub_self]
  | p' + 2, 0 =>
    dsimp only [deltaC, totCZero]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      have hp1 : (p' + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      exact norm_oneSubLam D 0 _
    | inr hp =>
      have hp1 : (p' + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      exact oneSubLam_norm D 0 _
  | p' + 2, 1 =>
    dsimp only [deltaC, totCZero]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      have hp1 : (p' + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      rw [ab_map_sub (D.norm 1), norm_oneSubLam, ab_zero_sub, D.norm_b', (D.C 1).add_left_neg]
    | inr hp =>
      have hp1 : (p' + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      rw [oneSubLam_add, oneSubLam_norm, (D.C 1).zero_add, oneSubLam_b, ab_sub_self]
  | p' + 2, q' + 2 =>
    dsimp only [deltaC, totCZero]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      have hp1 : (p' + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      rw [ab_map_sub (D.norm (q' + 2)), norm_oneSubLam, ab_zero_sub, D.norm_b',
        (D.b (q' + 1)).map_add, D.b_sq, (D.C (q' + 2)).add_zero, (D.C (q' + 2)).add_left_neg]
    | inr hp =>
      have hp1 : (p' + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ite_true, ite_false]
      rw [oneSubLam_add, oneSubLam_norm, (D.C (q' + 2)).zero_add, oneSubLam_b,
        ab_map_sub (D.b' (q' + 1)), D.b'_sq, ab_sub_zero, ab_sub_self]

private theorem deltaB_add (D : CyclicCochainData) (n : Nat) (x1 x2 : TotB D n) :
    deltaB D n (totBAdd D n x1 x2) = totBAdd D (n + 1) (deltaB D n x1) (deltaB D n x2) := by
  funext r m hrm
  match r, m with
  | 0, 0 => omega
  | 0, m' + 1 =>
    dsimp only [deltaB, totBAdd]
    exact (D.b m').map_add _ _
  | r' + 1, 0 =>
    dsimp only [deltaB, totBAdd]
    exact Bop_add D 0 _ _
  | r' + 1, m' + 1 =>
    dsimp only [deltaB, totBAdd]
    rw [(D.b m').map_add, Bop_add, ab_add_add_add_comm]

private theorem deltaB_sq (D : CyclicCochainData) (n : Nat) (x : TotB D n) :
    deltaB D (n + 1) (deltaB D n x) = totBZero D (n + 2) := by
  funext r m hrm
  match r, m with
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, m' + 2 =>
    dsimp only [deltaB, totBZero]
    exact D.b_sq m' _
  | 1, 0 =>
    dsimp only [deltaB, totBZero]
    exact Bop_b_zero D _
  | 1, 1 =>
    dsimp only [deltaB, totBZero]
    exact b_Bop_add_Bop_b D 0 _
  | 1, m' + 2 =>
    dsimp only [deltaB, totBZero]
    rw [(D.b (m' + 1)).map_add, D.b_sq, (D.C (m' + 2)).zero_add]
    exact b_Bop_add_Bop_b D (m' + 1) _
  | r' + 2, 0 =>
    dsimp only [deltaB, totBZero]
    rw [Bop_add, Bop_Bop, (D.C 0).add_zero]
    exact Bop_b_zero D _
  | r' + 2, 1 =>
    dsimp only [deltaB, totBZero]
    rw [Bop_add, Bop_Bop, (D.C 1).add_zero]
    exact b_Bop_add_Bop_b D 0 _
  | r' + 2, m' + 2 =>
    dsimp only [deltaB, totBZero]
    rw [(D.b (m' + 1)).map_add, D.b_sq, (D.C (m' + 2)).zero_add,
      Bop_add, Bop_Bop, (D.C (m' + 2)).add_zero]
    exact b_Bop_add_Bop_b D (m' + 1) _

end Part1_Complexes

section Part2_ChainMaps

private theorem mapI_add (D : CyclicCochainData) (n : Nat) (x1 x2 : TotB D n) :
    mapI D n (totBAdd D n x1 x2) = totCAdd D n (mapI D n x1) (mapI D n x2) := by
  funext p q hpq
  dsimp only [mapI, totBAdd, totCAdd]
  cases Decidable.em (p % 2 = 0) with
  | inl hp =>
    simp only [hp, dite_true]
  | inr hp =>
    simp only [hp, dite_false]
    exact B0op_add D q _ _

private theorem mapI_chain (D : CyclicCochainData) (n : Nat) (x : TotB D n) :
    deltaC D n (mapI D n x) = mapI D (n + 1) (deltaB D n x) := by
  funext p q hpq
  match p, q with
  | 0, 0 => omega
  | 0, q' + 1 =>
    dsimp only [deltaC, mapI, deltaB]
    rfl
  | p' + 1, 0 =>
    dsimp only [deltaC, mapI]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      obtain ⟨r, hr⟩ : ∃ r, p' = 2 * r := ⟨p' / 2, by omega⟩
      subst hr
      have hp1 : (2 * r + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ite_true, dite_true, dite_false]
      rw [totB_arg_eq D x (by omega : 2 * r / 2 = r) _ (by omega)]
      rw [totB_arg_eq D (deltaB D n x) (by omega : (2 * r + 1) / 2 = r) _ (by omega)]
      cases r with
      | zero =>
        dsimp only [deltaB]
        exact (B0op_b_zero D _).symm
      | succ r' =>
        dsimp only [deltaB]
        rw [B0op_add, B0op_Bop, (D.C 0).add_zero]
        exact (B0op_b_zero D _).symm
    | inr hp =>
      have hp1 : (p' + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ite_false, dite_true, dite_false]
      rw [totB_arg_eq D (deltaB D n x) (by omega : (p' + 1) / 2 = p' / 2 + 1) _ (by omega)]
      dsimp only [deltaB, Bop]
  | p' + 1, q' + 1 =>
    dsimp only [deltaC, mapI]
    cases Decidable.em (p' % 2 = 0) with
    | inl hp =>
      obtain ⟨r, hr⟩ : ∃ r, p' = 2 * r := ⟨p' / 2, by omega⟩
      subst hr
      have hp1 : (2 * r + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ite_true, dite_true, dite_false]
      rw [totB_arg_eq D x (by omega : 2 * r / 2 = r) _ (by omega)]
      rw [totB_arg_eq D x (by omega : (2 * r + 1) / 2 = r) _ (by omega)]
      rw [totB_arg_eq D (deltaB D n x) (by omega : (2 * r + 1) / 2 = r) _ (by omega)]
      cases r with
      | zero =>
        dsimp only [deltaB]
        exact oneSubLam_sub_b'_B0 D q' _
      | succ r' =>
        dsimp only [deltaB]
        rw [B0op_add, B0op_Bop, (D.C (q' + 1)).add_zero]
        exact oneSubLam_sub_b'_B0 D q' _
    | inr hp =>
      have hp1 : (p' + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ite_false, dite_true, dite_false]
      rw [totB_arg_eq D x (by omega : (p' + 1) / 2 = p' / 2 + 1) _ (by omega)]
      rw [totB_arg_eq D (deltaB D n x) (by omega : (p' + 1) / 2 = p' / 2 + 1) _ (by omega)]
      dsimp only [deltaB, Bop]
      exact (D.C (q' + 1)).add_comm _ _

private theorem mapJ_add (D : CyclicCochainData) (n : Nat) (y1 y2 : TotC D n) :
    mapJ D n (totCAdd D n y1 y2) = totBAdd D n (mapJ D n y1) (mapJ D n y2) := by
  funext r m hrm
  cases r with
  | zero =>
    dsimp only [mapJ, totCAdd, totBAdd]
  | succ r' =>
    dsimp only [mapJ, totCAdd, totBAdd]
    rw [(D.s m).map_add, (D.norm m).map_add, ab_add_add_add_comm]

private theorem mapJ_chain (D : CyclicCochainData) (n : Nat) (y : TotC D n) :
    deltaB D n (mapJ D n y) = mapJ D (n + 1) (deltaC D n y) := by
  funext r m hrm
  match r, m with
  | 0, 0 => omega
  | 0, m' + 1 =>
    dsimp only [deltaB, mapJ, deltaC]
  | r' + 1, 0 =>
    dsimp only [deltaB, mapJ, deltaC]
    have hodd : (2 * r' + 1) % 2 ≠ 0 := by omega
    have heven : (2 * r') % 2 = 0 := by omega
    simp only [hodd, heven, ite_true, ite_false]
    rw [ab_map_sub (D.s 0), ab_map_sub (D.norm 0)]
    have hkill : (D.C 0).add ((D.norm 0).toFun (y (2 * r' + 1) 0 (by omega)))
        (abSub (D.C 0) ((D.norm 0).toFun ((D.s 0).toFun (oneSubLam D 1 (y (2 * r') 1 (by omega)))))
          ((D.norm 0).toFun ((D.s 0).toFun ((D.b' 0).toFun (y (2 * r' + 1) 0 (by omega)))))) =
        Bop D 0 (y (2 * r') 1 (by omega)) := by
      dsimp only [Bop, B0op, abSub]
      rw [← (D.C 0).add_assoc, (D.C 0).add_comm ((D.norm 0).toFun (y (2 * r' + 1) 0 (by omega))),
        (D.C 0).add_assoc]
      have hz : (D.C 0).add ((D.norm 0).toFun (y (2 * r' + 1) 0 (by omega)))
          ((D.C 0).neg ((D.norm 0).toFun ((D.s 0).toFun ((D.b' 0).toFun (y (2 * r' + 1) 0 (by omega)))))) =
          (D.C 0).zero := norm_sub_norm_s_b'_zero D _
      rw [hz, (D.C 0).add_zero]
    rw [hkill]
    cases r' with
    | zero =>
      dsimp only [mapJ]
    | succ r'' =>
      dsimp only [mapJ]
      rw [Bop_add, Bop_norm, (D.C 0).add_zero]
      exact congrArg (Bop D 0) (totC_arg_eq D y (by omega) _ _)
  | r' + 1, m' + 1 =>
    dsimp only [deltaB, mapJ, deltaC]
    have hodd : (2 * r' + 1) % 2 ≠ 0 := by omega
    have heven : (2 * r') % 2 = 0 := by omega
    simp only [hodd, heven, ite_true, ite_false]
    rw [(D.b m').map_add, ab_map_sub (D.s (m' + 1)), ab_map_sub (D.norm (m' + 1))]
    have hbase :
        (D.C (m' + 1)).add
          ((D.C (m' + 1)).add ((D.norm (m' + 1)).toFun (y (2 * r' + 1) (m' + 1) (by omega)))
            ((D.b m').toFun (y (2 * r' + 2) m' (by omega))))
          (abSub (D.C (m' + 1))
            ((D.norm (m' + 1)).toFun ((D.s (m' + 1)).toFun (oneSubLam D (m' + 2) (y (2 * r') (m' + 2) (by omega)))))
            ((D.norm (m' + 1)).toFun ((D.s (m' + 1)).toFun ((D.b' (m' + 1)).toFun (y (2 * r' + 1) (m' + 1) (by omega)))))) =
        (D.C (m' + 1)).add
          ((D.C (m' + 1)).add ((D.b m').toFun (y (2 * r' + 2) m' (by omega)))
            ((D.b m').toFun ((D.norm m').toFun ((D.s m').toFun (y (2 * r' + 1) (m' + 1) (by omega))))))
          (Bop D (m' + 1) (y (2 * r') (m' + 2) (by omega))) := by
      have hterm := norm_sub_norm_s_b' D m' (y (2 * r' + 1) (m' + 1) (by omega))
      dsimp only [Bop, B0op, abSub] at hterm ⊢
      rw [← hterm]
      -- Both sides are pure abelian group rearrangements of 4 terms:
      -- a = N y_{2r'+1, m'+1}, b = b y_{2r'+2, m'}, c = B y_{2r', m'+2}, d = - N s b' y_{2r'+1, m'+1}
      let a := (D.norm (m' + 1)).toFun (y (2 * r' + 1) (m' + 1) (by omega))
      let b0 := (D.b m').toFun (y (2 * r' + 2) m' (by omega))
      let c := (D.norm (m' + 1)).toFun ((D.s (m' + 1)).toFun (oneSubLam D (m' + 2) (y (2 * r') (m' + 2) (by omega))))
      let d := (D.C (m' + 1)).neg ((D.norm (m' + 1)).toFun ((D.s (m' + 1)).toFun ((D.b' (m' + 1)).toFun (y (2 * r' + 1) (m' + 1) (by omega)))))
      change (D.C (m' + 1)).add ((D.C (m' + 1)).add a b0) ((D.C (m' + 1)).add c d) =
        (D.C (m' + 1)).add ((D.C (m' + 1)).add b0 ((D.C (m' + 1)).add a d)) c
      rw [ab_add_add_add_comm (D.C (m' + 1)) a b0 c d, (D.C (m' + 1)).add_comm a c,
        (D.C (m' + 1)).add_assoc c a, (D.C (m' + 1)).add_comm c, ab_add_left_comm (D.C (m' + 1)) a b0 d]
    cases r' with
    | zero =>
      dsimp only [mapJ]
      exact hbase.symm
    | succ r'' =>
      dsimp only [mapJ]
      rw [Bop_add, Bop_norm, (D.C (m' + 1)).add_zero]
      exact hbase.symm

end Part2_ChainMaps

section Part3_Homotopies

private theorem IJ_homotopy_zero (D : CyclicCochainData) (y : TotC D 0) :
    mapI D 0 (mapJ D 0 y) = totCAdd D 0 y (homotopyH D 0 (deltaC D 0 y)) := by
  funext p q hpq
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst hp; subst hq
  dsimp only [mapI, mapJ, totCAdd, homotopyH]
  simp only [Nat.zero_mod, dite_true]
  exact ((D.C 0).add_zero _).symm

private theorem IJ_homotopy_succ (D : CyclicCochainData) (n : Nat) (y : TotC D (n + 1)) :
    mapI D (n + 1) (mapJ D (n + 1) y) =
      totCAdd D (n + 1) y
        (totCAdd D (n + 1) (deltaC D n (homotopyH D n y))
          (homotopyH D (n + 1) (deltaC D (n + 1) y))) := by
  funext p q hpq
  cases Decidable.em (p % 2 = 0) with
  | inl hp =>
    -- Even column p = 2r
    cases p with
    | zero =>
      have hq : q = n + 1 := by omega
      subst hq
      dsimp only [mapI, totCAdd, deltaC, homotopyH]
      simp only [Nat.zero_mod, dite_true, (D.b n).map_zero, (D.C (n + 1)).add_zero]
      rfl
    | succ p' =>
      have hp' : p' % 2 ≠ 0 := by omega
      obtain ⟨r', hr'⟩ : ∃ r', p' = 2 * r' + 1 := ⟨p' / 2, by omega⟩
      subst hr'
      dsimp only [mapI, totCAdd, homotopyH]
      simp only [hp, dite_true, (D.C q).add_zero]
      rw [totB_arg_eq D (mapJ D (n + 1) y) (by omega : (2 * r' + 1 + 1) / 2 = r' + 1) _ (by omega)]
      dsimp only [mapJ]
      cases q with
      | zero =>
        dsimp only [deltaC, homotopyH]
        simp only [hp', ite_false, dite_false]
      | succ q' =>
        dsimp only [deltaC, homotopyH]
        simp only [hp, hp', ite_false, dite_true, dite_false, (D.b q').map_zero, (D.C (q' + 1)).add_zero]
  | inr hp =>
    -- Odd column p = 2r + 1
    obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    subst hr
    have heven : (2 * r) % 2 = 0 := by omega
    dsimp only [mapI, totCAdd, homotopyH]
    simp only [hp, dite_false]
    rw [totB_arg_eq D (mapJ D (n + 1) y) (by omega : (2 * r + 1) / 2 = r) _ (by omega)]
    -- Compute mapI (mapJ y) at (2r+1, q): B0 (mapJ y r (q+1)) = B0 (y (2r) (q+1))
    have hLHS : B0op D q (mapJ D (n + 1) y r (q + 1) (by omega)) =
        B0op D q (y (2 * r) (q + 1) (by omega)) := by
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only [mapJ]
        rw [B0op_add, B0op_norm, (D.C q).add_zero]
        exact congrArg (B0op D q) (totC_arg_eq D y (by omega) _ _)
    rw [hLHS]
    cases q with
    | zero =>
      dsimp only [deltaC, homotopyH, B0op]
      simp only [heven, ite_true, dite_true, oneSubLam_zero, ab_map_sub (D.s 0), D.s_b'_zero,
        (D.C 0).zero_add]
      rw [(D.C 0).add_comm (y (2 * r + 1) 0 (by omega)), ab_sub_add_cancel]
    | succ q' =>
      dsimp only [deltaC, homotopyH, B0op]
      simp only [heven, hp, ite_true, dite_true, dite_false, oneSubLam_zero, ab_zero_sub, ab_map_sub (D.s (q' + 1))]
      -- Goal: s (q'+1) (1-λ) y_{2r, q'+2} =
      --   y_{2r+1, q'+1} + (- b' q' (s q' y_{2r+1, q'+1}) + (s (q'+1) (1-λ) y_{2r, q'+2} - s (q'+1) (b' (q'+1) y_{2r+1, q'+1})))
      let u := y (2 * r + 1) (q' + 1) (by omega)
      let w := (D.s (q' + 1)).toFun (oneSubLam D (q' + 2) (y (2 * r) (q' + 2) (by omega)))
      let a := (D.b' q').toFun ((D.s q').toFun u)
      let b0 := (D.s (q' + 1)).toFun ((D.b' (q' + 1)).toFun u)
      have hsum : (D.C (q' + 1)).add a b0 = u := D.b'_s_add_s_b' q' u
      change w = (D.C (q' + 1)).add u ((D.C (q' + 1)).add ((D.C (q' + 1)).neg a) (abSub (D.C (q' + 1)) w b0))
      dsimp only [abSub]
      rw [← hsum, (D.C (q' + 1)).add_assoc a b0, ← (D.C (q' + 1)).add_assoc b0 ((D.C (q' + 1)).neg a),
        (D.C (q' + 1)).add_comm b0 ((D.C (q' + 1)).neg a),
        ← (D.C (q' + 1)).add_assoc a ((D.C (q' + 1)).add ((D.C (q' + 1)).neg a) b0),
        ← (D.C (q' + 1)).add_assoc a ((D.C (q' + 1)).neg a) b0,
        ab_add_right_neg, (D.C (q' + 1)).zero_add, (D.C (q' + 1)).add_comm b0,
        (D.C (q' + 1)).add_assoc w, (D.C (q' + 1)).add_left_neg, (D.C (q' + 1)).add_zero]

private theorem JI_homotopy_zero (D : CyclicCochainData) (x : TotB D 0) :
    mapJ D 0 (mapI D 0 x) = totBAdd D 0 x (homotopyG D 0 (deltaB D 0 x)) := by
  funext r m hrm
  have hr : r = 0 := by omega
  have hm : m = 0 := by omega
  subst hr; subst hm
  dsimp only [mapJ, mapI, totBAdd, homotopyG]
  simp only [Nat.zero_mod, dite_true]
  exact ((D.C 0).add_zero _).symm

private theorem JI_homotopy_succ (D : CyclicCochainData) (n : Nat) (x : TotB D (n + 1)) :
    mapJ D (n + 1) (mapI D (n + 1) x) =
      totBAdd D (n + 1) x
        (totBAdd D (n + 1) (deltaB D n (homotopyG D n x))
          (homotopyG D (n + 1) (deltaB D (n + 1) x))) := by
  funext r m hrm
  cases r with
  | zero =>
    have hm : m = n + 1 := by omega
    subst hm
    dsimp only [mapJ, mapI, totBAdd, deltaB, homotopyG]
    simp only [Nat.zero_mod, dite_true, (D.b n).map_zero, (D.C (n + 1)).add_zero]
  | succ r' =>
    have heven : (2 * r' + 2) % 2 = 0 := by omega
    have hodd : (2 * r' + 1) % 2 ≠ 0 := by omega
    dsimp only [mapJ, mapI, totBAdd]
    simp only [heven, hodd, dite_true, dite_false]
    rw [totB_arg_eq D x (by omega : (2 * r' + 2) / 2 = r' + 1) _ (by omega)]
    rw [totB_arg_eq D x (by omega : (2 * r' + 1) / 2 = r') _ (by omega)]
    congr 1
    -- Goal: N_m s_m B0_{m+1} (x r' (m+2)) = (deltaB (G x)) (r'+1) m + (G (deltaB x)) (r'+1) m
    cases m with
    | zero =>
      cases r' with
      | zero =>
        dsimp only [deltaB, homotopyG]
        rw [Bop_zero, (D.C 0).zero_add]
        dsimp only [B0op, oneSubLam]
        rw [D.one_sub_lam_b, s3_b'_zero]
      | succ r'' =>
        dsimp only [deltaB, homotopyG]
        rw [Bop_norm, (D.C 0).zero_add, B0op_add, B0op_Bop, (D.C 2).add_zero]
        dsimp only [B0op, oneSubLam]
        rw [D.one_sub_lam_b, s3_b'_zero]
    | succ m' =>
      cases r' with
      | zero =>
        dsimp only [deltaB, homotopyG]
        rw [Bop_zero, (D.C (m' + 1)).add_zero]
        dsimp only [B0op, oneSubLam]
        rw [← D.norm_b', D.one_sub_lam_b, ← (D.norm (m' + 1)).map_add, b'_s3_add_s3_b']
      | succ r'' =>
        dsimp only [deltaB, homotopyG]
        rw [Bop_norm, (D.C (m' + 1)).add_zero, B0op_add, B0op_Bop, (D.C (m' + 3)).add_zero]
        dsimp only [B0op, oneSubLam]
        rw [← D.norm_b', D.one_sub_lam_b, ← (D.norm (m' + 1)).map_add, b'_s3_add_s3_b']

end Part3_Homotopies

section Part4_5_Witnesses

private def intIdHom : AddHom intAbGroup intAbGroup where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private def intZeroHom : AddHom intAbGroup intAbGroup where
  toFun := fun _ => (0 : Int)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private def intNegHom : AddHom intAbGroup intAbGroup where
  toFun := fun x => Int.neg x
  map_zero := rfl
  map_add := fun _ _ => Int.neg_add
  map_neg := fun _ => rfl

private def intScaleHom (k : Int) : AddHom intAbGroup intAbGroup where
  toFun := fun x => Int.mul k x
  map_zero := Int.mul_zero k
  map_add := fun a b => Int.mul_add k a b
  map_neg := fun a => Int.mul_neg k a

/--
Concrete cyclic cochain complex `C^n(Z) = Z` of the unital ring `Z`:
- `b_n(x) = 0` for `n` even, `x` for `n` odd;
- `b'_n(x) = x` for `n` even, `0` for `n` odd;
- `λ_n(x) = (-1)^n x`;
- `N_n(x) = (n + 1) x` for `n` even, `0` for `n` odd;
- `s_n(x) = (-1)^n x` (note `s_n : C^{n+1} → C^n` corresponds to `(-1)^{(n+1)-1} = (-1)^n`).
-/
private def intCyclicData : CyclicCochainData where
  C := fun _ => intAbGroup
  b := fun n => if n % 2 = 0 then intZeroHom else intIdHom
  b' := fun n => if n % 2 = 0 then intIdHom else intZeroHom
  lam := fun n => if n % 2 = 0 then intIdHom else intNegHom
  norm := fun n => if n % 2 = 0 then intScaleHom (Int.ofNat (n + 1)) else intZeroHom
  s := fun n => if n % 2 = 0 then intIdHom else intNegHom
  b_sq := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, intZeroHom, intIdHom, intAbGroup]
    | inr h =>
      have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, intZeroHom, intIdHom, intAbGroup]
  b'_sq := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, intZeroHom, intIdHom, intAbGroup]
    | inr h =>
      have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, intZeroHom, intIdHom, intAbGroup]
  one_sub_lam_b := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [if_pos h, if_neg h1]
      dsimp only [abSub, intAbGroup, intZeroHom, intIdHom, intNegHom]
      exact (Int.add_right_neg x).symm
    | inr h =>
      have h1 : (n + 1) % 2 = 0 := by omega
      simp only [if_neg h, if_pos h1]
      dsimp only [abSub, intAbGroup, intZeroHom, intIdHom, intNegHom]
      exact Int.add_right_neg x
  norm_b' := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [if_pos h, if_neg h1]
      rfl
    | inr h =>
      have h1 : (n + 1) % 2 = 0 := by omega
      simp only [if_neg h, if_pos h1]
      dsimp only [intZeroHom, intIdHom, intScaleHom]
      exact Int.mul_zero _
  one_sub_lam_norm := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      simp only [if_pos h]
      dsimp only [abSub, intAbGroup, intIdHom, intScaleHom]
      exact Int.add_right_neg _
    | inr h =>
      simp only [if_neg h]
      rfl
  norm_one_sub_lam := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      simp only [if_pos h]
      dsimp only [abSub, intAbGroup, intIdHom, intScaleHom]
      have h0 : Int.add x (Int.neg x) = 0 := Int.add_right_neg x
      rw [h0]
      exact Int.mul_zero _
    | inr h =>
      simp only [if_neg h]
      rfl
  s_b'_zero := fun _ => rfl
  b'_s_add_s_b' := fun n x => by
    cases Decidable.em (n % 2 = 0) with
    | inl h =>
      have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [if_pos h, if_neg h1]
      dsimp only [intAbGroup, intIdHom, intZeroHom, intNegHom]
      exact Int.add_zero x
    | inr h =>
      have h1 : (n + 1) % 2 = 0 := by omega
      simp only [if_neg h, if_pos h1]
      dsimp only [intAbGroup, intIdHom, intZeroHom, intNegHom]
      exact Int.zero_add x

private theorem witness_part4_5 :
    (∀ n, intCyclicData.C n = intAbGroup) ∧
    (∃ u : (intCyclicData.C 1).Carrier, Bop intCyclicData 0 u ≠ (intCyclicData.C 0).zero) ∧
    (∃ w : (intCyclicData.C 2).Carrier,
      (intCyclicData.s 0).toFun ((intCyclicData.s 1).toFun w) ≠ (intCyclicData.C 0).zero) ∧
    (∃ x0 : TotB intCyclicData 0,
      x0 ≠ totBZero intCyclicData 0 ∧ deltaB intCyclicData 0 x0 = totBZero intCyclicData 1) ∧
    (∃ x1 : TotB intCyclicData 1,
      deltaC intCyclicData 1 (mapINaive intCyclicData 1 x1) ≠
        mapINaive intCyclicData 2 (deltaB intCyclicData 1 x1)) ∧
    (∃ y1 : TotC intCyclicData 1,
      mapI intCyclicData 1 (mapJ intCyclicData 1 y1) ≠
        totCAdd intCyclicData 1 y1
          (totCAdd intCyclicData 1 (deltaC intCyclicData 0 (homotopyHAll intCyclicData 0 y1))
            (homotopyHAll intCyclicData 1 (deltaC intCyclicData 1 y1)))) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- B_0(1) = 2 ≠ 0
    refine ⟨(1 : Int), ?_⟩
    intro h
    change (2 : Int) = (0 : Int) at h
    cases h
  · -- s_0 (s_1 1) = -1 ≠ 0 (unnormalized!)
    refine ⟨(1 : Int), ?_⟩
    intro h
    change (-1 : Int) = (0 : Int) at h
    cases h
  · -- Non-trivial 0-cocycle x0 = 1 ∈ TotB 0
    let x0 : TotB intCyclicData 0 := fun _ _ _ => (1 : Int)
    refine ⟨x0, ?_, ?_⟩
    · intro h
      have h0 : x0 0 0 rfl = totBZero intCyclicData 0 0 0 rfl :=
        congrFun (congrFun (congrFun h 0) 0) rfl
      cases h0
    · funext r m hrm
      have hr : r = 0 := by omega
      have hm : m = 1 := by omega
      subst hr; subst hm
      dsimp only [deltaB, totBZero, intCyclicData, intZeroHom, intAbGroup]
      rfl
  · -- Negative witness 1: I_naive fails to be a chain map at degree 1
    let x1 : TotB intCyclicData 1 := fun _ _ _ => (1 : Int)
    refine ⟨x1, ?_⟩
    intro h
    have h1 : deltaC intCyclicData 1 (mapINaive intCyclicData 1 x1) 1 1 rfl =
        mapINaive intCyclicData 2 (deltaB intCyclicData 1 x1) 1 1 rfl :=
      congrFun (congrFun (congrFun h 1) 1) rfl
    change (1 : Int) = (0 : Int) at h1
    cases h1
  · -- Negative witness 2: h_all (applying s on all columns) fails homotopy at degree 1
    let y1 : TotC intCyclicData 1 := fun p _ _ => if p = 0 then (1 : Int) else (0 : Int)
    refine ⟨y1, ?_⟩
    intro h
    have h0 : mapI intCyclicData 1 (mapJ intCyclicData 1 y1) 0 1 rfl =
        totCAdd intCyclicData 1 y1
          (totCAdd intCyclicData 1 (deltaC intCyclicData 0 (homotopyHAll intCyclicData 0 y1))
            (homotopyHAll intCyclicData 1 (deltaC intCyclicData 1 y1))) 0 1 rfl :=
      congrFun (congrFun (congrFun h 0) 1) rfl
    change (1 : Int) = (0 : Int) at h0
    cases h0

end Part4_5_Witnesses

end OMA.P_mo_245460

theorem OMA.solution : type_of% @OMA.S_mo_245460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D n
    exact ⟨OMA.P_mo_245460.deltaC_add D n, OMA.P_mo_245460.deltaC_sq D n,
      OMA.P_mo_245460.deltaB_add D n, OMA.P_mo_245460.deltaB_sq D n⟩
  · intro D n
    exact ⟨OMA.P_mo_245460.mapI_add D n, OMA.P_mo_245460.mapI_chain D n,
      OMA.P_mo_245460.mapJ_add D n, OMA.P_mo_245460.mapJ_chain D n⟩
  · intro D
    exact ⟨OMA.P_mo_245460.IJ_homotopy_zero D, OMA.P_mo_245460.IJ_homotopy_succ D,
      OMA.P_mo_245460.JI_homotopy_zero D, OMA.P_mo_245460.JI_homotopy_succ D⟩
  · exact ⟨OMA.P_mo_245460.intCyclicData, OMA.P_mo_245460.witness_part4_5⟩
