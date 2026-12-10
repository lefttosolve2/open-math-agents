import OMAStatements.S_mo_279033

namespace OMA.P_mo_279033
open OMA.S_mo_279033

/-!
Counterexample: the monoid H = <a, b | a^2 b^2 = a b>, represented directly by
unique normal forms under the confluent terminating rewrite rule a^2 b^2 -> a b.
-/

private def consNorm : Bool → List Bool → List Bool
  | true, true :: false :: false :: rest => true :: false :: rest
  | c, w => c :: w

private def norm : List Bool → List Bool
  | [] => []
  | c :: w => consNorm c (norm w)

private theorem norm_singleton (c : Bool) : norm [c] = [c] := by cases c <;> rfl

private theorem consNorm_ne_nil (c : Bool) (w : List Bool) : consNorm c w ≠ [] := by
  unfold consNorm; split <;> exact List.cons_ne_nil _ _

private theorem norm_eq_nil_iff (w : List Bool) : norm w = [] ↔ w = [] := by
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c rest => exact ⟨fun h => False.elim (consNorm_ne_nil c (norm rest) h), fun h => by cases h⟩

private theorem norm_consNorm_append (c : Bool) (w v : List Bool) :
    norm (consNorm c w ++ v) = consNorm c (norm (w ++ v)) := by
  unfold consNorm; split <;> rfl

private theorem norm_append_left (u v : List Bool) : norm (norm u ++ v) = norm (u ++ v) := by
  induction u with
  | nil => rfl
  | cons c u' ih => simp only [norm, List.cons_append]; rw [norm_consNorm_append, ih]

private theorem norm_idemp (w : List Bool) : norm (norm w) = norm w := by
  have h := norm_append_left w []; simpa using h

private theorem norm_append_right (u v : List Bool) : norm (u ++ norm v) = norm (u ++ v) := by
  induction u with
  | nil => exact norm_idemp v
  | cons c u' ih => simp only [List.cons_append, norm]; rw [ih]

private abbrev NF : Type := { w : List Bool // norm w = w }

private def H : MonoidStruct where
  Carrier := NF
  one := ⟨[], rfl⟩
  mul x y := ⟨norm (x.1 ++ y.1), norm_idemp _⟩
  mul_assoc x y z := Subtype.ext (by
    change norm (norm (x.1 ++ y.1) ++ z.1) = norm (x.1 ++ norm (y.1 ++ z.1))
    rw [norm_append_left, norm_append_right, List.append_assoc])
  one_mul x := Subtype.ext x.2
  mul_one x := Subtype.ext (by change norm (x.1 ++ []) = x.1; rw [List.append_nil]; exact x.2)

private theorem isUnit_iff (x : H.Carrier) : IsUnit H x ↔ x = H.one := by
  constructor
  · intro hu; cases hu with
    | intro v hv =>
      have h2 : x.1 ++ v.1 = [] := (norm_eq_nil_iff _).mp (congrArg Subtype.val hv.1)
      exact Subtype.ext (List.append_eq_nil_iff.mp h2).1
  · intro hx; subst hx; exact ⟨H.one, rfl, rfl⟩

private def mkAtom (c : Bool) : H.Carrier := ⟨[c], norm_singleton c⟩
private def genA : H.Carrier := mkAtom true
private def genB : H.Carrier := mkAtom false

private theorem len_pos {l : List Bool} (h : l ≠ []) : 0 < l.length := by
  cases l with | nil => exact False.elim (h rfl) | cons _ _ => exact Nat.succ_pos _

private theorem consNorm_length_eq_one {c : Bool} {w : List Bool} (h : (consNorm c w).length = 1) : w = [] := by
  unfold consNorm at h; split at h
  · simp only [List.length_cons] at h; omega
  · simp only [List.length_cons] at h; exact List.eq_nil_of_length_eq_zero (by omega)

private theorem norm_length_eq_one {w : List Bool} (h : (norm w).length = 1) : w.length = 1 := by
  cases w with
  | nil => simp [norm] at h
  | cons c rest =>
    simp only [norm] at h
    have hrest : rest = [] := (norm_eq_nil_iff rest).mp (consNorm_length_eq_one h)
    subst hrest; rfl

private theorem gen_isAtom (c : Bool) : IsAtom H (mkAtom c) := by
  constructor
  · intro hu; have h1 := congrArg Subtype.val ((isUnit_iff _).mp hu); cases h1
  · intro x y hxy
    have hval : [c] = norm (x.1 ++ y.1) := congrArg Subtype.val hxy
    have hlen : (x.1 ++ y.1).length = 1 := norm_length_eq_one (by rw [← hval]; rfl)
    rw [List.length_append] at hlen
    by_cases hx : x.1 = []
    · exact Or.inl ((isUnit_iff x).mpr (Subtype.ext hx))
    · by_cases hy : y.1 = []
      · exact Or.inr ((isUnit_iff y).mpr (Subtype.ext hy))
      · have hx1 := len_pos hx; have hy1 := len_pos hy; omega

private theorem norm_tail_of_norm_cons {c : Bool} {w : List Bool} (h : norm (c :: w) = c :: w) : norm w = w := by
  simp only [norm] at h
  unfold consNorm at h
  split at h
  · rename_i rest heq
    have hw : w = false :: rest := (List.cons.inj h).2.symm
    subst hw
    simp only [norm, consNorm] at heq
    cases heq
  · exact (List.cons.inj h).2

private theorem atom_eq_genA_or_genB (a : H.Carrier) (ha : IsAtom H a) : a = genA ∨ a = genB := by
  cases hval : a.1 with
  | nil => exact False.elim (ha.1 ((isUnit_iff a).mpr (Subtype.ext hval)))
  | cons c rest =>
    cases rest with
    | nil => cases c; exact Or.inr (Subtype.ext hval); exact Or.inl (Subtype.ext hval)
    | cons c2 rest2 =>
      have hnorm : norm (c :: c2 :: rest2) = c :: c2 :: rest2 := by rw [← hval]; exact a.2
      let x : H.Carrier := mkAtom c
      let y : H.Carrier := ⟨c2 :: rest2, norm_tail_of_norm_cons hnorm⟩
      have hmul : a = H.mul x y := Subtype.ext (by change a.1 = norm ([c] ++ c2 :: rest2); rw [hval]; exact hnorm.symm)
      cases ha.2 x y hmul with
      | inl hx => have h1 := congrArg Subtype.val ((isUnit_iff x).mp hx); cases h1
      | inr hy => have h1 := congrArg Subtype.val ((isUnit_iff y).mp hy); cases h1

private theorem listProd_of_word (w : List Bool) : listProd H (w.map mkAtom) = ⟨norm w, norm_idemp w⟩ := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, listProd]; rw [ih]
    apply Subtype.ext; change norm ([c] ++ norm rest) = norm (c :: rest)
    rw [norm_append_right]; rfl

private theorem H_isAtomic : IsAtomic H := by
  intro x hx
  have hne : x.1 ≠ [] := fun h0 => hx ((isUnit_iff x).mpr (Subtype.ext h0))
  refine ⟨x.1.length, len_pos hne, x.1.map mkAtom, List.length_map .., ?_, ?_⟩
  · intro a ha; cases List.mem_map.mp ha with | intro c hc => rw [← hc.2]; exact gen_isAtom c
  · rw [listProd_of_word]; exact Subtype.ext x.2

private def diff : List Bool → Int
  | [] => 0 | true :: rest => 1 + diff rest | false :: rest => -1 + diff rest

private theorem diff_consNorm (c : Bool) (w : List Bool) : diff (consNorm c w) = diff (c :: w) := by
  unfold consNorm; split <;> simp only [diff] <;> omega

private theorem diff_norm (w : List Bool) : diff (norm w) = diff w := by
  induction w with
  | nil => rfl
  | cons c rest ih => simp only [norm]; rw [diff_consNorm]; cases c <;> simp only [diff, ih]

private theorem diff_append (u v : List Bool) : diff (u ++ v) = diff u + diff v := by
  induction u with
  | nil => simp [diff]
  | cons c rest ih => cases c <;> simp only [List.cons_append, diff, ih] <;> omega

private def baCount : List Bool → Nat
  | [] => 0 | [_] => 0 | false :: true :: rest => 1 + baCount (true :: rest) | _ :: b :: rest => baCount (b :: rest)

private theorem baCount_consNorm (c : Bool) (w : List Bool) : baCount (consNorm c w) = baCount (c :: w) := by
  unfold consNorm; split <;> rfl

private theorem head_norm (w : List Bool) : (norm w).head? = w.head? := by
  cases w with
  | nil => rfl
  | cons c rest => simp only [norm]; unfold consNorm; split <;> rfl

private theorem baCount_norm (w : List Bool) : baCount (norm w) = baCount w := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    simp only [norm]; rw [baCount_consNorm]
    have hhead := head_norm rest
    cases rest with
    | nil => simp [norm, baCount]
    | cons d r =>
      cases hnr : norm (d :: r) with
      | nil => exact False.elim (List.cons_ne_nil d r ((norm_eq_nil_iff _).mp hnr))
      | cons d' r' =>
        rw [hnr] at ih hhead
        have hd : d' = d := Option.some.inj hhead
        subst hd
        cases c <;> cases d' <;> simp only [baCount, ih]

private theorem baCount_append (u v : List Bool) :
    baCount (u ++ v) = baCount u + baCount v + (if u.getLast? = some false ∧ v.head? = some true then 1 else 0) := by
  induction u with
  | nil => simp [baCount]
  | cons a u' ih =>
    cases u' with
    | nil =>
      cases v with
      | nil => simp [baCount]
      | cons b v' => cases a <;> cases b <;> simp [baCount] <;> omega
    | cons a2 u2 =>
      simp only [List.cons_append] at ih ⊢
      have hlast : (a :: a2 :: u2).getLast? = (a2 :: u2).getLast? := rfl
      rw [hlast]; cases a <;> cases a2 <;> simp only [baCount, ih] <;> omega

private theorem getLast_consNorm (c : Bool) (w : List Bool) : (consNorm c w).getLast? = (c :: w).getLast? := by
  unfold consNorm; split <;> rfl

private theorem getLast_norm (w : List Bool) : (norm w).getLast? = w.getLast? := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    simp only [norm]; rw [getLast_consNorm]
    cases rest with
    | nil => rfl
    | cons d r =>
      cases hnr : norm (d :: r) with
      | nil => exact False.elim (List.cons_ne_nil d r ((norm_eq_nil_iff _).mp hnr))
      | cons d' r' => rw [hnr] at ih; exact ih

private theorem diff_neg_of_false_ba0 : ∀ (w : List Bool), baCount (false :: w) = 0 → diff (false :: w) < 0
  | [], _ => by simp [diff]
  | true :: _, h => by simp [baCount] at h
  | false :: rest, h => by have ih := diff_neg_of_false_ba0 rest h; simp only [diff] at ih ⊢; omega

private theorem diff_pos_of_true_last_ba0 : ∀ (w : List Bool), baCount w = 0 → w.getLast? = some true → 0 < diff w
  | [], _, h => by cases h
  | [true], _, _ => by simp [diff]
  | [false], _, h => by cases h
  | false :: true :: _, h, _ => by simp [baCount] at h
  | false :: false :: rest, h, hlast => by
    have ih := diff_pos_of_true_last_ba0 (false :: rest) h hlast
    have hneg := diff_neg_of_false_ba0 rest h; omega
  | true :: b :: rest, h, hlast => by
    have hb : baCount (b :: rest) = 0 := by cases b <;> exact h
    have ih := diff_pos_of_true_last_ba0 (b :: rest) hb hlast
    simp only [diff] at ih ⊢; omega

private theorem getLast_append_of_ne_nil {u v : List Bool} (hv : v ≠ []) : (u ++ v).getLast? = v.getLast? := by
  induction u with
  | nil => rfl
  | cons a u' ih =>
    cases h : u' ++ v with
    | nil => exact False.elim (hv (List.append_eq_nil_iff.mp h).2)
    | cons b r => simp only [List.cons_append]; rw [← ih, h]; rfl

private theorem head_last_of_ba0_diff0 {y : List Bool} (hy : y ≠ []) (hdiff : diff y = 0) (hba : baCount y = 0) :
    y.head? = some true ∧ y.getLast? = some false := by
  constructor
  · cases hy1 : y with
    | nil => exact False.elim (hy hy1)
    | cons c r => cases c with
      | true => rfl
      | false => rw [hy1] at hdiff hba; have := diff_neg_of_false_ba0 r hba; omega
  · cases hly : y.getLast? with
    | none =>
      cases hy1 : y with
      | nil => exact False.elim (hy hy1)
      | cons c r => rw [hy1] at hly; exact False.elim (List.cons_ne_nil c r (List.getLast?_eq_none_iff.mp hly))
    | some b => cases b with
      | false => rfl
      | true => have := diff_pos_of_true_last_ba0 y hba hly; omega

private theorem H_isUnitCancellative : IsUnitCancellative H := by
  intro x y hxy; rw [isUnit_iff]
  by_cases hy : y.1 = []
  · exact Subtype.ext hy
  · cases hxy with
    | inl hmul =>
      have hval : norm (x.1 ++ y.1) = x.1 := congrArg Subtype.val hmul
      have hdiff : diff y.1 = 0 := by have h1 := congrArg diff hval; rw [diff_norm, diff_append] at h1; omega
      have hba := congrArg baCount hval; rw [baCount_norm, baCount_append] at hba
      have hl := head_last_of_ba0_diff0 hy hdiff (by omega)
      have hlastx := congrArg List.getLast? hval; rw [getLast_norm, getLast_append_of_ne_nil hy, hl.2] at hlastx
      have hc : x.1.getLast? = some false ∧ y.1.head? = some true := ⟨hlastx.symm, hl.1⟩
      rw [if_pos hc] at hba; omega
    | inr hmul =>
      have hval : norm (y.1 ++ x.1) = x.1 := congrArg Subtype.val hmul
      have hdiff : diff y.1 = 0 := by have h1 := congrArg diff hval; rw [diff_norm, diff_append] at h1; omega
      have hba := congrArg baCount hval; rw [baCount_norm, baCount_append] at hba
      have hl := head_last_of_ba0_diff0 hy hdiff (by omega)
      have hheadx := congrArg List.head? hval; rw [head_norm] at hheadx
      have hhead_yx : (y.1 ++ x.1).head? = y.1.head? := by cases hy1 : y.1 with | nil => exact False.elim (hy hy1) | cons _ _ => rfl
      rw [hhead_yx, hl.1] at hheadx
      have hc : y.1.getLast? = some false ∧ x.1.head? = some true := ⟨hl.2, hheadx.symm⟩
      rw [if_pos hc] at hba; omega

private theorem replicate_append_single (n : Nat) (b : Bool) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show b :: List.replicate (k + 1) b = (b :: List.replicate k b) ++ [b]
    rw [ih]; rfl

private theorem norm_an_bn : ∀ n : Nat, norm (List.replicate (n + 1) true ++ List.replicate (n + 1) false) = [true, false]
  | 0 => rfl
  | n + 1 => by
    have ih := norm_an_bn n
    have h1 : List.replicate (n + 2) true ++ List.replicate (n + 2) false =
        true :: ((List.replicate (n + 1) true ++ List.replicate (n + 1) false) ++ [false]) := by
      rw [replicate_append_single (n + 1) false, List.replicate_succ, List.cons_append, List.append_assoc]
    rw [h1, norm, ← norm_append_left, ih]; rfl

private theorem H_not_isBF : ¬ IsBF H := by
  intro hbf
  let ab : H.Carrier := ⟨[true, false], rfl⟩
  have hnu : ¬ IsUnit H ab := fun hu => by have h1 := congrArg Subtype.val ((isUnit_iff ab).mp hu); cases h1
  cases (hbf ab hnu).2 with
  | intro B hB =>
    let w := List.replicate (B + 1) true ++ List.replicate (B + 1) false
    have hlen : w.length = 2 * (B + 1) := by simp only [w, List.length_append, List.length_replicate]; omega
    have hfac : HasFactorizationOfLength H ab (2 * (B + 1)) := by
      refine ⟨by omega, w.map mkAtom, by rw [List.length_map, hlen], ?_, ?_⟩
      · intro a ha; cases List.mem_map.mp ha with | intro c hc => rw [← hc.2]; exact gen_isAtom c
      · rw [listProd_of_word]; exact Subtype.ext (norm_an_bn B)
    have hle := hB (2 * (B + 1)) hfac; omega

lemma main_proof : type_of% @OMA.S_mo_279033.main := by
  refine ⟨H, H_isAtomic, H_isUnitCancellative, ?_, H_not_isBF⟩
  refine ⟨[genA, genB], fun a ha => ?_⟩
  cases atom_eq_genA_or_genB a ha with
  | inl hA => exact ⟨genA, List.Mem.head _, H.one, H.one, (isUnit_iff _).mpr rfl, (isUnit_iff _).mpr rfl, by rw [hA, H.one_mul, H.mul_one]⟩
  | inr hB => exact ⟨genB, List.Mem.tail _ (List.Mem.head _), H.one, H.one, (isUnit_iff _).mpr rfl, (isUnit_iff _).mpr rfl, by rw [hB, H.one_mul, H.mul_one]⟩

end OMA.P_mo_279033

open OMA.S_mo_279033 OMA.P_mo_279033 in
theorem OMA.solution : type_of% @OMA.S_mo_279033.main :=
  main_proof
