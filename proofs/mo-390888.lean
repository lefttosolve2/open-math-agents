import OMAStatements.S_mo_390888

/-!
# MathOverflow 390888: Hidden grading on kS_n (Proof)

Source: https://mathoverflow.net/questions/390888
Title: Hidden grading on kS_n
-/

namespace OMA.P_mo_390888

open OMA.S_mo_390888

/-! ### Section 1: Helpers for `Perm 2`, `Perm 3`, and `Fin 3` arithmetic -/

private theorem permExt {n : Nat} {p q : Perm n} (h : ∀ i : Fin n, p.toFun i = q.toFun i) : p = q := by
  have h1 : p.toFun = q.toFun := funext h
  have h2 : p.invFun = q.invFun := by
    funext i
    have hq := q.right_inv i
    have hp := p.left_inv (q.invFun i)
    rw [h1, hq] at hp
    exact hp
  cases p; cases q
  simp only at h1 h2
  subst h1; subst h2
  rfl

private theorem groupBasis_self (R : CommRingData) (G : FinGroup) (g : G.Elem) :
    groupBasis R G g g = R.one := by
  dsimp only [groupBasis]
  exact if_pos rfl

private theorem groupBasis_ne (R : CommRingData) (G : FinGroup) {g1 g2 : G.Elem} (h : g2 ≠ g1) :
    groupBasis R G g1 g2 = R.zero := by
  dsimp only [groupBasis]
  exact if_neg h

private theorem perm2_cases (g : Perm 2) : g = sym2Id ∨ g = sym2Swap := by
  have h : g ∈ [sym2Id, sym2Swap] := sym2Group.elems_complete g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

private theorem perm3_cases (g : Perm 3) :
    g = sym3Id ∨ g = sym3S1 ∨ g = sym3S2 ∨ g = sym3C ∨ g = sym3C2 ∨ g = sym3S3 := by
  have h : g ∈ [sym3Id, sym3S1, sym3S2, sym3C, sym3C2, sym3S3] := sym3Group.elems_complete g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

private theorem sym2_ne : sym2Id ≠ sym2Swap := by
  intro h
  have h0 := congrArg (fun p => p.toFun ⟨0, by omega⟩) h
  cases h0

private theorem f2s2_mul_id (x y : (groupAlg f2Ring sym2Group).Carrier) :
    (groupAlg f2Ring sym2Group).mul x y sym2Id =
      xor (and (x sym2Id) (y sym2Id)) (and (x sym2Swap) (y sym2Swap)) := by
  have hi1 : Perm.comp (Perm.inv sym2Id) sym2Id = sym2Id := permExt (by decide)
  have hi2 : Perm.comp (Perm.inv sym2Swap) sym2Id = sym2Swap := permExt (by decide)
  change xor (and (x sym2Id) (y (Perm.comp (Perm.inv sym2Id) sym2Id)))
    (xor (and (x sym2Swap) (y (Perm.comp (Perm.inv sym2Swap) sym2Id))) false) = _
  rw [hi1, hi2]
  cases x sym2Id <;> cases y sym2Id <;> cases x sym2Swap <;> cases y sym2Swap <;> rfl

private theorem f2s2_mul_swap (x y : (groupAlg f2Ring sym2Group).Carrier) :
    (groupAlg f2Ring sym2Group).mul x y sym2Swap =
      xor (and (x sym2Id) (y sym2Swap)) (and (x sym2Swap) (y sym2Id)) := by
  have hi1 : Perm.comp (Perm.inv sym2Id) sym2Swap = sym2Swap := permExt (by decide)
  have hi2 : Perm.comp (Perm.inv sym2Swap) sym2Swap = sym2Id := permExt (by decide)
  change xor (and (x sym2Id) (y (Perm.comp (Perm.inv sym2Id) sym2Swap)))
    (xor (and (x sym2Swap) (y (Perm.comp (Perm.inv sym2Swap) sym2Swap))) false) = _
  rw [hi1, hi2]
  cases x sym2Id <;> cases y sym2Id <;> cases x sym2Swap <;> cases y sym2Swap <;> rfl

/-! ### Section 2: Part 1 — Explicit Brundan-Kleshchev grading on `F_2[S_2]` -/

private def f2s2IsHomog (d : Int) (x : (groupAlg f2Ring sym2Group).Carrier) : Prop :=
  match d with
  | 0 => x sym2Swap = false
  | 2 => x sym2Id = x sym2Swap
  | _ => x = (groupAlg f2Ring sym2Group).zero

private theorem f2s2_zero_mem (d : Int) : f2s2IsHomog d (groupAlg f2Ring sym2Group).zero := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | Int.ofNat (_ + 3) => rfl
  | Int.negSucc _ => rfl

private theorem f2s2_mul_zero_left (y : (groupAlg f2Ring sym2Group).Carrier) :
    (groupAlg f2Ring sym2Group).mul (groupAlg f2Ring sym2Group).zero y =
      (groupAlg f2Ring sym2Group).zero := by
  funext g
  rcases perm2_cases g with rfl | rfl
  · rw [f2s2_mul_id]; rfl
  · rw [f2s2_mul_swap]; rfl

private theorem f2s2_mul_zero_right (x : (groupAlg f2Ring sym2Group).Carrier) :
    (groupAlg f2Ring sym2Group).mul x (groupAlg f2Ring sym2Group).zero =
      (groupAlg f2Ring sym2Group).zero := by
  funext g
  rcases perm2_cases g with rfl | rfl
  · rw [f2s2_mul_id]
    change xor (and (x sym2Id) false) (and (x sym2Swap) false) = false
    cases x sym2Id <;> cases x sym2Swap <;> rfl
  · rw [f2s2_mul_swap]
    change xor (and (x sym2Id) false) (and (x sym2Swap) false) = false
    cases x sym2Id <;> cases x sym2Swap <;> rfl

private def f2s2Grading : ZGrading (groupAlg f2Ring sym2Group) where
  isHomog := f2s2IsHomog
  zero_mem := f2s2_zero_mem
  add_mem d x y hx hy := by
    match d with
    | 0 =>
      show xor (x sym2Swap) (y sym2Swap) = false
      rw [hx, hy]; rfl
    | 1 =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hx0, hy0]; funext g; rfl
    | 2 =>
      show xor (x sym2Id) (y sym2Id) = xor (x sym2Swap) (y sym2Swap)
      rw [hx, hy]
    | Int.ofNat (_ + 3) =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hx0, hy0]; funext g; rfl
    | Int.negSucc _ =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hx0, hy0]; funext g; rfl
  smul_mem d r x hx := by
    match d with
    | 0 =>
      show and r (x sym2Swap) = false
      rw [hx]; cases r <;> rfl
    | 1 =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; show and r false = false; cases r <;> rfl
    | 2 =>
      show and r (x sym2Id) = and r (x sym2Swap)
      rw [hx]
    | Int.ofNat (_ + 3) =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; show and r false = false; cases r <;> rfl
    | Int.negSucc _ =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; show and r false = false; cases r <;> rfl
  one_mem := by
    change (@ite _ (sym2Swap = sym2Id) (sym2Group.decEq sym2Swap sym2Id) true false) = false
    have hne : sym2Swap ≠ sym2Id := sym2_ne.symm
    simp [hne]
  mul_mem d e x y hx hy := by
    match d, e with
    | 0, 0 =>
      show (groupAlg f2Ring sym2Group).mul x y sym2Swap = false
      rw [f2s2_mul_swap, hx, hy]
      cases x sym2Id <;> cases y sym2Id <;> rfl
    | 0, 2 =>
      show (groupAlg f2Ring sym2Group).mul x y sym2Id = (groupAlg f2Ring sym2Group).mul x y sym2Swap
      rw [f2s2_mul_id, f2s2_mul_swap, hx, hy]
    | 2, 0 =>
      show (groupAlg f2Ring sym2Group).mul x y sym2Id = (groupAlg f2Ring sym2Group).mul x y sym2Swap
      rw [f2s2_mul_id, f2s2_mul_swap, hx, hy]
      cases x sym2Swap <;> cases y sym2Id <;> rfl
    | 2, 2 =>
      show (groupAlg f2Ring sym2Group).mul x y = (groupAlg f2Ring sym2Group).zero
      funext g
      rcases perm2_cases g with rfl | rfl
      · rw [f2s2_mul_id, hx, hy]
        cases x sym2Swap <;> cases y sym2Swap <;> rfl
      · rw [f2s2_mul_swap, hx, hy]
        cases x sym2Swap <;> cases y sym2Swap <;> rfl
    | 1, _ =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0, f2s2_mul_zero_left]; exact f2s2_zero_mem _
    | Int.ofNat (_ + 3), _ =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0, f2s2_mul_zero_left]; exact f2s2_zero_mem _
    | Int.negSucc _, _ =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0, f2s2_mul_zero_left]; exact f2s2_zero_mem _
    | 0, 1 =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
    | 2, 1 =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
    | 0, Int.ofNat (_ + 3) =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
    | 2, Int.ofNat (_ + 3) =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
    | 0, Int.negSucc _ =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
    | 2, Int.negSucc _ =>
      have hy0 : y = (groupAlg f2Ring sym2Group).zero := hy
      rw [hy0, f2s2_mul_zero_right]; exact f2s2_zero_mem _
  decomp x d :=
    match d with
    | 0 => fun g => @ite _ (g = sym2Id) (sym2Group.decEq g sym2Id) (xor (x sym2Id) (x sym2Swap)) false
    | 2 => fun _ => x sym2Swap
    | _ => (groupAlg f2Ring sym2Group).zero
  support _ := [0, 2]
  decomp_mem x d := by
    match d with
    | 0 =>
      show (@ite _ (sym2Swap = sym2Id) (sym2Group.decEq sym2Swap sym2Id) (xor (x sym2Id) (x sym2Swap)) false) = false
      have hne : sym2Swap ≠ sym2Id := sym2_ne.symm
      simp [hne]
    | 1 => rfl
    | 2 => rfl
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl
  decomp_sum x := by
    funext g
    rcases perm2_cases g with rfl | rfl
    · show xor (@ite _ (sym2Id = sym2Id) (sym2Group.decEq sym2Id sym2Id) (xor (x sym2Id) (x sym2Swap)) false)
        (xor (x sym2Swap) false) = x sym2Id
      simp only [ite_true]
      cases x sym2Id <;> cases x sym2Swap <;> rfl
    · show xor (@ite _ (sym2Swap = sym2Id) (sym2Group.decEq sym2Swap sym2Id) (xor (x sym2Id) (x sym2Swap)) false)
        (xor (x sym2Swap) false) = x sym2Swap
      have hne : sym2Swap ≠ sym2Id := sym2_ne.symm
      simp only [hne, ite_false]
      cases x sym2Swap <;> rfl
  decomp_homog_eq d x hx := by
    match d with
    | 0 =>
      funext g
      rcases perm2_cases g with rfl | rfl
      · show (@ite _ (sym2Id = sym2Id) (sym2Group.decEq sym2Id sym2Id) (xor (x sym2Id) (x sym2Swap)) false) = x sym2Id
        simp only [ite_true]
        rw [hx]; cases x sym2Id <;> rfl
      · show (@ite _ (sym2Swap = sym2Id) (sym2Group.decEq sym2Swap sym2Id) (xor (x sym2Id) (x sym2Swap)) false) = x sym2Swap
        have hne : sym2Swap ≠ sym2Id := sym2_ne.symm
        simp only [hne, ite_false]
        exact hx.symm
    | 1 => exact hx.symm
    | 2 =>
      funext g
      rcases perm2_cases g with rfl | rfl
      · exact hx.symm
      · rfl
    | Int.ofNat (_ + 3) => exact hx.symm
    | Int.negSucc _ => exact hx.symm
  decomp_homog_ne d e x hx hed := by
    match d, e with
    | 0, 0 => exact False.elim (hed rfl)
    | 2, 2 => exact False.elim (hed rfl)
    | 0, 2 => funext _; exact hx
    | 2, 0 =>
      funext g
      rcases perm2_cases g with rfl | rfl
      · show (@ite _ (sym2Id = sym2Id) (sym2Group.decEq sym2Id sym2Id) (xor (x sym2Id) (x sym2Swap)) false) = false
        simp only [ite_true]
        rw [hx]; cases x sym2Swap <;> rfl
      · show (@ite _ (sym2Swap = sym2Id) (sym2Group.decEq sym2Swap sym2Id) (xor (x sym2Id) (x sym2Swap)) false) = false
        have hne : sym2Swap ≠ sym2Id := sym2_ne.symm
        simp [hne]
    | 0, 1 => rfl
    | 0, Int.ofNat (_ + 3) => rfl
    | 0, Int.negSucc _ => rfl
    | 2, 1 => rfl
    | 2, Int.ofNat (_ + 3) => rfl
    | 2, Int.negSucc _ => rfl
    | 1, 0 =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; rcases perm2_cases g with rfl | rfl <;> simp [groupAlg, f2Ring]
    | 1, 2 => rw [hx]; rfl
    | 1, 1 => exact False.elim (hed rfl)
    | 1, Int.ofNat (_ + 3) => rfl
    | 1, Int.negSucc _ => rfl
    | Int.ofNat (_ + 3), 0 =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; rcases perm2_cases g with rfl | rfl <;> simp [groupAlg, f2Ring]
    | Int.ofNat (_ + 3), 2 => rw [hx]; rfl
    | Int.ofNat (_ + 3), 1 => rfl
    | Int.ofNat (_ + 3), Int.ofNat (_ + 3) => rfl
    | Int.ofNat (_ + 3), Int.negSucc _ => rfl
    | Int.negSucc _, 0 =>
      have hx0 : x = (groupAlg f2Ring sym2Group).zero := hx
      rw [hx0]; funext g; rcases perm2_cases g with rfl | rfl <;> simp [groupAlg, f2Ring]
    | Int.negSucc _, 2 => rw [hx]; rfl
    | Int.negSucc _, 1 => rfl
    | Int.negSucc _, Int.ofNat (_ + 3) => rfl
    | Int.negSucc _, Int.negSucc _ => rfl

private theorem part1 :
    ∃ G : ZGrading (groupAlg f2Ring sym2Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 (groupBasis f2Ring sym2Group sym2Id) ∧
      G.isHomog 2 ((groupAlg f2Ring sym2Group).add
        (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap)) ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym2Group sym2Swap) := by
  refine ⟨f2s2Grading, ?_, ?_, ?_, ?_⟩
  · let y := (groupAlg f2Ring sym2Group).add
      (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap)
    refine ⟨2, y, by omega, ?_, ?_⟩
    · show xor (groupBasis f2Ring sym2Group sym2Id sym2Id) (groupBasis f2Ring sym2Group sym2Swap sym2Id) =
        xor (groupBasis f2Ring sym2Group sym2Id sym2Swap) (groupBasis f2Ring sym2Group sym2Swap sym2Swap)
      rw [groupBasis_self f2Ring sym2Group sym2Id, groupBasis_self f2Ring sym2Group sym2Swap,
        groupBasis_ne f2Ring sym2Group sym2_ne, groupBasis_ne f2Ring sym2Group sym2_ne.symm]
      rfl
    · intro h0
      have h : xor (groupBasis f2Ring sym2Group sym2Id sym2Id)
          (groupBasis f2Ring sym2Group sym2Swap sym2Id) = false := congrFun h0 sym2Id
      rw [groupBasis_self f2Ring sym2Group sym2Id, groupBasis_ne f2Ring sym2Group sym2_ne] at h
      cases h
  · show groupBasis f2Ring sym2Group sym2Id sym2Swap = false
    exact groupBasis_ne f2Ring sym2Group sym2_ne.symm
  · show xor (groupBasis f2Ring sym2Group sym2Id sym2Id) (groupBasis f2Ring sym2Group sym2Swap sym2Id) =
      xor (groupBasis f2Ring sym2Group sym2Id sym2Swap) (groupBasis f2Ring sym2Group sym2Swap sym2Swap)
    rw [groupBasis_self f2Ring sym2Group sym2Id, groupBasis_self f2Ring sym2Group sym2Swap,
      groupBasis_ne f2Ring sym2Group sym2_ne, groupBasis_ne f2Ring sym2Group sym2_ne.symm]
    rfl
  · rintro ⟨d, hd⟩
    match d with
    | 0 =>
      have h : groupBasis f2Ring sym2Group sym2Swap sym2Swap = false := hd
      rw [groupBasis_self f2Ring sym2Group sym2Swap] at h
      cases h
    | 2 =>
      have h : groupBasis f2Ring sym2Group sym2Swap sym2Id =
          groupBasis f2Ring sym2Group sym2Swap sym2Swap := hd
      rw [groupBasis_self f2Ring sym2Group sym2Swap, groupBasis_ne f2Ring sym2Group sym2_ne] at h
      cases h
    | 1 =>
      have h : groupBasis f2Ring sym2Group sym2Swap sym2Swap = false := congrFun hd sym2Swap
      rw [groupBasis_self f2Ring sym2Group sym2Swap] at h
      cases h
    | Int.ofNat (_ + 3) =>
      have h : groupBasis f2Ring sym2Group sym2Swap sym2Swap = false := congrFun hd sym2Swap
      rw [groupBasis_self f2Ring sym2Group sym2Swap] at h
      cases h
    | Int.negSucc _ =>
      have h : groupBasis f2Ring sym2Group sym2Swap sym2Swap = false := congrFun hd sym2Swap
      rw [groupBasis_self f2Ring sym2Group sym2Swap] at h
      cases h

/-! ### Section 3: Part 2 — Explicit Brundan-Kleshchev grading on `F_2[S_3]` -/

private def f2s3OddSum (x : (groupAlg f2Ring sym3Group).Carrier) : Bool :=
  xor (x sym3S1) (xor (x sym3S2) (x sym3S3))

private def f2s3EvenSum (x : (groupAlg f2Ring sym3Group).Carrier) : Bool :=
  xor (x sym3Id) (xor (x sym3C) (x sym3C2))

private theorem s3_table :
    Perm.comp (Perm.inv sym3Id) sym3Id = sym3Id ∧
    Perm.comp (Perm.inv sym3S1) sym3Id = sym3S1 ∧
    Perm.comp (Perm.inv sym3S2) sym3Id = sym3S2 ∧
    Perm.comp (Perm.inv sym3C) sym3Id = sym3C2 ∧
    Perm.comp (Perm.inv sym3C2) sym3Id = sym3C ∧
    Perm.comp (Perm.inv sym3S3) sym3Id = sym3S3 ∧
    Perm.comp (Perm.inv sym3Id) sym3S1 = sym3S1 ∧
    Perm.comp (Perm.inv sym3S1) sym3S1 = sym3Id ∧
    Perm.comp (Perm.inv sym3S2) sym3S1 = sym3C2 ∧
    Perm.comp (Perm.inv sym3C) sym3S1 = sym3S2 ∧
    Perm.comp (Perm.inv sym3C2) sym3S1 = sym3S3 ∧
    Perm.comp (Perm.inv sym3S3) sym3S1 = sym3C ∧
    Perm.comp (Perm.inv sym3Id) sym3S2 = sym3S2 ∧
    Perm.comp (Perm.inv sym3S1) sym3S2 = sym3C ∧
    Perm.comp (Perm.inv sym3S2) sym3S2 = sym3Id ∧
    Perm.comp (Perm.inv sym3C) sym3S2 = sym3S3 ∧
    Perm.comp (Perm.inv sym3C2) sym3S2 = sym3S1 ∧
    Perm.comp (Perm.inv sym3S3) sym3S2 = sym3C2 ∧
    Perm.comp (Perm.inv sym3Id) sym3C = sym3C ∧
    Perm.comp (Perm.inv sym3S1) sym3C = sym3S2 ∧
    Perm.comp (Perm.inv sym3S2) sym3C = sym3S3 ∧
    Perm.comp (Perm.inv sym3C) sym3C = sym3Id ∧
    Perm.comp (Perm.inv sym3C2) sym3C = sym3C2 ∧
    Perm.comp (Perm.inv sym3S3) sym3C = sym3S1 ∧
    Perm.comp (Perm.inv sym3Id) sym3C2 = sym3C2 ∧
    Perm.comp (Perm.inv sym3S1) sym3C2 = sym3S3 ∧
    Perm.comp (Perm.inv sym3S2) sym3C2 = sym3S1 ∧
    Perm.comp (Perm.inv sym3C) sym3C2 = sym3C ∧
    Perm.comp (Perm.inv sym3C2) sym3C2 = sym3Id ∧
    Perm.comp (Perm.inv sym3S3) sym3C2 = sym3S2 ∧
    Perm.comp (Perm.inv sym3Id) sym3S3 = sym3S3 ∧
    Perm.comp (Perm.inv sym3S1) sym3S3 = sym3C2 ∧
    Perm.comp (Perm.inv sym3S2) sym3S3 = sym3C ∧
    Perm.comp (Perm.inv sym3C) sym3S3 = sym3S1 ∧
    Perm.comp (Perm.inv sym3C2) sym3S3 = sym3S2 ∧
    Perm.comp (Perm.inv sym3S3) sym3S3 = sym3Id := by
  refine ⟨permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide),
    permExt (by decide), permExt (by decide), permExt (by decide)⟩

private theorem bool_xor_add_eq (a b c d e f : Bool) :
    xor a (xor b (xor c (xor d (xor e (xor f false))))) =
      xor a (xor b (xor c (xor d (xor e f)))) := by
  cases f <;> rfl

private theorem f2s3_oddSum_mul (x y : (groupAlg f2Ring sym3Group).Carrier) :
    f2s3OddSum ((groupAlg f2Ring sym3Group).mul x y) =
      xor (and (f2s3EvenSum x) (f2s3OddSum y)) (and (f2s3OddSum x) (f2s3EvenSum y)) := by
  have t := s3_table
  dsimp only [f2s3OddSum, f2s3EvenSum, groupAlg, sym3Group, ringListSum, List.map, f2Ring]
  rw [t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  generalize x sym3Id = a0; generalize x sym3S1 = a1; generalize x sym3S2 = a2
  generalize x sym3C = a3; generalize x sym3C2 = a4; generalize x sym3S3 = a5
  generalize y sym3Id = b0; generalize y sym3S1 = b1; generalize y sym3S2 = b2
  generalize y sym3C = b3; generalize y sym3C2 = b4; generalize y sym3S3 = b5
  -- Prove by pairing terms via ring over Z (or Bool algebra)
  have hba : ∀ u v w : Bool, xor (and u v) (and u w) = and u (xor v w) := by decide
  have hbr : ∀ u v w : Bool, xor (and u w) (and v w) = and (xor u v) w := by decide
  have h1 : ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : Bool,
      xor (xor x1 (xor y1 (xor z1 (xor x2 (xor y2 (xor z2 false))))))
        (xor (xor x3 (xor y3 (xor z3 (xor x1 (xor y1 (xor z1 false)))))) false) =
      xor x2 (xor y2 (xor z2 (xor x3 (xor y3 z3)))) := by decide
  -- Simple direct proof using Bool commutativity/associativity:
  -- Both sides are multilinear in (a0..a5) and (b0..b5).
  -- Group by (a0, a3, a4) and (a1, a2, a5):
  have hrearr : ∀ u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : Bool,
      xor (xor u0 (xor u1 (xor u2 (xor u3 (xor u4 (xor u5 false))))))
        (xor (xor v0 (xor v1 (xor v2 (xor v3 (xor v4 (xor v5 false))))))
          (xor w0 (xor w1 (xor w2 (xor w3 (xor w4 (xor w5 false))))))) =
      xor (xor u0 (xor v0 w0))
        (xor (xor u1 (xor v1 w1))
          (xor (xor u2 (xor v2 w2))
            (xor (xor u3 (xor v3 w3))
              (xor (xor u4 (xor v4 w4)) (xor u5 (xor v5 w5)))))) := by
    intro u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5
    have hassoc : ∀ p q r : Bool, xor (xor p q) r = xor p (xor q r) := by decide
    have hcomm : ∀ p q : Bool, xor p q = xor q p := by decide
    have hfalse : ∀ p : Bool, xor p false = p := by decide
    simp only [hfalse]
    -- Reduce to 6-way swap via 3-way swap:
    have hswap : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
    calc xor (xor u0 (xor u1 (xor u2 (xor u3 (xor u4 u5)))))
          (xor (xor v0 (xor v1 (xor v2 (xor v3 (xor v4 v5)))))
               (xor w0 (xor w1 (xor w2 (xor w3 (xor w4 w5))))))
        = xor (xor u0 (xor u1 (xor u2 (xor u3 (xor u4 u5)))))
            (xor (xor v0 w0) (xor (xor v1 w1) (xor (xor v2 w2) (xor (xor v3 w3) (xor (xor v4 w4) (xor v5 w5)))))) := by
          congr 1
          rw [hswap v0 _ w0 _, hswap v1 _ w1 _, hswap v2 _ w2 _, hswap v3 _ w3 _, hswap v4 v5 w4 w5]
      _ = xor (xor u0 (xor v0 w0))
            (xor (xor u1 (xor v1 w1))
              (xor (xor u2 (xor v2 w2))
                (xor (xor u3 (xor v3 w3))
                  (xor (xor u4 (xor v4 w4)) (xor u5 (xor v5 w5)))))) := by
          rw [hswap u0 _ (xor v0 w0) _, hswap u1 _ (xor v1 w1) _, hswap u2 _ (xor v2 w2) _,
            hswap u3 _ (xor v3 w3) _, hswap u4 u5 (xor v4 w4) (xor v5 w5)]
  rw [hrearr]
  have hf3 : ∀ p q r s : Bool, xor (and p q) (xor (and p r) (and p s)) = and p (xor q (xor r s)) := by decide
  rw [hf3 a0 b1 b2 b5, hf3 a1 b0 b3 b4, hf3 a2 b4 b0 b3, hf3 a3 b2 b5 b1, hf3 a4 b5 b1 b2, hf3 a5 b3 b4 b0]
  have he1 : xor b0 (xor b3 b4) = xor b0 (xor b3 b4) := rfl
  have he2 : xor b4 (xor b0 b3) = xor b0 (xor b3 b4) := by cases b0 <;> cases b3 <;> cases b4 <;> rfl
  have he3 : xor b3 (xor b4 b0) = xor b0 (xor b3 b4) := by cases b0 <;> cases b3 <;> cases b4 <;> rfl
  have ho2 : xor b2 (xor b5 b1) = xor b1 (xor b2 b5) := by cases b1 <;> cases b2 <;> cases b5 <;> rfl
  have ho3 : xor b5 (xor b1 b2) = xor b1 (xor b2 b5) := by cases b1 <;> cases b2 <;> cases b5 <;> rfl
  rw [he2, he3, ho2, ho3]
  generalize xor b1 (xor b2 b5) = O
  generalize xor b0 (xor b3 b4) = E
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases O <;> cases E <;> rfl

private theorem f2s3_mul_const_left (c : Bool) (y : (groupAlg f2Ring sym3Group).Carrier)
    (g : Perm 3) :
    (groupAlg f2Ring sym3Group).mul (fun _ => c) y g =
      and c (xor (f2s3EvenSum y) (f2s3OddSum y)) := by
  have t := s3_table
  rcases perm3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [f2s3EvenSum, f2s3OddSum, groupAlg, sym3Group, ringListSum, List.map, f2Ring]
    try rw [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1]
    try rw [t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1]
    try rw [t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    try rw [t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    try rw [t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    try rw [t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    generalize y sym3Id = b0; generalize y sym3S1 = b1; generalize y sym3S2 = b2
    generalize y sym3C = b3; generalize y sym3C2 = b4; generalize y sym3S3 = b5
    cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private theorem f2s3_mul_const_right (x : (groupAlg f2Ring sym3Group).Carrier) (c : Bool)
    (g : Perm 3) :
    (groupAlg f2Ring sym3Group).mul x (fun _ => c) g =
      and (xor (f2s3EvenSum x) (f2s3OddSum x)) c := by
  dsimp only [f2s3EvenSum, f2s3OddSum, groupAlg, sym3Group, ringListSum, List.map, f2Ring]
  generalize x sym3Id = a0; generalize x sym3S1 = a1; generalize x sym3S2 = a2
  generalize x sym3C = a3; generalize x sym3C2 = a4; generalize x sym3S3 = a5
  cases c <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl

private def f2s3IsHomog (d : Int) (x : (groupAlg f2Ring sym3Group).Carrier) : Prop :=
  match d with
  | 0 => f2s3OddSum x = false
  | 2 => ∀ g : Perm 3, x g = x sym3Id
  | _ => x = (groupAlg f2Ring sym3Group).zero

private theorem f2s3_zero_mem (d : Int) : f2s3IsHomog d (groupAlg f2Ring sym3Group).zero := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => intro _; rfl
  | Int.ofNat (_ + 3) => rfl
  | Int.negSucc _ => rfl

private theorem f2s3_mul_zero_left (y : (groupAlg f2Ring sym3Group).Carrier) :
    (groupAlg f2Ring sym3Group).mul (groupAlg f2Ring sym3Group).zero y =
      (groupAlg f2Ring sym3Group).zero := by
  funext g
  exact f2s3_mul_const_left false y g

private theorem f2s3_mul_zero_right (x : (groupAlg f2Ring sym3Group).Carrier) :
    (groupAlg f2Ring sym3Group).mul x (groupAlg f2Ring sym3Group).zero =
      (groupAlg f2Ring sym3Group).zero := by
  funext g
  exact (f2s3_mul_const_right x false g).trans (by cases xor (f2s3EvenSum x) (f2s3OddSum x) <;> rfl)

private def f2s3Grading : ZGrading (groupAlg f2Ring sym3Group) where
  isHomog := f2s3IsHomog
  zero_mem := f2s3_zero_mem
  add_mem d x y hx hy := by
    match d with
    | 0 =>
      show xor (xor (x sym3S1) (y sym3S1))
        (xor (xor (x sym3S2) (y sym3S2)) (xor (x sym3S3) (y sym3S3))) = false
      have hx' : xor (x sym3S1) (xor (x sym3S2) (x sym3S3)) = false := hx
      have hy' : xor (y sym3S1) (xor (y sym3S2) (y sym3S3)) = false := hy
      generalize x sym3S1 = a1 at hx' ⊢; generalize x sym3S2 = a2 at hx' ⊢; generalize x sym3S3 = a3 at hx' ⊢
      generalize y sym3S1 = b1 at hy' ⊢; generalize y sym3S2 = b2 at hy' ⊢; generalize y sym3S3 = b3 at hy' ⊢
      cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp at hx' hy' ⊢
    | 1 =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hx0, hy0]; funext _; rfl
    | 2 =>
      intro g
      show xor (x g) (y g) = xor (x sym3Id) (y sym3Id)
      rw [hx g, hy g]
    | Int.ofNat (_ + 3) =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hx0, hy0]; funext _; rfl
    | Int.negSucc _ =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hx0, hy0]; funext _; rfl
  smul_mem d r x hx := by
    match d with
    | 0 =>
      show xor (and r (x sym3S1)) (xor (and r (x sym3S2)) (and r (x sym3S3))) = false
      have hx' : xor (x sym3S1) (xor (x sym3S2) (x sym3S3)) = false := hx
      cases r
      · rfl
      · exact hx'
    | 1 =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0]; funext _; show and r false = false; cases r <;> rfl
    | 2 =>
      intro g
      show and r (x g) = and r (x sym3Id)
      rw [hx g]
    | Int.ofNat (_ + 3) =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0]; funext _; show and r false = false; cases r <;> rfl
    | Int.negSucc _ =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0]; funext _; show and r false = false; cases r <;> rfl
  one_mem := by
    have h1 : sym3S1 ≠ sym3Id := fun h => by
      have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
    have h2 : sym3S2 ≠ sym3Id := fun h => by
      have := congrArg (fun p => p.toFun ⟨1, by omega⟩) h; cases this
    have h3 : sym3S3 ≠ sym3Id := fun h => by
      have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
    change xor (@ite _ (sym3S1 = sym3Id) (sym3Group.decEq _ _) true false)
      (xor (@ite _ (sym3S2 = sym3Id) (sym3Group.decEq _ _) true false)
        (@ite _ (sym3S3 = sym3Id) (sym3Group.decEq _ _) true false)) = false
    simp [h1, h2, h3]
  mul_mem d e x y hx hy := by
    match d, e with
    | 0, 0 =>
      show f2s3OddSum ((groupAlg f2Ring sym3Group).mul x y) = false
      rw [f2s3_oddSum_mul, hx, hy]
      cases f2s3EvenSum x <;> cases f2s3EvenSum y <;> rfl
    | 0, 2 =>
      have hyc : y = fun _ => y sym3Id := funext hy
      intro g
      show (groupAlg f2Ring sym3Group).mul x y g = (groupAlg f2Ring sym3Group).mul x y sym3Id
      rw [hyc]
      exact (f2s3_mul_const_right x (y sym3Id) g).trans
        (f2s3_mul_const_right x (y sym3Id) sym3Id).symm
    | 2, 0 =>
      have hxc : x = fun _ => x sym3Id := funext hx
      intro g
      show (groupAlg f2Ring sym3Group).mul x y g = (groupAlg f2Ring sym3Group).mul x y sym3Id
      rw [hxc]
      exact (f2s3_mul_const_left (x sym3Id) y g).trans
        (f2s3_mul_const_left (x sym3Id) y sym3Id).symm
    | 2, 2 =>
      have hxc : x = fun _ => x sym3Id := funext hx
      have hyc : y = fun _ => y sym3Id := funext hy
      show (groupAlg f2Ring sym3Group).mul x y = (groupAlg f2Ring sym3Group).zero
      funext g
      rw [hxc, hyc]
      refine (f2s3_mul_const_left (x sym3Id) (fun _ => y sym3Id) g).trans ?_
      dsimp only [f2s3EvenSum, f2s3OddSum]
      cases x sym3Id <;> cases y sym3Id <;> rfl
    | 1, _ =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0, f2s3_mul_zero_left]; exact f2s3_zero_mem _
    | Int.ofNat (_ + 3), _ =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0, f2s3_mul_zero_left]; exact f2s3_zero_mem _
    | Int.negSucc _, _ =>
      have hx0 : x = (groupAlg f2Ring sym3Group).zero := hx
      rw [hx0, f2s3_mul_zero_left]; exact f2s3_zero_mem _
    | 0, 1 =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
    | 2, 1 =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
    | 0, Int.ofNat (_ + 3) =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
    | 2, Int.ofNat (_ + 3) =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
    | 0, Int.negSucc _ =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
    | 2, Int.negSucc _ =>
      have hy0 : y = (groupAlg f2Ring sym3Group).zero := hy
      rw [hy0, f2s3_mul_zero_right]; exact f2s3_zero_mem _
  decomp x d :=
    match d with
    | 0 => fun g => xor (x g) (f2s3OddSum x)
    | 2 => fun _ => f2s3OddSum x
    | _ => (groupAlg f2Ring sym3Group).zero
  support _ := [0, 2]
  decomp_mem x d := by
    match d with
    | 0 =>
      show xor (xor (x sym3S1) (f2s3OddSum x))
        (xor (xor (x sym3S2) (f2s3OddSum x)) (xor (x sym3S3) (f2s3OddSum x))) = false
      dsimp only [f2s3OddSum]
      cases x sym3S1 <;> cases x sym3S2 <;> cases x sym3S3 <;> rfl
    | 1 => rfl
    | 2 => intro _; rfl
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl
  decomp_sum x := by
    funext g
    show xor (xor (x g) (f2s3OddSum x)) (xor (f2s3OddSum x) false) = x g
    cases x g <;> cases f2s3OddSum x <;> rfl
  decomp_homog_eq d x hx := by
    match d with
    | 0 =>
      funext g
      show xor (x g) (f2s3OddSum x) = x g
      rw [hx]; cases x g <;> rfl
    | 1 => exact hx.symm
    | 2 =>
      funext g
      show f2s3OddSum x = x g
      dsimp only [f2s3OddSum]
      rw [hx sym3S1, hx sym3S2, hx sym3S3, hx g]
      cases x sym3Id <;> rfl
    | Int.ofNat (_ + 3) => exact hx.symm
    | Int.negSucc _ => exact hx.symm
  decomp_homog_ne d e x hx hed := by
    match d, e with
    | 0, 0 => exact False.elim (hed rfl)
    | 2, 2 => exact False.elim (hed rfl)
    | 0, 2 => funext _; exact hx
    | 2, 0 =>
      funext g
      show xor (x g) (f2s3OddSum x) = false
      dsimp only [f2s3OddSum]
      rw [hx sym3S1, hx sym3S2, hx sym3S3, hx g]
      cases x sym3Id <;> rfl
    | 0, 1 => rfl
    | 0, Int.ofNat (_ + 3) => rfl
    | 0, Int.negSucc _ => rfl
    | 2, 1 => rfl
    | 2, Int.ofNat (_ + 3) => rfl
    | 2, Int.negSucc _ => rfl
    | 1, 0 => rw [hx]; rfl
    | 1, 2 => rw [hx]; rfl
    | 1, 1 => exact False.elim (hed rfl)
    | 1, Int.ofNat (_ + 3) => rfl
    | 1, Int.negSucc _ => rfl
    | Int.ofNat (_ + 3), 0 => rw [hx]; rfl
    | Int.ofNat (_ + 3), 2 => rw [hx]; rfl
    | Int.ofNat (_ + 3), 1 => rfl
    | Int.ofNat (_ + 3), Int.ofNat (_ + 3) => rfl
    | Int.ofNat (_ + 3), Int.negSucc _ => rfl
    | Int.negSucc _, 0 => rw [hx]; rfl
    | Int.negSucc _, 2 => rw [hx]; rfl
    | Int.negSucc _, 1 => rfl
    | Int.negSucc _, Int.ofNat (_ + 3) => rfl
    | Int.negSucc _, Int.negSucc _ => rfl

private theorem s3_distinct_01 : sym3S1 ≠ sym3Id := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_20 : sym3S2 ≠ sym3Id := fun h => by
  have := congrArg (fun p => p.toFun ⟨1, by omega⟩) h; cases this
private theorem s3_distinct_30 : sym3S3 ≠ sym3Id := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_1c : sym3S1 ≠ sym3C := fun h => by
  have := congrArg (fun p => p.toFun ⟨1, by omega⟩) h; cases this
private theorem s3_distinct_2c : sym3S2 ≠ sym3C := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_3c : sym3S3 ≠ sym3C := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_1c2 : sym3S1 ≠ sym3C2 := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_2c2 : sym3S2 ≠ sym3C2 := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_3c2 : sym3S3 ≠ sym3C2 := fun h => by
  have := congrArg (fun p => p.toFun ⟨1, by omega⟩) h; cases this
private theorem s3_distinct_21 : sym3S2 ≠ sym3S1 := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_distinct_31 : sym3S3 ≠ sym3S1 := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this

private theorem part2 :
    ∃ G : ZGrading (groupAlg f2Ring sym3Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 ((groupAlg f2Ring sym3Group).add
        (groupBasis f2Ring sym3Group sym3Id)
        ((groupAlg f2Ring sym3Group).add
          (groupBasis f2Ring sym3Group sym3C) (groupBasis f2Ring sym3Group sym3C2))) ∧
      G.isHomog 2 (groupSumAll f2Ring sym3Group) ∧
      groupSumAll f2Ring sym3Group ≠ (groupAlg f2Ring sym3Group).zero ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym3Group sym3S1) := by
  have hsum_ne : groupSumAll f2Ring sym3Group ≠ (groupAlg f2Ring sym3Group).zero := by
    intro h
    have h0 := congrFun h sym3Id
    cases h0
  refine ⟨f2s3Grading, ⟨2, groupSumAll f2Ring sym3Group, by omega, fun _ => rfl, hsum_ne⟩,
    ?_, fun _ => rfl, hsum_ne, ?_⟩
  · show xor (xor (groupBasis f2Ring sym3Group sym3Id sym3S1)
          (xor (groupBasis f2Ring sym3Group sym3C sym3S1) (groupBasis f2Ring sym3Group sym3C2 sym3S1)))
        (xor (xor (groupBasis f2Ring sym3Group sym3Id sym3S2)
            (xor (groupBasis f2Ring sym3Group sym3C sym3S2) (groupBasis f2Ring sym3Group sym3C2 sym3S2)))
          (xor (groupBasis f2Ring sym3Group sym3Id sym3S3)
            (xor (groupBasis f2Ring sym3Group sym3C sym3S3) (groupBasis f2Ring sym3Group sym3C2 sym3S3)))) = false
    rw [groupBasis_ne f2Ring sym3Group s3_distinct_01, groupBasis_ne f2Ring sym3Group s3_distinct_1c,
      groupBasis_ne f2Ring sym3Group s3_distinct_1c2, groupBasis_ne f2Ring sym3Group s3_distinct_20,
      groupBasis_ne f2Ring sym3Group s3_distinct_2c, groupBasis_ne f2Ring sym3Group s3_distinct_2c2,
      groupBasis_ne f2Ring sym3Group s3_distinct_30, groupBasis_ne f2Ring sym3Group s3_distinct_3c,
      groupBasis_ne f2Ring sym3Group s3_distinct_3c2]
    rfl
  · rintro ⟨d, hd⟩
    match d with
    | 0 =>
      have h : xor (groupBasis f2Ring sym3Group sym3S1 sym3S1)
          (xor (groupBasis f2Ring sym3Group sym3S1 sym3S2) (groupBasis f2Ring sym3Group sym3S1 sym3S3)) = false := hd
      rw [groupBasis_self f2Ring sym3Group sym3S1, groupBasis_ne f2Ring sym3Group s3_distinct_21,
        groupBasis_ne f2Ring sym3Group s3_distinct_31] at h
      cases h
    | 2 =>
      have h : groupBasis f2Ring sym3Group sym3S1 sym3S1 =
          groupBasis f2Ring sym3Group sym3S1 sym3Id := hd sym3S1
      rw [groupBasis_self f2Ring sym3Group sym3S1, groupBasis_ne f2Ring sym3Group s3_distinct_01.symm] at h
      cases h
    | 1 =>
      have h : groupBasis f2Ring sym3Group sym3S1 sym3S1 = false := congrFun hd sym3S1
      rw [groupBasis_self f2Ring sym3Group sym3S1] at h
      cases h
    | Int.ofNat (_ + 3) =>
      have h : groupBasis f2Ring sym3Group sym3S1 sym3S1 = false := congrFun hd sym3S1
      rw [groupBasis_self f2Ring sym3Group sym3S1] at h
      cases h
    | Int.negSucc _ =>
      have h : groupBasis f2Ring sym3Group sym3S1 sym3S1 = false := congrFun hd sym3S1
      rw [groupBasis_self f2Ring sym3Group sym3S1] at h
      cases h

/-! ### Section 4: Part 3 — Explicit KLR / Brundan-Kleshchev isomorphism `F_3[S_3] ~= quiverAlgF3` -/

private theorem mod3_add_l (a b : Nat) : (a % 3 + b) % 3 = (a + b) % 3 := by omega
private theorem mod3_add_r (a b : Nat) : (a + b % 3) % 3 = (a + b) % 3 := by omega
private theorem mod3_mul_l (a b : Nat) : (a % 3 * b) % 3 = (a * b) % 3 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem mod3_mul_r (a b : Nat) : (a * (b % 3)) % 3 = (a * b) % 3 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def phiF3S3 (x : (groupAlg f3Ring sym3Group).Carrier) : QuiverElemF3 where
  c0 := ⟨((x sym3Id).val + (x sym3S1).val + (x sym3S2).val + (x sym3C).val +
      (x sym3C2).val + (x sym3S3).val) % 3, by omega⟩
  c1 := ⟨((x sym3Id).val + 2 * (x sym3S1).val + 2 * (x sym3S2).val + (x sym3C).val +
      (x sym3C2).val + 2 * (x sym3S3).val) % 3, by omega⟩
  ca := ⟨((x sym3S2).val + 2 * (x sym3C).val + (x sym3C2).val + 2 * (x sym3S3).val) % 3, by omega⟩
  cb := ⟨((x sym3S2).val + (x sym3C).val + 2 * (x sym3C2).val + 2 * (x sym3S3).val) % 3, by omega⟩
  cab := ⟨(2 * (x sym3S2).val + (x sym3C).val + (x sym3C2).val + 2 * (x sym3S3).val) % 3, by omega⟩
  cba := ⟨((x sym3S2).val + (x sym3C).val + (x sym3C2).val + (x sym3S3).val) % 3, by omega⟩

private def psiF3S3 (q : QuiverElemF3) : (groupAlg f3Ring sym3Group).Carrier := fun g =>
  @ite _ (g = sym3Id) (sym3Group.decEq g sym3Id)
    ⟨(2 * q.c0.val + 2 * q.c1.val + q.cab.val + q.cba.val) % 3, by omega⟩
  (@ite _ (g = sym3S1) (sym3Group.decEq g sym3S1)
    ⟨(2 * q.c0.val + q.c1.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩
  (@ite _ (g = sym3S2) (sym3Group.decEq g sym3S2)
    ⟨(q.ca.val + q.cb.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩
  (@ite _ (g = sym3C) (sym3Group.decEq g sym3C)
    ⟨(2 * q.ca.val + q.cb.val + q.cab.val + q.cba.val) % 3, by omega⟩
  (@ite _ (g = sym3C2) (sym3Group.decEq g sym3C2)
    ⟨(q.ca.val + 2 * q.cb.val + q.cab.val + q.cba.val) % 3, by omega⟩
    ⟨(2 * q.ca.val + 2 * q.cb.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩))))

private theorem s3_ne_0c : sym3C ≠ sym3Id := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_ne_0c2 : sym3C2 ≠ sym3Id := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
private theorem s3_ne_c2c : sym3C2 ≠ sym3C := fun h => by
  have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this

private theorem psiF3S3_vals (q : QuiverElemF3) :
    psiF3S3 q sym3Id = ⟨(2 * q.c0.val + 2 * q.c1.val + q.cab.val + q.cba.val) % 3, by omega⟩ ∧
    psiF3S3 q sym3S1 = ⟨(2 * q.c0.val + q.c1.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩ ∧
    psiF3S3 q sym3S2 = ⟨(q.ca.val + q.cb.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩ ∧
    psiF3S3 q sym3C = ⟨(2 * q.ca.val + q.cb.val + q.cab.val + q.cba.val) % 3, by omega⟩ ∧
    psiF3S3 q sym3C2 = ⟨(q.ca.val + 2 * q.cb.val + q.cab.val + q.cba.val) % 3, by omega⟩ ∧
    psiF3S3 q sym3S3 = ⟨(2 * q.ca.val + 2 * q.cb.val + 2 * q.cab.val + q.cba.val) % 3, by omega⟩ := by
  have h32 : sym3S3 ≠ sym3S2 := fun h => by
    have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact if_pos rfl
  · exact (if_neg s3_distinct_01).trans (if_pos rfl)
  · exact (if_neg s3_distinct_20).trans ((if_neg s3_distinct_21).trans (if_pos rfl))
  · exact (if_neg s3_ne_0c).trans ((if_neg s3_distinct_1c.symm).trans
      ((if_neg s3_distinct_2c.symm).trans (if_pos rfl)))
  · exact (if_neg s3_ne_0c2).trans ((if_neg s3_distinct_1c2.symm).trans
      ((if_neg s3_distinct_2c2.symm).trans ((if_neg s3_ne_c2c).trans (if_pos rfl))))
  · exact (if_neg s3_distinct_30).trans ((if_neg s3_distinct_31).trans
      ((if_neg h32).trans ((if_neg s3_distinct_3c).trans (if_neg s3_distinct_3c2))))

private theorem psi_phi (x : (groupAlg f3Ring sym3Group).Carrier) :
    psiF3S3 (phiF3S3 x) = x := by
  funext g
  have pv := psiF3S3_vals (phiF3S3 x)
  rcases perm3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pv.1]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3Id).isLt; omega
  · rw [pv.2.1]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3S1).isLt; omega
  · rw [pv.2.2.1]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3S2).isLt; omega
  · rw [pv.2.2.2.1]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3C).isLt; omega
  · rw [pv.2.2.2.2.1]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3C2).isLt; omega
  · rw [pv.2.2.2.2.2]; apply Fin.ext; dsimp only [phiF3S3]; have := (x sym3S3).isLt; omega

private theorem phi_psi (q : QuiverElemF3) : phiF3S3 (psiF3S3 q) = q := by
  cases q with | mk q0 q1 qa qb qab qba =>
  have pv := psiF3S3_vals ⟨q0, q1, qa, qb, qab, qba⟩
  simp only [phiF3S3, pv.1, pv.2.1, pv.2.2.1, pv.2.2.2.1, pv.2.2.2.2.1, pv.2.2.2.2.2,
    QuiverElemF3.mk.injEq]
  refine ⟨Fin.ext (by dsimp; have := q0.isLt; omega),
    Fin.ext (by dsimp; have := q1.isLt; omega),
    Fin.ext (by dsimp; have := qa.isLt; omega),
    Fin.ext (by dsimp; have := qb.isLt; omega),
    Fin.ext (by dsimp; have := qab.isLt; omega),
    Fin.ext (by dsimp; have := qba.isLt; omega)⟩

private theorem phi_one : phiF3S3 (groupAlg f3Ring sym3Group).one = quiverAlgF3.one := by
  have h1 : (groupAlg f3Ring sym3Group).one sym3Id = f3Ring.one := groupBasis_self f3Ring sym3Group sym3Id
  have h2 : (groupAlg f3Ring sym3Group).one sym3S1 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_01
  have h3 : (groupAlg f3Ring sym3Group).one sym3S2 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_20
  have h4 : (groupAlg f3Ring sym3Group).one sym3C = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_ne_0c
  have h5 : (groupAlg f3Ring sym3Group).one sym3C2 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_ne_0c2
  have h6 : (groupAlg f3Ring sym3Group).one sym3S3 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_30
  simp only [phiF3S3, quiverAlgF3, QuiverElemF3.mk.injEq, Fin.mk.injEq]
  rw [h1, h2, h3, h4, h5, h6]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem phi_zero : phiF3S3 (groupAlg f3Ring sym3Group).zero = quiverAlgF3.zero := rfl

private theorem phi_add (x y : (groupAlg f3Ring sym3Group).Carrier) :
    phiF3S3 ((groupAlg f3Ring sym3Group).add x y) = quiverAlgF3.add (phiF3S3 x) (phiF3S3 y) := by
  simp only [phiF3S3, quiverAlgF3, groupAlg, f3Ring, f3Add, QuiverElemF3.mk.injEq, Fin.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem phi_smul (r : f3Ring.Carrier) (x : (groupAlg f3Ring sym3Group).Carrier) :
    phiF3S3 ((groupAlg f3Ring sym3Group).smul r x) = quiverAlgF3.smul r (phiF3S3 x) := by
  rcases r with ⟨r, hr⟩
  match r, hr with
  | 0, _ =>
    simp only [phiF3S3, quiverAlgF3, groupAlg, f3Ring, f3Mul, QuiverElemF3.mk.injEq, Fin.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 1, _ =>
    simp only [phiF3S3, quiverAlgF3, groupAlg, f3Ring, f3Mul, QuiverElemF3.mk.injEq, Fin.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | 2, _ =>
    simp only [phiF3S3, quiverAlgF3, groupAlg, f3Ring, f3Mul, QuiverElemF3.mk.injEq, Fin.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem int_mod3_eq (a b : Nat) (k : Int) (h : (a : Int) - (b : Int) = 3 * k) :
    a % 3 = b % 3 := by
  omega

private theorem mod3_sum6 (a1 a2 a3 a4 a5 a6 : Nat) :
    ((a1 % 3 + (a2 % 3 + (a3 % 3 + (a4 % 3 + (a5 % 3 + (a6 % 3 + 0) % 3) % 3) % 3) % 3) % 3) % 3) =
      (a1 + a2 + a3 + a4 + a5 + a6) % 3 := by omega

private theorem mod3_s6 (u1 u2 u3 u4 u5 u6 : Nat) :
    (u1 % 3 + u2 % 3 + u3 % 3 + u4 % 3 + u5 % 3 + u6 % 3) % 3 =
      (u1 + u2 + u3 + u4 + u5 + u6) % 3 := by omega

private theorem mod3_s4 (u1 u2 u3 u4 : Nat) :
    (u1 % 3 + u2 % 3 + u3 % 3 + u4 % 3) % 3 = (u1 + u2 + u3 + u4) % 3 := by omega

private theorem mod3_s6_122112 (u1 u2 u3 u4 u5 u6 : Nat) :
    (u1 % 3 + 2 * (u2 % 3) + 2 * (u3 % 3) + u4 % 3 + u5 % 3 + 2 * (u6 % 3)) % 3 =
      (u1 + 2 * u2 + 2 * u3 + u4 + u5 + 2 * u6) % 3 := by omega

private theorem mod3_s4_1212 (u1 u2 u3 u4 : Nat) :
    (u1 % 3 + 2 * (u2 % 3) + u3 % 3 + 2 * (u4 % 3)) % 3 =
      (u1 + 2 * u2 + u3 + 2 * u4) % 3 := by omega

private theorem mod3_s4_1122 (u1 u2 u3 u4 : Nat) :
    (u1 % 3 + u2 % 3 + 2 * (u3 % 3) + 2 * (u4 % 3)) % 3 =
      (u1 + u2 + 2 * u3 + 2 * u4) % 3 := by omega

private theorem mod3_s4_2112 (u1 u2 u3 u4 : Nat) :
    (2 * (u1 % 3) + u2 % 3 + u3 % 3 + 2 * (u4 % 3)) % 3 =
      (2 * u1 + u2 + u3 + 2 * u4) % 3 := by omega

private theorem mod3_m2 (a b : Nat) : (a % 3 * (b % 3)) % 3 = (a * b) % 3 := by
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod3_add_mod (a b : Nat) : (a % 3 + b % 3) % 3 = (a + b) % 3 := by omega

private theorem phi_mul (x y : (groupAlg f3Ring sym3Group).Carrier) :
    phiF3S3 ((groupAlg f3Ring sym3Group).mul x y) = quiverAlgF3.mul (phiF3S3 x) (phiF3S3 y) := by
  rcases s3_table with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
  simp only [phiF3S3, quiverAlgF3, quiverMul, f3Add, f3Mul, groupAlg, sym3Group,
    ringListSum, List.map, f3Ring, QuiverElemF3.mk.injEq, Fin.mk.injEq]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36]
  simp only [mod3_sum6]
  simp only [mod3_s6, mod3_s4, mod3_s6_122112, mod3_s4_1212, mod3_s4_1122,
    mod3_s4_2112, mod3_m2, mod3_add_mod]
  generalize (x sym3Id).val = a0; generalize (x sym3S1).val = a1; generalize (x sym3S2).val = a2
  generalize (x sym3C).val = a3; generalize (x sym3C2).val = a4; generalize (x sym3S3).val = a5
  generalize (y sym3Id).val = b0; generalize (y sym3S1).val = b1; generalize (y sym3S2).val = b2
  generalize (y sym3C).val = b3; generalize (y sym3C2).val = b4; generalize (y sym3S3).val = b5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply int_mod3_eq _ _ 0
    push_cast; ring
  · apply int_mod3_eq _ _
      (-((a1 : Int) * b1) - a1 * b2 - a1 * b5 - a2 * b1 - a2 * b2 - a2 * b5 -
        a5 * b1 - a5 * b2 - a5 * b5)
    push_cast; ring
  · apply int_mod3_eq _ _
      (-((a1 : Int) * b3) - a1 * b5 - a2 * b2 - a2 * b3 - a2 * b4 - a2 * b5 -
        a3 * b2 - a3 * b3 - a3 * b4 - a3 * b5 - a4 * b3 - a4 * b5 -
        a5 * b2 - 2 * a5 * b3 - a5 * b4 - 2 * a5 * b5)
    push_cast; ring
  · apply int_mod3_eq _ _
      (-((a2 : Int) * b2) - a2 * b4 - a2 * b5 - a3 * b2 - a3 * b4 - a3 * b5 -
        a4 * b1 - a4 * b2 - a4 * b3 - a4 * b4 - 2 * a4 * b5 -
        a5 * b1 - a5 * b2 - a5 * b3 - a5 * b4 - 2 * a5 * b5)
    push_cast; ring
  · apply int_mod3_eq _ _
      (-((a1 : Int) * b2) - a1 * b5 - a2 * b1 - 3 * a2 * b2 - a2 * b3 - 2 * a2 * b4 - 3 * a2 * b5 -
        2 * a3 * b2 - a3 * b3 - 2 * a3 * b4 - 2 * a3 * b5 -
        a4 * b2 - a4 * b3 - a4 * b4 - 2 * a4 * b5 -
        a5 * b1 - 3 * a5 * b2 - 2 * a5 * b3 - 2 * a5 * b4 - 4 * a5 * b5)
    push_cast; ring
  · apply int_mod3_eq _ _
      (-((a2 : Int) * b2) - a2 * b3 - a2 * b4 - a2 * b5 -
        a3 * b2 - a3 * b3 - a3 * b4 - a3 * b5 -
        a4 * b2 - 2 * a4 * b3 - a4 * b4 - 2 * a4 * b5 -
        a5 * b2 - 2 * a5 * b3 - a5 * b4 - 2 * a5 * b5)
    push_cast; ring

private theorem psi_zero : psiF3S3 quiverAlgF3.zero = (groupAlg f3Ring sym3Group).zero := by
  rw [← phi_zero, psi_phi]

private theorem psi_add (q1 q2 : QuiverElemF3) :
    psiF3S3 (quiverAlgF3.add q1 q2) =
      (groupAlg f3Ring sym3Group).add (psiF3S3 q1) (psiF3S3 q2) := by
  have h : phiF3S3 ((groupAlg f3Ring sym3Group).add (psiF3S3 q1) (psiF3S3 q2)) =
      quiverAlgF3.add q1 q2 := by
    rw [phi_add, phi_psi, phi_psi]
  rw [← h, psi_phi]

private theorem psi_algListSum (l : List quiverAlgF3.Carrier) :
    algListSum (groupAlg f3Ring sym3Group) (l.map psiF3S3) =
      psiF3S3 (algListSum quiverAlgF3 l) := by
  induction l with
  | nil => exact psi_zero.symm
  | cons hd tl ih =>
    simp only [algListSum]
    exact (congrArg ((groupAlg f3Ring sym3Group).add (psiF3S3 hd)) ih).trans (psi_add hd _).symm

private def f3s3Grading : ZGrading (groupAlg f3Ring sym3Group) where
  isHomog d x := quiverAlgF3Grading.isHomog d (phiF3S3 x)
  zero_mem d := by rw [phi_zero]; exact quiverAlgF3Grading.zero_mem d
  add_mem d x y hx hy := by rw [phi_add]; exact quiverAlgF3Grading.add_mem d _ _ hx hy
  smul_mem d r x hx := by
    show quiverAlgF3Grading.isHomog d (phiF3S3 ((groupAlg f3Ring sym3Group).smul r x))
    rw [phi_smul r x]
    exact quiverAlgF3Grading.smul_mem d r (phiF3S3 x) hx
  one_mem := by rw [phi_one]; exact quiverAlgF3Grading.one_mem
  mul_mem d e x y hx hy := by rw [phi_mul]; exact quiverAlgF3Grading.mul_mem d e _ _ hx hy
  decomp x d := psiF3S3 (quiverAlgF3Grading.decomp (phiF3S3 x) d)
  support x := quiverAlgF3Grading.support (phiF3S3 x)
  decomp_mem x d := by
    show quiverAlgF3Grading.isHomog d (phiF3S3 (psiF3S3 (quiverAlgF3Grading.decomp (phiF3S3 x) d)))
    rw [phi_psi (quiverAlgF3Grading.decomp (phiF3S3 x) d)]
    exact quiverAlgF3Grading.decomp_mem (phiF3S3 x) d
  decomp_sum x := by
    have hmap : ((quiverAlgF3Grading.support (phiF3S3 x)).map
        (fun d => psiF3S3 (quiverAlgF3Grading.decomp (phiF3S3 x) d))) =
        ((quiverAlgF3Grading.support (phiF3S3 x)).map
          (quiverAlgF3Grading.decomp (phiF3S3 x))).map psiF3S3 :=
      (@List.map_map _ _ _ psiF3S3 (quiverAlgF3Grading.decomp (phiF3S3 x))
        (quiverAlgF3Grading.support (phiF3S3 x))).symm
    change algListSum (groupAlg f3Ring sym3Group)
        ((quiverAlgF3Grading.support (phiF3S3 x)).map
          (fun d => psiF3S3 (quiverAlgF3Grading.decomp (phiF3S3 x) d))) = x
    rw [hmap]
    exact (psi_algListSum _).trans
      ((congrArg psiF3S3 (quiverAlgF3Grading.decomp_sum (phiF3S3 x))).trans (psi_phi x))
  decomp_homog_eq d x hx := by
    rw [quiverAlgF3Grading.decomp_homog_eq d (phiF3S3 x) hx, psi_phi]
  decomp_homog_ne d e x hx hed := by
    rw [quiverAlgF3Grading.decomp_homog_ne d e (phiF3S3 x) hx hed, psi_zero]

private def f3s3GradedIso :
    GradedAlgIso (groupAlg f3Ring sym3Group) f3s3Grading quiverAlgF3 quiverAlgF3Grading where
  toFun := phiF3S3
  invFun := psiF3S3
  left_inv := psi_phi
  right_inv := phi_psi
  map_one := phi_one
  map_add := phi_add
  map_mul := phi_mul
  map_smul := phi_smul
  map_homog _ _ := Iff.rfl

private theorem part3 :
    ∃ G : ZGrading (groupAlg f3Ring sym3Group),
      IsNontrivialGrading G ∧
      Nonempty (GradedAlgIso (groupAlg f3Ring sym3Group) G quiverAlgF3 quiverAlgF3Grading) ∧
      G.isHomog 0 (groupBasis f3Ring sym3Group sym3S1) ∧
      (∃ x : (groupAlg f3Ring sym3Group).Carrier,
        G.isHomog 1 x ∧ x ≠ (groupAlg f3Ring sym3Group).zero) ∧
      G.isHomog 2 (groupSumAll f3Ring sym3Group) ∧
      ¬ IsHomogeneous G (groupBasis f3Ring sym3Group sym3S2) := by
  let qA : QuiverElemF3 :=
    ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  let x1 : (groupAlg f3Ring sym3Group).Carrier := psiF3S3 qA
  have hx1_hom : f3s3Grading.isHomog 1 x1 := by
    change quiverAlgF3Grading.isHomog 1 (phiF3S3 (psiF3S3 qA))
    rw [phi_psi]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hx1_ne : x1 ≠ (groupAlg f3Ring sym3Group).zero := by
    intro h
    have hq : qA = quiverAlgF3.zero := by
      have h' := congrArg phiF3S3 h
      rw [phi_psi, phi_zero] at h'
      exact h'
    have hca := congrArg (fun q => q.ca.val) hq
    cases hca
  refine ⟨f3s3Grading, ⟨1, x1, by omega, hx1_hom, hx1_ne⟩, ⟨f3s3GradedIso⟩, ?_, ⟨x1, hx1_hom, hx1_ne⟩, ?_, ?_⟩
  · have h3 : groupBasis f3Ring sym3Group sym3S1 sym3S2 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_21
    have h4 : groupBasis f3Ring sym3Group sym3S1 sym3C = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_1c.symm
    have h5 : groupBasis f3Ring sym3Group sym3S1 sym3C2 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_1c2.symm
    have h6 : groupBasis f3Ring sym3Group sym3S1 sym3S3 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_31
    change quiverIsHomog 0 (phiF3S3 (groupBasis f3Ring sym3Group sym3S1))
    simp only [quiverIsHomog, phiF3S3, Fin.mk.injEq]
    rw [h3, h4, h5, h6]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · change quiverIsHomog 2 (phiF3S3 (groupSumAll f3Ring sym3Group))
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have h1 : groupBasis f3Ring sym3Group sym3S2 sym3Id = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_20.symm
    have h2 : groupBasis f3Ring sym3Group sym3S2 sym3S1 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_21.symm
    have h3 : groupBasis f3Ring sym3Group sym3S2 sym3S2 = f3Ring.one := groupBasis_self f3Ring sym3Group sym3S2
    have h4 : groupBasis f3Ring sym3Group sym3S2 sym3C = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_2c.symm
    have h5 : groupBasis f3Ring sym3Group sym3S2 sym3C2 = f3Ring.zero := groupBasis_ne f3Ring sym3Group s3_distinct_2c2.symm
    have h6 : groupBasis f3Ring sym3Group sym3S2 sym3S3 = f3Ring.zero :=
      groupBasis_ne f3Ring sym3Group (fun h => by have := congrArg (fun p => p.toFun ⟨0, by omega⟩) h; cases this)
    have hphi : phiF3S3 (groupBasis f3Ring sym3Group sym3S2) =
        ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩⟩ := by
      simp only [phiF3S3, QuiverElemF3.mk.injEq, Fin.mk.injEq]
      rw [h1, h2, h3, h4, h5, h6]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rintro ⟨d, hd⟩
    change quiverIsHomog d (phiF3S3 (groupBasis f3Ring sym3Group sym3S2)) at hd
    rw [hphi] at hd
    match d with
    | 0 => have hca := congrArg Fin.val hd.1; cases hca
    | 1 => have hc0 := congrArg Fin.val hd.1; cases hc0
    | 2 => have hc0 := congrArg Fin.val hd.1; cases hc0
    | Int.ofNat (_ + 3) => have hc0 := congrArg (fun q => q.c0.val) hd; cases hc0
    | Int.negSucc _ => have hc0 := congrArg (fun q => q.c0.val) hd; cases hc0

/-! ### Section 5: Part 4 — No nontrivial `Int`-grading on `F_3[S_2]` -/

private theorem f3s2_mul_id (x y : (groupAlg f3Ring sym2Group).Carrier) :
    (groupAlg f3Ring sym2Group).mul x y sym2Id =
      ⟨((x sym2Id).val * (y sym2Id).val + (x sym2Swap).val * (y sym2Swap).val) % 3, by omega⟩ := by
  have hi1 : Perm.comp (Perm.inv sym2Id) sym2Id = sym2Id := permExt (by decide)
  have hi2 : Perm.comp (Perm.inv sym2Swap) sym2Id = sym2Swap := permExt (by decide)
  change f3Ring.add (f3Ring.mul (x sym2Id) (y (Perm.comp (Perm.inv sym2Id) sym2Id)))
    (f3Ring.add (f3Ring.mul (x sym2Swap) (y (Perm.comp (Perm.inv sym2Swap) sym2Id))) f3Ring.zero) = _
  rw [hi1, hi2]
  apply Fin.ext
  dsimp only [f3Ring]
  omega

private theorem f3s2_mul_swap (x y : (groupAlg f3Ring sym2Group).Carrier) :
    (groupAlg f3Ring sym2Group).mul x y sym2Swap =
      ⟨((x sym2Id).val * (y sym2Swap).val + (x sym2Swap).val * (y sym2Id).val) % 3, by omega⟩ := by
  have hi1 : Perm.comp (Perm.inv sym2Id) sym2Swap = sym2Swap := permExt (by decide)
  have hi2 : Perm.comp (Perm.inv sym2Swap) sym2Swap = sym2Id := permExt (by decide)
  change f3Ring.add (f3Ring.mul (x sym2Id) (y (Perm.comp (Perm.inv sym2Id) sym2Swap)))
    (f3Ring.add (f3Ring.mul (x sym2Swap) (y (Perm.comp (Perm.inv sym2Swap) sym2Swap))) f3Ring.zero) = _
  rw [hi1, hi2]
  apply Fin.ext
  dsimp only [f3Ring]
  omega

private theorem f3s2_cube_coord :
    ∀ (u v : Fin 3),
      (u.val * ((u.val * u.val + v.val * v.val) % 3) +
        v.val * ((u.val * v.val + v.val * u.val) % 3)) % 3 = u.val ∧
      (u.val * ((u.val * v.val + v.val * u.val) % 3) +
        v.val * ((u.val * u.val + v.val * v.val) % 3)) % 3 = v.val := by
  decide

private theorem f3s2_cube (x : (groupAlg f3Ring sym2Group).Carrier) :
    (groupAlg f3Ring sym2Group).mul x ((groupAlg f3Ring sym2Group).mul x x) = x := by
  funext g
  rcases perm2_cases g with rfl | rfl
  · apply Fin.ext
    rw [f3s2_mul_id]
    dsimp only
    rw [f3s2_mul_id, f3s2_mul_swap]
    exact (f3s2_cube_coord (x sym2Id) (x sym2Swap)).1
  · apply Fin.ext
    rw [f3s2_mul_swap]
    dsimp only
    rw [f3s2_mul_id, f3s2_mul_swap]
    exact (f3s2_cube_coord (x sym2Id) (x sym2Swap)).2

private theorem part4 (G : ZGrading (groupAlg f3Ring sym2Group)) :
    ¬ IsNontrivialGrading G := by
  rintro ⟨d, x, hd0, hxd, hxne⟩
  have hcube := f3s2_cube x
  have h3d : G.isHomog (d + (d + d)) x := by
    rw [← hcube]
    exact G.mul_mem d (d + d) x ((groupAlg f3Ring sym2Group).mul x x)
      hxd (G.mul_mem d d x x hxd hxd)
  have hne_deg : d ≠ d + (d + d) := by omega
  have h1 : G.decomp x d = x := G.decomp_homog_eq d x hxd
  have h2 : G.decomp x d = (groupAlg f3Ring sym2Group).zero :=
    G.decomp_homog_ne (d + (d + d)) d x h3d hne_deg
  exact hxne (h1.symm.trans h2)

theorem main :
    (∃ G : ZGrading (groupAlg f2Ring sym2Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 (groupBasis f2Ring sym2Group sym2Id) ∧
      G.isHomog 2 ((groupAlg f2Ring sym2Group).add
        (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap)) ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym2Group sym2Swap)) ∧
    (∃ G : ZGrading (groupAlg f2Ring sym3Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 ((groupAlg f2Ring sym3Group).add
        (groupBasis f2Ring sym3Group sym3Id)
        ((groupAlg f2Ring sym3Group).add
          (groupBasis f2Ring sym3Group sym3C) (groupBasis f2Ring sym3Group sym3C2))) ∧
      G.isHomog 2 (groupSumAll f2Ring sym3Group) ∧
      groupSumAll f2Ring sym3Group ≠ (groupAlg f2Ring sym3Group).zero ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym3Group sym3S1)) ∧
    (∃ G : ZGrading (groupAlg f3Ring sym3Group),
      IsNontrivialGrading G ∧
      Nonempty (GradedAlgIso (groupAlg f3Ring sym3Group) G quiverAlgF3 quiverAlgF3Grading) ∧
      G.isHomog 0 (groupBasis f3Ring sym3Group sym3S1) ∧
      (∃ x : (groupAlg f3Ring sym3Group).Carrier,
        G.isHomog 1 x ∧ x ≠ (groupAlg f3Ring sym3Group).zero) ∧
      G.isHomog 2 (groupSumAll f3Ring sym3Group) ∧
      ¬ IsHomogeneous G (groupBasis f3Ring sym3Group sym3S2)) ∧
    (∀ G : ZGrading (groupAlg f3Ring sym2Group), ¬ IsNontrivialGrading G) :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_390888

theorem OMA.solution : type_of% @OMA.S_mo_390888.main := OMA.P_mo_390888.main
