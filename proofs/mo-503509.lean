import OMAStatements.S_mo_503509

/-!
# MathOverflow 503509: Coefficients of Kazhdan-Lusztig polynomials (Proof)

Source: https://mathoverflow.net/questions/503509
Title: Coefficients of Kazhdan-Lusztig polynomials
-/

namespace OMA.P_mo_503509

open OMA.S_mo_503509

local instance (n : Nat) : DecidableEq (Perm n) := Perm.decEq n

/-! ### Section 1: General `Perm n`, `allPerms`, and polynomial helpers -/

private theorem permExt {n : Nat} {p q : Perm n}
    (h : ∀ i : Fin n, p.toFun i = q.toFun i) : p = q := by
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

private theorem listIntSum_zero {α : Type} (l : List α) (f : α -> Int)
    (hf : ∀ x, x ∈ l -> f x = 0) : listIntSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listIntSum]
    rw [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rfl

private theorem listIntSum_congr {α : Type} (l : List α) (f g : α -> Int)
    (hfg : ∀ x, x ∈ l -> f x = g x) : listIntSum (l.map f) = listIntSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listIntSum]
    rw [hfg a (List.mem_cons_self ..), ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]

private theorem polyMul_congr (f g1 g2 : Poly) (k : Nat)
    (h : ∀ j, j ≤ k -> g1 j = g2 j) : polyMul f g1 k = polyMul f g2 k := by
  dsimp only [polyMul]
  apply listIntSum_congr
  intro j hj
  have hjlt : j < k + 1 := List.mem_range.mp hj
  rw [h (k - j) (by omega)]

private theorem polyMul_zero_of_bounds (f g : Poly) (df dg k : Nat)
    (hf : ∀ j, df < j -> f j = 0) (hg : ∀ j, dg < j -> g j = 0)
    (hk : df + dg < k) : polyMul f g k = 0 := by
  dsimp only [polyMul]
  apply listIntSum_zero
  intro j hj
  by_cases hj1 : df < j
  · rw [hf j hj1]; simp
  · have hj2 : dg < k - j := by omega
    rw [hg (k - j) hj2]; simp

private theorem klRAux_zero_of_gt {n : Nat} :
    ∀ (fuel : Nat) (y w : Perm n) (k : Nat), fuel < k -> klRAux fuel y w k = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro y w k hk
    dsimp only [klRAux]
    split
    · dsimp only [polyOne]; rw [if_neg (by omega)]
    · rfl
  | succ f ih =>
    intro y w k hk
    dsimp only [klRAux]
    by_cases hb : (!bruhatLe y w) = true
    · rw [if_pos hb]; rfl
    · rw [if_neg hb]
      by_cases heq : y = w
      · simp only [if_pos heq, ↓reduceIte, polyOne]; rw [if_neg (by omega)]
      · simp only [if_neg heq, Bool.false_eq_true, ↓reduceIte]
        cases firstDescentAux w n with
        | none => rfl
        | some idx =>
          cases idx with
          | mk i hi =>
            dsimp only
            by_cases hd : (y.toFun ⟨i + 1, hi⟩).val < (y.toFun ⟨i, by omega⟩).val
            · rw [if_pos hd]; exact ih _ _ k (by omega)
            · rw [if_neg hd]
              dsimp only [polyAdd, polyShift1, polyMulQSub1]
              cases k with
              | zero => omega
              | succ m =>
                dsimp only
                rw [ih _ _ m (by omega), ih _ _ m (by omega), ih _ _ (m + 1) (by omega)]
                rfl

private theorem klR_zero_of_gt {n : Nat} (y w : Perm n) (k : Nat) (hk : invLen w < k) :
    klR y w k = 0 :=
  klRAux_zero_of_gt (invLen w) y w k hk

private def permDeleteLast {n : Nat} (p : Perm (n + 1)) : Perm n :=
  let pos := p.invFun ⟨n, by omega⟩
  let f : Fin n -> Fin n := fun i =>
    if h : i.val < pos.val then
      have hne : p.toFun ⟨i.val, by omega⟩ ≠ ⟨n, by omega⟩ := by
        intro heq
        have hinv := congrArg p.invFun heq
        rw [p.left_inv] at hinv
        have : i.val = pos.val := congrArg Fin.val hinv
        omega
      ⟨(p.toFun ⟨i.val, by omega⟩).val, by
        have hlt := (p.toFun ⟨i.val, by omega⟩).isLt
        have hnv : (p.toFun ⟨i.val, by omega⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega⟩
    else
      have hne : p.toFun ⟨i.val + 1, by omega⟩ ≠ ⟨n, by omega⟩ := by
        intro heq
        have hinv := congrArg p.invFun heq
        rw [p.left_inv] at hinv
        have : i.val + 1 = pos.val := congrArg Fin.val hinv
        omega
      ⟨(p.toFun ⟨i.val + 1, by omega⟩).val, by
        have hlt := (p.toFun ⟨i.val + 1, by omega⟩).isLt
        have hnv : (p.toFun ⟨i.val + 1, by omega⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega⟩
  let g : Fin n -> Fin n := fun j =>
    have hne : p.invFun ⟨j.val, by omega⟩ ≠ pos := by
      intro heq
      have hto := congrArg p.toFun heq
      rw [p.right_inv, p.right_inv] at hto
      have : j.val = n := congrArg Fin.val hto
      omega
    if hk : (p.invFun ⟨j.val, by omega⟩).val < pos.val then
      ⟨(p.invFun ⟨j.val, by omega⟩).val, by omega⟩
    else
      ⟨(p.invFun ⟨j.val, by omega⟩).val - 1, by
        have hlt := (p.invFun ⟨j.val, by omega⟩).isLt
        have hnv : (p.invFun ⟨j.val, by omega⟩).val ≠ pos.val := fun hv => hne (Fin.ext hv)
        omega⟩
  { toFun := f
    invFun := g
    left_inv := by
      intro i
      dsimp only [f, g]
      by_cases h : i.val < pos.val
      · simp only [dif_pos h]
        have hinv : p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, by omega⟩ = ⟨i.val, by omega⟩ :=
          p.left_inv ⟨i.val, by omega⟩
        simp only [hinv, dif_pos h]
      · simp only [dif_neg h]
        have hinv : p.invFun ⟨(p.toFun ⟨i.val + 1, by omega⟩).val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
          p.left_inv ⟨i.val + 1, by omega⟩
        have hnot : ¬ (i.val + 1 < pos.val) := by omega
        simp only [hinv, dif_neg hnot]
        exact Fin.ext (by dsimp only; omega)
    right_inv := by
      intro j
      dsimp only [f, g]
      by_cases hk : (p.invFun ⟨j.val, by omega⟩).val < pos.val
      · simp only [dif_pos hk]
        exact Fin.ext (by simp [p.right_inv])
      · simp only [dif_neg hk]
        have hne : p.invFun ⟨j.val, by omega⟩ ≠ pos := by
          intro heq
          have hto := congrArg p.toFun heq
          rw [p.right_inv, p.right_inv] at hto
          have : j.val = n := congrArg Fin.val hto
          omega
        have hnv : (p.invFun ⟨j.val, by omega⟩).val ≠ pos.val := fun hv => hne (Fin.ext hv)
        have hnot : ¬ ((p.invFun ⟨j.val, by omega⟩).val - 1 < pos.val) := by omega
        simp only [dif_neg hnot]
        have hsub : (p.invFun ⟨j.val, by omega⟩).val - 1 + 1 = (p.invFun ⟨j.val, by omega⟩).val := by
          omega
        have hfeq : (⟨(p.invFun ⟨j.val, by omega⟩).val - 1 + 1, by omega⟩ : Fin (n + 1)) =
            p.invFun ⟨j.val, by omega⟩ := Fin.ext hsub
        have hto : p.toFun ⟨(p.invFun ⟨j.val, by omega⟩).val - 1 + 1, by omega⟩ = ⟨j.val, by omega⟩ :=
          (congrArg p.toFun hfeq).trans (p.right_inv ⟨j.val, by omega⟩)
        exact Fin.ext (by simp [hto]) }

private theorem insertAt_deleteLast {n : Nat} (p : Perm (n + 1)) :
    Perm.insertAt (permDeleteLast p) (p.invFun ⟨n, by omega⟩) = p := by
  apply permExt
  intro i
  dsimp only [Perm.insertAt, permDeleteLast]
  by_cases h1 : i.val < (p.invFun ⟨n, by omega⟩).val
  · simp only [dif_pos h1]
  · simp only [dif_neg h1]
    by_cases h2 : i.val = (p.invFun ⟨n, by omega⟩).val
    · simp only [dif_pos h2]
      have hi : i = p.invFun ⟨n, by omega⟩ := Fin.ext h2
      rw [hi, p.right_inv]
    · simp only [dif_neg h2]
      have hnot : ¬ (i.val - 1 < (p.invFun ⟨n, by omega⟩).val) := by omega
      simp only [dif_neg hnot]
      have hadd : i.val - 1 + 1 = i.val := by omega
      have hto : p.toFun ⟨i.val - 1 + 1, by omega⟩ = p.toFun i :=
        congrArg p.toFun (Fin.ext hadd)
      exact Fin.ext (by simp [hto])

private theorem mem_allPerms : ∀ (n : Nat) (p : Perm n), p ∈ allPerms n
  | 0, p => by
    have hp : p = Perm.id 0 := permExt (fun i => Fin.elim0 i)
    rw [hp]
    exact List.mem_cons_self ..
  | n + 1, p => by
    dsimp only [allPerms]
    rw [List.mem_flatMap]
    refine ⟨permDeleteLast p, mem_allPerms n (permDeleteLast p), ?_⟩
    rw [List.mem_map]
    exact ⟨p.invFun ⟨n, by omega⟩, List.mem_finRange _, insertAt_deleteLast p⟩

/-! ### Section 2: General `S_n` uniqueness, low-degree inversion, and vanishing -/

private theorem kl_low_deg {n : Nat} {P : Perm n -> Perm n -> Poly}
    (hP : IsKLFamily n P) {y w : Perm n} (hylt : bruhatLt y w = true)
    (k : Nat) (hk : 2 * k < invLen w - invLen y) :
    P y w k = - klRhs n P y w k := by
  have hbar := hP.bar_inv y w hylt k
  dsimp only [polySub, polyRev] at hbar
  have hle : k ≤ invLen w - invLen y := by omega
  rw [if_pos hle] at hbar
  have hdeg : P y w (invLen w - invLen y - k) = 0 :=
    hP.deg_bound y w hylt (invLen w - invLen y - k) (by omega)
  rw [hdeg] at hbar
  omega

private theorem kl_vanish_le2 {n : Nat} {P : Perm n -> Perm n -> Poly}
    (hP : IsKLFamily n P) {y w : Perm n} (hylt : bruhatLt y w = true)
    (hle : invLen w - invLen y ≤ 2) (i : Nat) (hi : 0 < i) :
    P y w i = 0 :=
  hP.deg_bound y w hylt i (by omega)

private theorem kl_unique_aux {n : Nat} {P1 P2 : Perm n -> Perm n -> Poly}
    (h1 : IsKLFamily n P1) (h2 : IsKLFamily n P2) :
    ∀ (d : Nat) (y w : Perm n),
      bruhatLt y w = true -> invLen w - invLen y ≤ d ->
      ∀ k : Nat, P1 y w k = P2 y w k := by
  intro d
  induction d with
  | zero =>
    intro y w hylt hle _
    dsimp only [bruhatLt] at hylt
    have hlt : invLen y < invLen w := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hylt).2
    omega
  | succ d ih =>
    intro y w hylt hle k
    by_cases hk : 2 * k < invLen w - invLen y
    · rw [kl_low_deg h1 hylt k hk, kl_low_deg h2 hylt k hk]
      congr 1
      dsimp only [klRhs]
      apply listIntSum_congr
      intro z _
      by_cases hcond : (bruhatLt y z && (@ite _ (z = w) (Perm.decEq n z w) true (bruhatLt z w))) = true
      · rw [if_pos hcond, if_pos hcond]
        apply polyMul_congr
        intro j _
        have hpair := Bool.and_eq_true_iff.mp hcond
        have hyz : invLen y < invLen z :=
          decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hpair.1).2
        by_cases hzw : z = w
        · subst hzw
          rw [h1.diag, h2.diag]
        · have hzw_lt : bruhatLt z w = true := by
            have hr := hpair.2
            rw [if_neg hzw] at hr
            exact hr
          exact ih z w hzw_lt (by omega) j
      · rw [if_neg hcond, if_neg hcond]
    · rw [h1.deg_bound y w hylt k (by omega), h2.deg_bound y w hylt k (by omega)]

private theorem part1 (n : Nat) (P1 P2 : Perm n -> Perm n -> Poly)
    (h1 : IsKLFamily n P1) (h2 : IsKLFamily n P2)
    (y w : Perm n) (hylt : bruhatLt y w = true) (k : Nat) :
    P1 y w k = P2 y w k :=
  kl_unique_aux h1 h2 (invLen w - invLen y) y w hylt (Nat.le_refl _) k

private theorem part2 (n : Nat) (P : Perm n -> Perm n -> Poly)
    (hP : IsKLFamily n P) (y w : Perm n) (hylt : bruhatLt y w = true) :
    (∀ k : Nat, 2 * k < invLen w - invLen y -> P y w k = - klRhs n P y w k) ∧
    (invLen w - invLen y ≤ 2 -> ∀ i : Nat, 0 < i -> P y w i = 0) :=
  ⟨fun k hk => kl_low_deg hP hylt k hk, fun hle i hi => kl_vanish_le2 hP hylt hle i hi⟩

/-! ### Section 3: Complete vanishing in `S_3` -/

private def klP3 (y w : Perm 3) (k : Nat) : Int :=
  if bruhatLe y w && decide (k = 0) then 1 else 0

private theorem s3_invLen_le : ∀ w ∈ allPerms 3, invLen w ≤ 3 := by decide

private theorem s3_bruhat_refl : ∀ w ∈ allPerms 3, bruhatLe w w = true := by decide

private theorem s3_bar_inv_fin :
    ∀ y ∈ allPerms 3, ∀ w ∈ allPerms 3, ∀ k ∈ [0, 1, 2, 3],
      bruhatLt y w = true ->
      polySub (polyRev (invLen w - invLen y) (klP3 y w)) (klP3 y w) k =
        klRhs 3 klP3 y w k := by
  decide

private theorem klP3_isKL : IsKLFamily 3 klP3 where
  zero_of_not_le y w hnot k := by
    dsimp only [klP3]
    rw [hnot]; rfl
  diag w k := by
    have hrefl : bruhatLe w w = true := s3_bruhat_refl w (mem_allPerms 3 w)
    dsimp only [klP3, polyOne]
    rw [hrefl]
    by_cases hk : k = 0
    · subst hk; rfl
    · simp [hk]
  deg_bound y w hylt k hk := by
    dsimp only [bruhatLt] at hylt
    have hlt : invLen y < invLen w := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hylt).2
    have hk0 : k ≠ 0 := by omega
    dsimp only [klP3]
    simp [hk0]
  bar_inv y w hylt k := by
    by_cases hk : k ≤ 3
    · have hkmem : k ∈ [0, 1, 2, 3] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact s3_bar_inv_fin y (mem_allPerms 3 y) w (mem_allPerms 3 w) k hkmem hylt
    · have hwle : invLen w ≤ 3 := s3_invLen_le w (mem_allPerms 3 w)
      have hlhs : polySub (polyRev (invLen w - invLen y) (klP3 y w)) (klP3 y w) k = 0 := by
        dsimp only [polySub, polyRev, klP3]
        have h1 : ¬ (k ≤ invLen w - invLen y) := by omega
        have h2 : k ≠ 0 := by omega
        rw [if_neg h1]
        simp [h2]
      have hrhs : klRhs 3 klP3 y w k = 0 := by
        dsimp only [klRhs]
        apply listIntSum_zero
        intro z hz
        by_cases hc : (bruhatLt y z && (@ite _ (z = w) (Perm.decEq 3 z w) true (bruhatLt z w))) = true
        · rw [if_pos hc]
          apply polyMul_zero_of_bounds (klR y z) (klP3 z w) 3 0
          · intro j hj
            exact klR_zero_of_gt y z j (Nat.lt_of_le_of_lt (s3_invLen_le z hz) hj)
          · intro j hj
            dsimp only [klP3]
            have hne : j ≠ 0 := by omega
            simp [hne]
          · omega
        · rw [if_neg hc]
      rw [hlhs, hrhs]

private theorem part3 :
    ∃ P : Perm 3 -> Perm 3 -> Poly,
      IsKLFamily 3 P ∧
      ∀ y w : Perm 3, bruhatLe y w = true ->
        P y w 0 = 1 ∧ ∀ i : Nat, 0 < i -> P y w i = 0 := by
  refine ⟨klP3, klP3_isKL, fun y w hle => ⟨?_, ?_⟩⟩
  · dsimp only [klP3]; rw [hle]; rfl
  · intro i hi
    dsimp only [klP3]
    have hne : i ≠ 0 := by omega
    simp [hne]

/-! ### Section 4: Complete classification and Lakshmibai-Sandhya equivalence in `S_4` -/

private def isSingularPair4 (y w : Perm 4) : Bool :=
  (decide (y = perm1324) && decide (w = perm3412)) ||
  (decide (y = perm2143) && decide (w = perm4231)) ||
  (decide (y = perm1234) && decide (w = perm3412)) ||
  (decide (y = perm1243) && decide (w = perm4231)) ||
  (decide (y = perm2134) && decide (w = perm4231)) ||
  (decide (y = perm1234) && decide (w = perm4231))

private def klP4 (y w : Perm 4) (k : Nat) : Int :=
  if !bruhatLe y w then 0
  else if k = 0 then 1
  else if k = 1 && isSingularPair4 y w then 1
  else 0

private theorem s4_invLen_le : ∀ w ∈ allPerms 4, invLen w ≤ 6 := by decide

private theorem s4_bruhat_refl : ∀ w ∈ allPerms 4, bruhatLe w w = true := by decide

private theorem s4_singular_deg :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4,
      isSingularPair4 y w = true -> 2 < invLen w - invLen y := by
  decide

private def code4 (p : Perm 4) : Nat :=
  ((p.toFun ⟨0, by omega⟩).val * 4 + (p.toFun ⟨1, by omega⟩).val) * 4 + (p.toFun ⟨2, by omega⟩).val

private def klR4List (cy cw : Nat) : List Int :=
  match cw with
  | 6 =>
    match cy with
    | 6 => [1]
    | _ => []
  | 7 =>
    match cy with
    | 6 => [-1, 1]
    | 7 => [1]
    | _ => []
  | 9 =>
    match cy with
    | 6 => [-1, 1]
    | 9 => [1]
    | _ => []
  | 11 =>
    match cy with
    | 6 => [1, -2, 1]
    | 7 => [-1, 1]
    | 9 => [-1, 1]
    | 11 => [1]
    | _ => []
  | 13 =>
    match cy with
    | 6 => [1, -2, 1]
    | 7 => [-1, 1]
    | 9 => [-1, 1]
    | 13 => [1]
    | _ => []
  | 14 =>
    match cy with
    | 6 => [-1, 2, -2, 1]
    | 7 => [1, -2, 1]
    | 9 => [1, -2, 1]
    | 11 => [-1, 1]
    | 13 => [-1, 1]
    | 14 => [1]
    | _ => []
  | 18 =>
    match cy with
    | 6 => [-1, 1]
    | 18 => [1]
    | _ => []
  | 19 =>
    match cy with
    | 6 => [1, -2, 1]
    | 7 => [-1, 1]
    | 18 => [-1, 1]
    | 19 => [1]
    | _ => []
  | 24 =>
    match cy with
    | 6 => [1, -2, 1]
    | 9 => [-1, 1]
    | 18 => [-1, 1]
    | 24 => [1]
    | _ => []
  | 27 =>
    match cy with
    | 6 => [-1, 3, -3, 1]
    | 7 => [1, -2, 1]
    | 9 => [1, -2, 1]
    | 11 => [-1, 1]
    | 18 => [1, -2, 1]
    | 19 => [-1, 1]
    | 24 => [-1, 1]
    | 27 => [1]
    | _ => []
  | 28 =>
    match cy with
    | 6 => [-1, 3, -3, 1]
    | 7 => [1, -2, 1]
    | 9 => [1, -2, 1]
    | 13 => [-1, 1]
    | 18 => [1, -2, 1]
    | 19 => [-1, 1]
    | 24 => [-1, 1]
    | 28 => [1]
    | _ => []
  | 30 =>
    match cy with
    | 6 => [1, -3, 4, -3, 1]
    | 7 => [-1, 3, -3, 1]
    | 9 => [-1, 3, -3, 1]
    | 11 => [1, -2, 1]
    | 13 => [1, -2, 1]
    | 14 => [-1, 1]
    | 18 => [-1, 2, -2, 1]
    | 19 => [1, -2, 1]
    | 24 => [1, -2, 1]
    | 27 => [-1, 1]
    | 28 => [-1, 1]
    | 30 => [1]
    | _ => []
  | 33 =>
    match cy with
    | 6 => [1, -2, 1]
    | 9 => [-1, 1]
    | 18 => [-1, 1]
    | 33 => [1]
    | _ => []
  | 35 =>
    match cy with
    | 6 => [-1, 3, -3, 1]
    | 7 => [1, -2, 1]
    | 9 => [1, -2, 1]
    | 11 => [-1, 1]
    | 18 => [1, -2, 1]
    | 19 => [-1, 1]
    | 33 => [-1, 1]
    | 35 => [1]
    | _ => []
  | 36 =>
    match cy with
    | 6 => [-1, 2, -2, 1]
    | 9 => [1, -2, 1]
    | 18 => [1, -2, 1]
    | 24 => [-1, 1]
    | 33 => [-1, 1]
    | 36 => [1]
    | _ => []
  | 39 =>
    match cy with
    | 6 => [1, -3, 4, -3, 1]
    | 7 => [-1, 2, -2, 1]
    | 9 => [-1, 3, -3, 1]
    | 11 => [1, -2, 1]
    | 18 => [-1, 3, -3, 1]
    | 19 => [1, -2, 1]
    | 24 => [1, -2, 1]
    | 27 => [-1, 1]
    | 33 => [1, -2, 1]
    | 35 => [-1, 1]
    | 36 => [-1, 1]
    | 39 => [1]
    | _ => []
  | 44 =>
    match cy with
    | 6 => [1, -3, 4, -3, 1]
    | 7 => [-1, 3, -3, 1]
    | 9 => [-1, 3, -3, 1]
    | 11 => [1, -2, 1]
    | 13 => [1, -2, 1]
    | 14 => [-1, 1]
    | 18 => [-1, 3, -3, 1]
    | 19 => [1, -2, 1]
    | 24 => [1, -2, 1]
    | 28 => [-1, 1]
    | 33 => [1, -2, 1]
    | 35 => [-1, 1]
    | 36 => [-1, 1]
    | 44 => [1]
    | _ => []
  | 45 =>
    match cy with
    | 6 => [-1, 3, -4, 4, -3, 1]
    | 7 => [1, -3, 4, -3, 1]
    | 9 => [1, -3, 4, -3, 1]
    | 11 => [-1, 3, -3, 1]
    | 13 => [-1, 2, -2, 1]
    | 14 => [1, -2, 1]
    | 18 => [1, -3, 4, -3, 1]
    | 19 => [-1, 3, -3, 1]
    | 24 => [-1, 3, -3, 1]
    | 27 => [1, -2, 1]
    | 28 => [1, -2, 1]
    | 30 => [-1, 1]
    | 33 => [-1, 2, -2, 1]
    | 35 => [1, -2, 1]
    | 36 => [1, -2, 1]
    | 39 => [-1, 1]
    | 44 => [-1, 1]
    | 45 => [1]
    | _ => []
  | 49 =>
    match cy with
    | 6 => [-1, 3, -3, 1]
    | 7 => [1, -2, 1]
    | 9 => [1, -2, 1]
    | 13 => [-1, 1]
    | 18 => [1, -2, 1]
    | 19 => [-1, 1]
    | 33 => [-1, 1]
    | 49 => [1]
    | _ => []
  | 50 =>
    match cy with
    | 6 => [1, -3, 4, -3, 1]
    | 7 => [-1, 3, -3, 1]
    | 9 => [-1, 3, -3, 1]
    | 11 => [1, -2, 1]
    | 13 => [1, -2, 1]
    | 14 => [-1, 1]
    | 18 => [-1, 2, -2, 1]
    | 19 => [1, -2, 1]
    | 33 => [1, -2, 1]
    | 35 => [-1, 1]
    | 49 => [-1, 1]
    | 50 => [1]
    | _ => []
  | 52 =>
    match cy with
    | 6 => [1, -3, 4, -3, 1]
    | 7 => [-1, 2, -2, 1]
    | 9 => [-1, 3, -3, 1]
    | 13 => [1, -2, 1]
    | 18 => [-1, 3, -3, 1]
    | 19 => [1, -2, 1]
    | 24 => [1, -2, 1]
    | 28 => [-1, 1]
    | 33 => [1, -2, 1]
    | 36 => [-1, 1]
    | 49 => [-1, 1]
    | 52 => [1]
    | _ => []
  | 54 =>
    match cy with
    | 6 => [-1, 3, -5, 5, -3, 1]
    | 7 => [1, -3, 4, -3, 1]
    | 9 => [1, -4, 6, -4, 1]
    | 11 => [-1, 3, -3, 1]
    | 13 => [-1, 3, -3, 1]
    | 14 => [1, -2, 1]
    | 18 => [1, -3, 4, -3, 1]
    | 19 => [-1, 3, -3, 1]
    | 24 => [-1, 3, -3, 1]
    | 27 => [1, -2, 1]
    | 28 => [1, -2, 1]
    | 30 => [-1, 1]
    | 33 => [-1, 3, -3, 1]
    | 35 => [1, -2, 1]
    | 36 => [1, -2, 1]
    | 39 => [-1, 1]
    | 49 => [1, -2, 1]
    | 50 => [-1, 1]
    | 52 => [-1, 1]
    | 54 => [1]
    | _ => []
  | 56 =>
    match cy with
    | 6 => [-1, 3, -4, 4, -3, 1]
    | 7 => [1, -3, 4, -3, 1]
    | 9 => [1, -3, 4, -3, 1]
    | 11 => [-1, 2, -2, 1]
    | 13 => [-1, 3, -3, 1]
    | 14 => [1, -2, 1]
    | 18 => [1, -3, 4, -3, 1]
    | 19 => [-1, 3, -3, 1]
    | 24 => [-1, 2, -2, 1]
    | 28 => [1, -2, 1]
    | 33 => [-1, 3, -3, 1]
    | 35 => [1, -2, 1]
    | 36 => [1, -2, 1]
    | 44 => [-1, 1]
    | 49 => [1, -2, 1]
    | 50 => [-1, 1]
    | 52 => [-1, 1]
    | 56 => [1]
    | _ => []
  | 57 =>
    match cy with
    | 6 => [1, -3, 4, -4, 4, -3, 1]
    | 7 => [-1, 3, -4, 4, -3, 1]
    | 9 => [-1, 3, -5, 5, -3, 1]
    | 11 => [1, -3, 4, -3, 1]
    | 13 => [1, -3, 4, -3, 1]
    | 14 => [-1, 3, -3, 1]
    | 18 => [-1, 3, -4, 4, -3, 1]
    | 19 => [1, -3, 4, -3, 1]
    | 24 => [1, -3, 4, -3, 1]
    | 27 => [-1, 2, -2, 1]
    | 28 => [-1, 3, -3, 1]
    | 30 => [1, -2, 1]
    | 33 => [1, -3, 4, -3, 1]
    | 35 => [-1, 3, -3, 1]
    | 36 => [-1, 3, -3, 1]
    | 39 => [1, -2, 1]
    | 44 => [1, -2, 1]
    | 45 => [-1, 1]
    | 49 => [-1, 2, -2, 1]
    | 50 => [1, -2, 1]
    | 52 => [1, -2, 1]
    | 54 => [-1, 1]
    | 56 => [-1, 1]
    | 57 => [1]
    | _ => []
  | _ => []

private def klR4Fast (y w : Perm 4) (k : Nat) : Int :=
  (klR4List (code4 y) (code4 w)).getD k 0

private theorem klR4_step_ok (fuel : Nat)
    (ih : ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel -> ∀ k : Nat,
      klRAux fuel y w k = klR4Fast y w k)
    (hstep : ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel + 1 ->
      ∀ k ∈ [0, 1, 2, 3, 4, 5, 6],
        (if !bruhatLe y w then polyZero k
         else if @ite _ (y = w) (Perm.decEq 4 y w) true false then polyOne k
         else match firstDescentAux w 4 with
           | none => polyZero k
           | some ⟨i, hi⟩ =>
             let ws := swapRight w i hi
             let ys := swapRight y i hi
             if (y.toFun ⟨i + 1, hi⟩).val < (y.toFun ⟨i, by omega⟩).val then
               klR4Fast ys ws k
             else
               polyAdd (polyShift1 (klR4Fast ys ws)) (polyMulQSub1 (klR4Fast y ws)) k) =
        klR4Fast y w k)
    (hdec : ∀ w ∈ allPerms 4, invLen w = fuel + 1 ->
      (match firstDescentAux w 4 with
      | none => true
      | some ⟨i, hi⟩ => decide (invLen (swapRight w i hi) = fuel)) = true) :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel + 1 -> ∀ k : Nat,
      klRAux (fuel + 1) y w k = klR4Fast y w k := by
  have list_getD_of_ge : ∀ (l : List Int) (k : Nat), l.length ≤ k -> l.getD k 0 = 0 := by
    intro l
    induction l with
    | nil => intro k _; rfl
    | cons a t iht =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ m => exact iht m (by simp at hk; omega)
  intro y hy w hw hlen k
  by_cases hk : k ≤ 6
  · have hkmem : k ∈ [0, 1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hs := hstep y hy w hw hlen k hkmem
    rw [← hs]
    dsimp only [klRAux]
    by_cases hb : (!bruhatLe y w) = true
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      by_cases heq : y = w
      · simp only [if_pos heq, ↓reduceIte]
      · simp only [if_neg heq, Bool.false_eq_true, ↓reduceIte]
        have hd := hdec w hw hlen
        cases hfd : firstDescentAux w 4 with
        | none => rfl
        | some idx =>
          rw [hfd] at hd
          cases idx with
          | mk i hi =>
            dsimp only at hd ⊢
            have hd' : invLen (swapRight w i hi) = fuel := decide_eq_true_eq.mp hd
            by_cases hyi : (y.toFun ⟨i + 1, hi⟩).val < (y.toFun ⟨i, by omega⟩).val
            · rw [if_pos hyi, if_pos hyi]
              exact ih _ (mem_allPerms 4 _) _ (mem_allPerms 4 _) hd' k
            · rw [if_neg hyi, if_neg hyi]
              dsimp only [polyAdd, polyShift1, polyMulQSub1]
              cases k with
              | zero =>
                dsimp only
                rw [ih _ (mem_allPerms 4 _) _ (mem_allPerms 4 _) hd' 0]
              | succ m =>
                dsimp only
                rw [ih _ (mem_allPerms 4 _) _ (mem_allPerms 4 _) hd' m,
                    ih _ (mem_allPerms 4 _) _ (mem_allPerms 4 _) hd' m,
                    ih _ (mem_allPerms 4 _) _ (mem_allPerms 4 _) hd' (m + 1)]
  · have hzero1 : klRAux (fuel + 1) y w k = 0 := by
      have hwle := s4_invLen_le w hw
      exact klRAux_zero_of_gt (fuel + 1) y w k (by omega)
    have hzero2 : klR4Fast y w k = 0 := by
      have hlen_l : (klR4List (code4 y) (code4 w)).length ≤ 7 := by
        have hall : ∀ y' ∈ allPerms 4, ∀ w' ∈ allPerms 4,
            (klR4List (code4 y') (code4 w')).length ≤ 7 := by decide
        exact hall y hy w hw
      dsimp only [klR4Fast]
      exact list_getD_of_ge _ _ (by omega)
    rw [hzero1, hzero2]

private theorem klR4_len0 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 0 -> ∀ k : Nat,
      klRAux 0 y w k = klR4Fast y w k := by
  intro y hy w hw hlen k
  by_cases hk : k ≤ 6
  · have hkmem : k ∈ [0, 1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h0 : ∀ y' ∈ allPerms 4, ∀ w' ∈ allPerms 4, invLen w' = 0 ->
        ∀ k' ∈ [0, 1, 2, 3, 4, 5, 6], klRAux 0 y' w' k' = klR4Fast y' w' k' := by decide
    exact h0 y hy w hw hlen k hkmem
  · have h1 : klRAux 0 y w k = 0 := klRAux_zero_of_gt 0 y w k (by omega)
    have hlen_l : (klR4List (code4 y) (code4 w)).length ≤ 7 := by
      have hall : ∀ y' ∈ allPerms 4, ∀ w' ∈ allPerms 4,
          (klR4List (code4 y') (code4 w')).length ≤ 7 := by decide
      exact hall y hy w hw
    have list_getD_of_ge : ∀ (l : List Int) (m : Nat), l.length ≤ m -> l.getD m 0 = 0 := by
      intro l
      induction l with
      | nil => intro m _; rfl
      | cons a t iht =>
        intro m hm
        cases m with
        | zero => simp at hm
        | succ r => exact iht r (by simp at hm; omega)
    have h2 : klR4Fast y w k = 0 := list_getD_of_ge _ _ (by omega)
    rw [h1, h2]

private theorem klR4_len1 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 1 -> ∀ k : Nat,
      klRAux 1 y w k = klR4Fast y w k :=
  klR4_step_ok 0 klR4_len0 (by decide) (by decide)

private theorem klR4_len2 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 2 -> ∀ k : Nat,
      klRAux 2 y w k = klR4Fast y w k :=
  klR4_step_ok 1 klR4_len1 (by decide) (by decide)

private theorem klR4_len3 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 3 -> ∀ k : Nat,
      klRAux 3 y w k = klR4Fast y w k :=
  klR4_step_ok 2 klR4_len2 (by decide) (by decide)

private theorem klR4_len4 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 4 -> ∀ k : Nat,
      klRAux 4 y w k = klR4Fast y w k :=
  klR4_step_ok 3 klR4_len3 (by decide) (by decide)

private theorem klR4_len5 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 5 -> ∀ k : Nat,
      klRAux 5 y w k = klR4Fast y w k :=
  klR4_step_ok 4 klR4_len4 (by decide) (by decide)

private theorem klR4_len6 :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = 6 -> ∀ k : Nat,
      klRAux 6 y w k = klR4Fast y w k :=
  klR4_step_ok 5 klR4_len5 (by decide) (by decide)

private theorem klR4_eq_fast (y w : Perm 4) (k : Nat) : klR y w k = klR4Fast y w k := by
  have hle := s4_invLen_le w (mem_allPerms 4 w)
  dsimp only [klR]
  match h : invLen w, hle with
  | 0, _ => exact klR4_len0 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 1, _ => exact klR4_len1 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 2, _ => exact klR4_len2 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 3, _ => exact klR4_len3 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 4, _ => exact klR4_len4 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 5, _ => exact klR4_len5 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k
  | 6, _ => exact klR4_len6 y (mem_allPerms 4 y) w (mem_allPerms 4 w) h k

private def allCodes4 : List Nat :=
  [57, 45, 39, 36, 54, 30, 27, 24, 52, 28, 19, 18, 56, 44, 35, 33, 50, 14, 11, 9, 49, 13, 7, 6]

private def invLen4ByCode (c : Nat) : Nat :=
  match c with
  | 6 => 0
  | 7 => 1 | 9 => 1 | 18 => 1
  | 11 => 2 | 13 => 2 | 19 => 2 | 24 => 2 | 33 => 2
  | 14 => 3 | 27 => 3 | 28 => 3 | 35 => 3 | 36 => 3 | 49 => 3
  | 30 => 4 | 39 => 4 | 44 => 4 | 50 => 4 | 52 => 4
  | 45 => 5 | 54 => 5 | 56 => 5
  | 57 => 6
  | _ => 0

private def isSingularCode4 (cy cw : Nat) : Bool :=
  (cy == 9 && cw == 44) ||
  (cy == 19 && cw == 54) ||
  (cy == 6 && cw == 44) ||
  (cy == 7 && cw == 54) ||
  (cy == 18 && cw == 54) ||
  (cy == 6 && cw == 54)

private def bruhatLeCode4 (cy cw : Nat) : Bool :=
  !(klR4List cy cw).isEmpty

private def bruhatLtCode4 (cy cw : Nat) : Bool :=
  (cy != cw) && bruhatLeCode4 cy cw

private def klP4Code (cy cw : Nat) (k : Nat) : Int :=
  if !bruhatLeCode4 cy cw then 0
  else if k = 0 then 1
  else if k = 1 && isSingularCode4 cy cw then 1
  else 0

private def klR4Code (cy cw : Nat) (k : Nat) : Int :=
  (klR4List cy cw).getD k 0

private def klRhs4Code (cy cw : Nat) (k : Nat) : Int :=
  listIntSum (allCodes4.map (fun cz =>
    if bruhatLtCode4 cy cz && bruhatLeCode4 cz cw then
      polyMul (klR4Code cy cz) (klP4Code cz cw) k
    else
      0))

private theorem s4_allCodes_eq : (allPerms 4).map code4 = allCodes4 := by decide

private theorem s4_invLen_code : ∀ p ∈ allPerms 4, invLen p = invLen4ByCode (code4 p) := by decide

private theorem s4_bruhatLe_code :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, bruhatLe y w = bruhatLeCode4 (code4 y) (code4 w) := by
  decide

private theorem s4_bruhatLt_code :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, bruhatLt y w = bruhatLtCode4 (code4 y) (code4 w) := by
  decide

private theorem s4_bruhatLe_of_eq_or_lt :
    ∀ z ∈ allPerms 4, ∀ w ∈ allPerms 4,
      (@ite _ (z = w) (Perm.decEq 4 z w) true (bruhatLt z w)) = bruhatLeCode4 (code4 z) (code4 w) := by
  decide

private theorem s4_singular_code :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4,
      isSingularPair4 y w = isSingularCode4 (code4 y) (code4 w) := by
  decide

private theorem klP4_eq_code (y w : Perm 4) (k : Nat) :
    klP4 y w k = klP4Code (code4 y) (code4 w) k := by
  dsimp only [klP4, klP4Code]
  rw [s4_bruhatLe_code y (mem_allPerms 4 y) w (mem_allPerms 4 w),
      s4_singular_code y (mem_allPerms 4 y) w (mem_allPerms 4 w)]

private theorem klRhs4_eq_code (y w : Perm 4) (k : Nat) :
    klRhs 4 klP4 y w k = klRhs4Code (code4 y) (code4 w) k := by
  dsimp only [klRhs, klRhs4Code]
  rw [← s4_allCodes_eq, List.map_map]
  apply listIntSum_congr
  intro z hz
  dsimp only [Function.comp]
  rw [s4_bruhatLt_code y (mem_allPerms 4 y) z hz,
      s4_bruhatLe_of_eq_or_lt z hz w (mem_allPerms 4 w)]
  by_cases hc : (bruhatLtCode4 (code4 y) (code4 z) && bruhatLeCode4 (code4 z) (code4 w)) = true
  · rw [if_pos hc, if_pos hc]
    dsimp only [polyMul]
    apply listIntSum_congr
    intro j _
    rw [klR4_eq_fast, klP4_eq_code]
    rfl
  · rw [if_neg hc, if_neg hc]

private theorem s4_bar_inv_code :
    ∀ cy ∈ allCodes4, ∀ cw ∈ allCodes4,
      bruhatLtCode4 cy cw = true ->
      ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7],
        polySub (polyRev (invLen4ByCode cw - invLen4ByCode cy) (klP4Code cy cw)) (klP4Code cy cw) k =
          klRhs4Code cy cw k := by
  decide

private theorem s4_bar_inv_fin :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7],
      bruhatLt y w = true ->
      polySub (polyRev (invLen w - invLen y) (klP4 y w)) (klP4 y w) k =
        klRhs 4 klP4 y w k := by
  intro y hy w hw k hk hlt
  rw [klRhs4_eq_code, s4_invLen_code w hw, s4_invLen_code y hy]
  have hcy : code4 y ∈ allCodes4 := by
    rw [← s4_allCodes_eq]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
  have hcw : code4 w ∈ allCodes4 := by
    rw [← s4_allCodes_eq]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hltc : bruhatLtCode4 (code4 y) (code4 w) = true := by
    rw [← s4_bruhatLt_code y hy w hw]; exact hlt
  have hmain := s4_bar_inv_code (code4 y) hcy (code4 w) hcw hltc k hk
  dsimp only [polySub, polyRev] at hmain ⊢
  rw [klP4_eq_code, klP4_eq_code]
  exact hmain

private theorem klP4_isKL : IsKLFamily 4 klP4 where
  zero_of_not_le y w hnot k := by
    dsimp only [klP4]
    rw [hnot]; rfl
  diag w k := by
    have hrefl : bruhatLe w w = true := s4_bruhat_refl w (mem_allPerms 4 w)
    dsimp only [klP4, polyOne]
    rw [hrefl]
    by_cases hk : k = 0
    · subst hk; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg hk]
      by_cases h1 : k = 1 ∧ isSingularPair4 w w = true
      · have hgt := s4_singular_deg w (mem_allPerms 4 w) w (mem_allPerms 4 w) h1.2
        omega
      · have hcond : (decide (k = 1) && isSingularPair4 w w) = false := by
          cases hs : isSingularPair4 w w
          · simp
          · have hk1 : k ≠ 1 := fun h => h1 ⟨h, hs⟩
            simp [hk1]
        have hif : ¬ (k = 1 ∧ isSingularPair4 w w = true) := h1
        simp [hif]
  deg_bound y w hylt k hk := by
    dsimp only [bruhatLt] at hylt
    have hpair := Bool.and_eq_true_iff.mp hylt
    have hlt : invLen y < invLen w := decide_eq_true_eq.mp hpair.2
    have hk0 : k ≠ 0 := by omega
    dsimp only [klP4]
    rw [hpair.1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg hk0]
    by_cases hs : isSingularPair4 y w = true
    · have hgt := s4_singular_deg y (mem_allPerms 4 y) w (mem_allPerms 4 w) hs
      have hk1 : k ≠ 1 := by omega
      simp [hk1]
    · simp [hs]
  bar_inv y w hylt k := by
    by_cases hk : k ≤ 7
    · have hkmem : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact s4_bar_inv_fin y (mem_allPerms 4 y) w (mem_allPerms 4 w) k hkmem hylt
    · have hwle : invLen w ≤ 6 := s4_invLen_le w (mem_allPerms 4 w)
      have hlhs : polySub (polyRev (invLen w - invLen y) (klP4 y w)) (klP4 y w) k = 0 := by
        dsimp only [polySub, polyRev, klP4]
        have h1 : ¬ (k ≤ invLen w - invLen y) := by omega
        have h2 : k ≠ 0 := by omega
        have h3 : k ≠ 1 := by omega
        rw [if_neg h1]
        cases bruhatLe y w <;> simp [h2, h3]
      have hrhs : klRhs 4 klP4 y w k = 0 := by
        dsimp only [klRhs]
        apply listIntSum_zero
        intro z hz
        by_cases hc : (bruhatLt y z && (@ite _ (z = w) (Perm.decEq 4 z w) true (bruhatLt z w))) = true
        · rw [if_pos hc]
          apply polyMul_zero_of_bounds (klR y z) (klP4 z w) 6 1
          · intro j hj
            exact klR_zero_of_gt y z j (Nat.lt_of_le_of_lt (s4_invLen_le z hz) hj)
          · intro j hj
            dsimp only [klP4]
            have h0 : j ≠ 0 := by omega
            have h1 : j ≠ 1 := by omega
            cases bruhatLe z w <;> simp [h0, h1]
          · omega
        · rw [if_neg hc]
      rw [hlhs, hrhs]

private def avoids3412and4231Bool (w : Perm 4) : Bool :=
  !(((w.toFun ⟨2, by omega⟩).val < (w.toFun ⟨3, by omega⟩).val &&
     (w.toFun ⟨3, by omega⟩).val < (w.toFun ⟨0, by omega⟩).val &&
     (w.toFun ⟨0, by omega⟩).val < (w.toFun ⟨1, by omega⟩).val) ||
    ((w.toFun ⟨3, by omega⟩).val < (w.toFun ⟨1, by omega⟩).val &&
     (w.toFun ⟨1, by omega⟩).val < (w.toFun ⟨2, by omega⟩).val &&
     (w.toFun ⟨2, by omega⟩).val < (w.toFun ⟨0, by omega⟩).val))

private theorem avoids4_iff_bool (w : Perm 4) :
    avoids3412and4231 w ↔ avoids3412and4231Bool w = true := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      (by decide) (by decide) (by decide)
    dsimp only [avoids3412and4231Bool]
    rw [Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · cases hval : decide ((w.toFun ⟨2, by omega⟩).val < (w.toFun ⟨3, by omega⟩).val) &&
          decide ((w.toFun ⟨3, by omega⟩).val < (w.toFun ⟨0, by omega⟩).val) &&
          decide ((w.toFun ⟨0, by omega⟩).val < (w.toFun ⟨1, by omega⟩).val)
      · rfl
      · have h12 := Bool.and_eq_true_iff.mp hval
        have h1 := Bool.and_eq_true_iff.mp h12.1
        exact False.elim (h0.1 ⟨decide_eq_true_eq.mp h1.1, decide_eq_true_eq.mp h1.2, decide_eq_true_eq.mp h12.2⟩)
    · cases hval : decide ((w.toFun ⟨3, by omega⟩).val < (w.toFun ⟨1, by omega⟩).val) &&
          decide ((w.toFun ⟨1, by omega⟩).val < (w.toFun ⟨2, by omega⟩).val) &&
          decide ((w.toFun ⟨2, by omega⟩).val < (w.toFun ⟨0, by omega⟩).val)
      · rfl
      · have h12 := Bool.and_eq_true_iff.mp hval
        have h1 := Bool.and_eq_true_iff.mp h12.1
        exact False.elim (h0.2 ⟨decide_eq_true_eq.mp h1.1, decide_eq_true_eq.mp h1.2, decide_eq_true_eq.mp h12.2⟩)
  · intro h i j k l hij hjk hkl
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hk : k = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl : l = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, hj, hk, hl]
    dsimp only [avoids3412and4231Bool] at h
    rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := h.1
      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3] at h1'
      exact Bool.noConfusion h1'
    · rintro ⟨h1, h2, h3⟩
      have h2' := h.2
      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3] at h2'
      exact Bool.noConfusion h2'

private theorem s4_ls_check :
    ∀ w ∈ allPerms 4,
      (avoids3412and4231Bool w = true ↔
        ∀ y ∈ allPerms 4, bruhatLe y w = true -> isSingularPair4 y w = false) := by
  decide

private theorem isSingularPair4_iff (y w : Perm 4) :
    isSingularPair4 y w = true ↔
      (y = perm1324 ∧ w = perm3412) ∨
      (y = perm2143 ∧ w = perm4231) ∨
      (y = perm1234 ∧ w = perm3412) ∨
      (y = perm1243 ∧ w = perm4231) ∨
      (y = perm2134 ∧ w = perm4231) ∨
      (y = perm1234 ∧ w = perm4231) := by
  dsimp only [isSingularPair4]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

private theorem part4 :
    ∃ P : Perm 4 -> Perm 4 -> Poly,
      IsKLFamily 4 P ∧
      (∀ w : Perm 4,
        (∀ y : Perm 4, bruhatLe y w = true -> ∀ i : Nat, 0 < i -> P y w i = 0) ↔
        avoids3412and4231 w) ∧
      (∀ y w : Perm 4, bruhatLt y w = true -> ∀ i : Nat, 0 < i ->
        (P y w i ≠ 0 ↔
          i = 1 ∧
            ((y = perm1324 ∧ w = perm3412) ∨
             (y = perm2143 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm3412) ∨
             (y = perm1243 ∧ w = perm4231) ∨
             (y = perm2134 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm4231)))) ∧
      (∀ y w : Perm 4, bruhatLe y w = true -> P y w 0 = 1) := by
  refine ⟨klP4, klP4_isKL, ?_, ?_, ?_⟩
  · intro w
    rw [avoids4_iff_bool, s4_ls_check w (mem_allPerms 4 w)]
    constructor
    · intro hall y _ hle
      have h1 := hall y hle 1 (by omega)
      dsimp only [klP4] at h1
      rw [hle] at h1
      cases hs : isSingularPair4 y w
      · rfl
      · simp [hs] at h1
    · intro hall y hle i hi
      have hs := hall y (mem_allPerms 4 y) hle
      dsimp only [klP4]
      rw [hle, hs]
      have h0 : i ≠ 0 := by omega
      simp [h0]
  · intro y w hylt i hi
    dsimp only [bruhatLt] at hylt
    have hle : bruhatLe y w = true := (Bool.and_eq_true_iff.mp hylt).1
    have h0 : i ≠ 0 := by omega
    rw [← isSingularPair4_iff y w]
    dsimp only [klP4]
    rw [hle]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg h0]
    by_cases hi1 : i = 1
    · subst hi1
      cases hs : isSingularPair4 y w <;> simp
    · simp [hi1]
  · intro y w hle
    dsimp only [klP4]
    rw [hle]; rfl

/-! ### Section 5: Strict top-degree vanishing gap witness in `S_4` -/

private theorem part5 (P : Perm 4 -> Perm 4 -> Poly) (hP : IsKLFamily 4 P) :
    bruhatLt perm1234 perm4231 = true ∧
    2 * 2 < invLen perm4231 - invLen perm1234 ∧
    P perm1234 perm4231 2 = 0 ∧
    P perm1234 perm4231 1 = 1 := by
  have hlt : bruhatLt perm1234 perm4231 = true := by decide
  have hlen : 2 * 2 < invLen perm4231 - invLen perm1234 := by decide
  have h2 : P perm1234 perm4231 2 = klP4 perm1234 perm4231 2 :=
    part1 4 P klP4 hP klP4_isKL perm1234 perm4231 hlt 2
  have h1 : P perm1234 perm4231 1 = klP4 perm1234 perm4231 1 :=
    part1 4 P klP4 hP klP4_isKL perm1234 perm4231 hlt 1
  refine ⟨hlt, hlen, ?_, ?_⟩
  · rw [h2]; decide
  · rw [h1]; decide

theorem main :
    (∀ (n : Nat) (P1 P2 : Perm n -> Perm n -> Poly),
      IsKLFamily n P1 -> IsKLFamily n P2 ->
      ∀ (y w : Perm n), bruhatLt y w = true -> ∀ k : Nat, P1 y w k = P2 y w k) ∧
    (∀ (n : Nat) (P : Perm n -> Perm n -> Poly),
      IsKLFamily n P ->
      ∀ (y w : Perm n), bruhatLt y w = true ->
      (∀ k : Nat, 2 * k < invLen w - invLen y -> P y w k = - klRhs n P y w k) ∧
      (invLen w - invLen y ≤ 2 -> ∀ i : Nat, 0 < i -> P y w i = 0)) ∧
    (∃ P : Perm 3 -> Perm 3 -> Poly,
      IsKLFamily 3 P ∧
      ∀ y w : Perm 3, bruhatLe y w = true ->
        P y w 0 = 1 ∧ ∀ i : Nat, 0 < i -> P y w i = 0) ∧
    (∃ P : Perm 4 -> Perm 4 -> Poly,
      IsKLFamily 4 P ∧
      (∀ w : Perm 4,
        (∀ y : Perm 4, bruhatLe y w = true -> ∀ i : Nat, 0 < i -> P y w i = 0) ↔
        avoids3412and4231 w) ∧
      (∀ y w : Perm 4, bruhatLt y w = true -> ∀ i : Nat, 0 < i ->
        (P y w i ≠ 0 ↔
          i = 1 ∧
            ((y = perm1324 ∧ w = perm3412) ∨
             (y = perm2143 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm3412) ∨
             (y = perm1243 ∧ w = perm4231) ∨
             (y = perm2134 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm4231)))) ∧
      (∀ y w : Perm 4, bruhatLe y w = true -> P y w 0 = 1)) ∧
    (∀ P : Perm 4 -> Perm 4 -> Poly,
      IsKLFamily 4 P ->
        bruhatLt perm1234 perm4231 = true ∧
        2 * 2 < invLen perm4231 - invLen perm1234 ∧
        P perm1234 perm4231 2 = 0 ∧
        P perm1234 perm4231 1 = 1) :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_503509

theorem OMA.solution : type_of% @OMA.S_mo_503509.main := OMA.P_mo_503509.main
