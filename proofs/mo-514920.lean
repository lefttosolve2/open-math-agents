import OMAStatements.S_mo_514920

open OMA.S_mo_514920 Polynomial Matrix

namespace P_mo_514920

private def bV (b : Bool) : ℤ := if b then 1 else 0

private noncomputable def sM (c : Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![X - C (bV c), -1; 1, 0]

private noncomputable def tM : List Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | c :: cs => sM c * tM cs

private theorem tMa (u v : List Bool) :
    tM (u ++ v) = tM u * tM v := by
  induction u with
  | nil => simp [tM]
  | cons c u ih => simp [tM, ih, mul_assoc]

private theorem dsM (c : Bool) : (sM c).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [sM]

private theorem dtM (b : List Bool) : (tM b).det = 1 := by
  induction b with
  | nil => simp [tM]
  | cons c b ih => simp [tM, Matrix.det_mul, dsM, ih]

private noncomputable def kM : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, 0; 0, -1]

private theorem kk : kM * kM = 1 := by
  simp [kM, Matrix.one_fin_two]

private theorem kcM (A B : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    (kM * A * kM) * (kM * B * kM) = kM * (A * B) * kM := by
  calc
    kM * A * kM * (kM * B * kM)
        = kM * A * (kM * kM) * B * kM := by simp only [mul_assoc]
    _ = kM * (A * B) * kM := by rw [kk]; simp only [mul_one, mul_assoc]

private theorem kcI (A : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    kM * (kM * A * kM) * kM = A := by
  calc
    kM * (kM * A * kM) * kM
        = (kM * kM) * A * (kM * kM) := by simp only [mul_assoc]
    _ = A := by rw [kk, one_mul, mul_one]

private theorem kcE (M : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    (kM * Mᵀ * kM) 0 0 = M 0 0 ∧
    (kM * Mᵀ * kM) 1 0 = -M 0 1 ∧
    (kM * Mᵀ * kM) 0 1 = -M 1 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp [kM]

private theorem ssT (c : Bool) :
    (sM c)ᵀ = kM * sM c * kM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [sM, kM]

private theorem ssE (c : Bool) :
    sM c = kM * (sM c)ᵀ * kM := by
  rw [ssT, kcI]

private theorem tMr (b : List Bool) :
    tM b.reverse = kM * (tM b)ᵀ * kM := by
  induction b with
  | nil => simp [tM, kk]
  | cons c b ih =>
    rw [List.reverse_cons, tMa, ih]
    have hc : tM [c] = kM * (sM c)ᵀ * kM := by
      simpa [tM] using ssE c
    rw [hc, kcM, tM, Matrix.transpose_mul]

private theorem subS (c : Bool) (cs : List Bool) :
    (tridiagMat (c :: cs)).charmatrix.submatrix Fin.succ Fin.succ =
      (tridiagMat cs).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ : Fin (cs.length + 1)) ≠ j.succ := (Fin.succ_injective _).ne hij
    simp [tridiagMat, hij, h1]

private theorem subOne (c d : Bool) (rest : List Bool) :
    ((tridiagMat (c :: d :: rest)).charmatrix.submatrix Fin.succ
      ((1 : Fin (rest.length + 2)).succAbove)).submatrix Fin.succ Fin.succ =
      (tridiagMat rest).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  have hs1 : (1 : Fin (rest.length + 2)).succAbove j.succ = j.succ.succ := by
    apply Fin.succAbove_of_le_castSucc
    simp [Fin.le_def]
  rw [hs1]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ.succ : Fin (rest.length + 2)) ≠ j.succ.succ := by
      intro h
      exact hij (Fin.succ_injective _ (Fin.succ_injective _ h))
    simp [tridiagMat, hij, h1]

private theorem cpCC (c d : Bool) (rest : List Bool) :
    (tridiagMat (c :: d :: rest)).charpoly =
      (X - C (bV c)) * (tridiagMat (d :: rest)).charpoly - (tridiagMat rest).charpoly := by
  dsimp only [Matrix.charpoly]
  rw [Matrix.det_succ_row_zero]
  let M := (tridiagMat (c :: d :: rest)).charmatrix
  change ∑ j : Fin (rest.length + 2),
      (-1 : ℤ[X]) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
      (X - C (bV c)) * (tridiagMat (d :: rest)).charmatrix.det -
        (tridiagMat rest).charmatrix.det
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest_zero : ∑ k : Fin rest.length,
      (-1 : ℤ[X]) ^ ((k.succ.succ : Fin (rest.length + 2)) : ℕ) *
        M 0 k.succ.succ * (M.submatrix Fin.succ k.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hM0 : M 0 k.succ.succ = 0 := by
      simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, tridiagMat]
      split_ifs <;> simp_all [Fin.ext_iff]
    simp [hM0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.val_succ, zero_add, pow_one, neg_mul]
  have hM00 : M 0 0 = X - C (bV c) := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply]
    simp [tridiagMat, bV]
    cases c <;> simp
  have hM01 : M 0 ((0 : Fin (rest.length + 1)).succ) = -1 := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero 0).symm]
    simp [tridiagMat]
  have hdet0 : (M.submatrix Fin.succ Fin.succ).det = (tridiagMat (d :: rest)).charmatrix.det :=
    congrArg Matrix.det (subS c (d :: rest))
  let N := M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ.succAbove)
  have hdet1 : N.det = -(tridiagMat rest).charmatrix.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol0 : ∑ k : Fin rest.length,
        (-1 : ℤ[X]) ^ (k.succ : ℕ) * N k.succ 0 * (N.submatrix k.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hN : N k.succ 0 = 0 := by
        dsimp only [N, M]
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
        · simp [tridiagMat, Fin.succAbove]
        · simp [Fin.ext_iff, Fin.succAbove]
      simp [hN]
    have hN00 : N 0 0 = -1 := by
      dsimp only [N, M]
      rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
      · simp [tridiagMat, Fin.succAbove]
      · simp [Fin.succAbove]
    have hNsub : (N.submatrix Fin.succ Fin.succ).det = (tridiagMat rest).charmatrix.det :=
      congrArg Matrix.det (subOne c d rest)
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [hN00, hNsub, hcol0]
    ring
  rw [hM00, hdet0, hM01]
  have hN_eq : M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ).succAbove = N := rfl
  simp only [Fin.val_succ] at hrest_zero
  rw [hN_eq, hdet1, hrest_zero]
  ring

private theorem tc00 (c d : Bool) (rest : List Bool) :
    tM (c :: d :: rest) 0 0 =
      (X - C (bV c)) * tM (d :: rest) 0 0 - tM rest 0 0 := by
  have h1 : tM (c :: d :: rest) = sM c * tM (d :: rest) := rfl
  have h2 : tM (d :: rest) 1 0 = tM rest 0 0 := by
    change (sM d * tM rest) 1 0 = tM rest 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [sM]
  rw [h1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [sM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  ring

private theorem cpeT (b : List Bool) :
    (tridiagMat b).charpoly = tM b 0 0 := by
  suffices ∀ n : ℕ, ∀ b : List Bool, b.length = n → (tridiagMat b).charpoly = tM b 0 0 from
    this b.length b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb
    cases b with
    | nil =>
      dsimp only [Matrix.charpoly]
      simp [tM]
    | cons c cs =>
      cases cs with
      | nil =>
        dsimp only [Matrix.charpoly]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp [Matrix.charmatrix_apply, tridiagMat, tM, sM, bV]
      | cons d rest =>
        rw [cpCC, tc00]
        have ih1 := ih (rest.length + 1) (by rw [← hb]; simp) (d :: rest) rfl
        have ih2 := ih rest.length (by rw [← hb]; simp) rest rfl
        rw [ih1, ih2]

private theorem cpR (b : List Bool) :
    (tridiagMat b.reverse).charpoly = (tridiagMat b).charpoly := by
  rw [cpeT, cpeT, tMr]
  exact (kcE (tM b)).1

private def bI {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ (i : ℕ) else 0

private theorem bIlt {n : ℕ} (b : Fin n → Bool) : bI b < 2 ^ n := by
  have h : ∀ (m : ℕ) (f : Fin m → Bool), (∑ i : Fin m, if f i then 2 ^ (i : ℕ) else 0) < 2 ^ m := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ihm =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have h1 := ihm (fun i => f i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
  exact h n b

private theorem bIinj {n : ℕ} : Function.Injective (@bI n) := by
  have h : ∀ (m : ℕ) (f g : Fin m → Bool),
      (∑ i : Fin m, if f i then 2 ^ (i : ℕ) else 0) =
      (∑ i : Fin m, if g i then 2 ^ (i : ℕ) else 0) → f = g := by
    intro m
    induction m with
    | zero => intro f g _; ext i; exact Fin.elim0 i
    | succ m ihm =>
      intro f g hfg
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hfg
      have hf : (∑ i : Fin m, if f i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
        bIlt (fun i => f i.castSucc)
      have hg : (∑ i : Fin m, if g i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
        bIlt (fun i => g i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last] at hfg
      have hlast : f (Fin.last m) = g (Fin.last m) := by
        cases hfl : f (Fin.last m) <;> cases hgl : g (Fin.last m) <;> simp_all; omega
      have hinit : (fun i : Fin m => f i.castSucc) = (fun i : Fin m => g i.castSucc) := by
        apply ihm
        cases hfl : f (Fin.last m) <;> cases hgl : g (Fin.last m) <;> simp_all
      ext i
      exact Fin.lastCases (by simp [hlast]) (fun j => by simpa using congrFun hinit j) i
  exact h n

private noncomputable def rC (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => bI b ≤ bI (b ∘ Fin.rev)

private noncomputable def pS (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => b ∘ Fin.rev = b

private theorem psrC (n : ℕ) : pS n ⊆ rC n := by
  intro b hb
  simp only [pS, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp [rC, hb]

private theorem pscl (n : ℕ) : (pS n).card ≤ 2 ^ ((n + 1) / 2) := by
  let half : (Fin n → Bool) → (Fin ((n + 1) / 2) → Bool) :=
    fun b i => b ⟨i.1, by omega⟩
  have hinj : Set.InjOn half (pS n) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, pS, Finset.mem_filter] at ha hb
    have ha' := ha.2
    have hb' := hb.2
    ext j
    by_cases hj : (j : ℕ) < (n + 1) / 2
    · exact congrFun hab ⟨j.1, hj⟩
    · have hjr : (j.rev : ℕ) < (n + 1) / 2 := by
        simp [Fin.val_rev]
        omega
      have h1 : a j = a j.rev := by simpa using (congrFun ha' j).symm
      have h2 : b j = b j.rev := by simpa using (congrFun hb' j).symm
      rw [h1, h2]
      exact congrFun hab ⟨j.rev.1, hjr⟩
  calc
    (pS n).card ≤ ((pS n).image half).card := (Finset.card_image_of_injOn hinj).ge
    _ ≤ (Finset.univ : Finset (Fin ((n + 1) / 2) → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ ((n + 1) / 2) := by simp

private theorem rCcf (n : ℕ) :
    2 * (rC n).card = 2 ^ n + (pS n).card := by
  let rF : (Fin n → Bool) → (Fin n → Bool) := fun b => b ∘ Fin.rev
  have hrev_inv : ∀ b, rF (rF b) = b := by
    intro b; ext i; simp [rF]
  have hrev_inj : Function.Injective rF := fun a b h => by
    rw [← hrev_inv a, ← hrev_inv b, h]
  let Q := Finset.univ \ pS n
  let R1 := rC n \ pS n
  have hR1_sub : R1 ⊆ Q := by
    intro b hb
    simp only [R1, Q, Finset.mem_sdiff, Finset.mem_univ, true_and] at hb ⊢
    exact hb.2
  have himg_sub : R1.image rF ⊆ Q := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, pS, Finset.mem_filter]
    intro hfix
    have h2 : rF a = a := by
      change rF (rF a) = rF a at hfix
      rw [hrev_inv] at hfix
      exact hfix.symm
    simp only [R1, Finset.mem_sdiff, pS, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2 h2
  have hdisj : Disjoint R1 (R1.image rF) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rcases Finset.mem_image.mp hb2 with ⟨a, ha, rfl⟩
    simp only [R1, Finset.mem_sdiff, rC, pS, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 ha
    have hle1 : bI (rF a) ≤ bI a := by simpa [rF, hrev_inv] using hb1.1
    have hle2 : bI a ≤ bI (rF a) := ha.1
    have heq : a = rF a := bIinj (le_antisymm hle2 hle1)
    exact ha.2 heq.symm
  have hunion : R1 ∪ R1.image rF = Q := by
    apply Finset.Subset.antisymm (Finset.union_subset hR1_sub himg_sub)
    intro b hb
    simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, pS, Finset.mem_filter] at hb
    by_cases hle : bI b ≤ bI (rF b)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, by simpa [pS] using hb⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨rF b, ?_, hrev_inv b⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change bI (rF b) ≤ bI (rF (rF b))
        rw [hrev_inv]
        omega
      · simp only [pS, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hfix
        apply hb
        change rF (rF b) = rF b at hfix
        rw [hrev_inv] at hfix
        exact hfix.symm
  have hQcard : 2 * R1.card = Q.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_image_of_injective _ hrev_inj] at this
    omega
  have hRcard : (rC n).card = R1.card + (pS n).card := by
    have := Finset.card_sdiff_add_card_inter (rC n) (pS n)
    rw [Finset.inter_eq_right.mpr (psrC n)] at this
    exact this.symm
  have hQtotal : Q.card + (pS n).card = 2 ^ n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n → Bool)) (pS n)
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
    exact this
  omega

private theorem rCcl (n : ℕ) (hn : 0 < n) :
    (rC n).card ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1) := by
  have h1 := rCcf n
  have h2 := pscl n
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ']
  have hhalf_pos : 0 < (n + 1) / 2 := by omega
  have hpow2 : 2 ^ ((n + 1) / 2) = 2 * 2 ^ ((n + 1) / 2 - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hhalf_pos.ne'
    rw [hm]
    simp [pow_succ']
  omega

private theorem irE (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).image (fun b => (tridiagMat (List.ofFn b)).charpoly) =
      (rC n).image (fun b => (tridiagMat (List.ofFn b)).charpoly) := by
  apply Finset.Subset.antisymm
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨b, _, rfl⟩
    by_cases hle : bI b ≤ bI (b ∘ Fin.rev)
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨b ∘ Fin.rev, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcomp : (b ∘ Fin.rev) ∘ Fin.rev = b := by ext i; simp
        rw [hcomp]; omega
      · have hrev : List.ofFn (b ∘ Fin.rev) = (List.ofFn b).reverse := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply,
              List.length_ofFn]
            congr 1
            ext
            simp [Fin.val_rev]
            omega
        rw [hrev, cpR]
  · exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem dcu (n : ℕ) (hn : 0 < n) :
    distinctCharpolyCount n ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1) := by
  rw [distinctCharpolyCount, irE]
  exact (Finset.card_image_le).trans (rCcl n hn)

private noncomputable def cT (Q : Matrix (Fin 2) (Fin 2) ℤ[X]) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![Q 0 0, 0; Q 1 0, 1]

private noncomputable def bM (p r : ℤ[X]) (c : Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![p * (X - C (bV c)) - r, -1; 1, 0]

private noncomputable def bP (p r : ℤ[X]) : List Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | c :: cs => bM p r c * bP p r cs

private theorem bPa (p r : ℤ[X]) (u v : List Bool) :
    bP p r (u ++ v) = bP p r u * bP p r v := by
  induction u with
  | nil => simp [bP]
  | cons c u ih => simp [bP, ih, mul_assoc]

private theorem bbT (p r : ℤ[X]) (c : Bool) :
    (bM p r c)ᵀ = kM * bM p r c * kM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [bM, kM]

private theorem bbE (p r : ℤ[X]) (c : Bool) :
    bM p r c = kM * (bM p r c)ᵀ * kM := by
  rw [bbT, kcI]

private theorem bPr (p r : ℤ[X]) (s : List Bool) :
    bP p r s.reverse = kM * (bP p r s)ᵀ * kM := by
  induction s with
  | nil => simp [bP, kk]
  | cons c s ih =>
    rw [List.reverse_cons, bPa, ih]
    have hc : bP p r [c] = kM * (bM p r c)ᵀ * kM := by
      simpa [bP] using bbE p r c
    rw [hc, kcM, bP, Matrix.transpose_mul]

private theorem iwS (Q : Matrix (Fin 2) (Fin 2) ℤ[X]) (hdet : Q.det = 1) (c : Bool) :
    Q * sM c * cT Q = cT Q * bM (Q 0 0) (Q 1 0 - Q 0 1) c := by
  have hd : Q 0 0 * Q 1 1 = 1 + Q 0 1 * Q 1 0 := by
    have h : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    linear_combination h
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [sM, cT, bM, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    try ring
    try (rw [show Q 1 1 * Q 0 0 = Q 0 0 * Q 1 1 from mul_comm _ _, hd]; ring)

private def iL (w : List Bool) : List Bool → List Bool
  | [] => w
  | c :: cs => w ++ [c] ++ iL w cs

private theorem iLl (w s : List Bool) :
    (iL w s).length = (s.length + 1) * w.length + s.length := by
  induction s with
  | nil => simp [iL]
  | cons c s ih =>
    simp [iL, ih]
    ring

private theorem iLr (w s : List Bool) :
    (iL w s).reverse = iL w.reverse s.reverse := by
  induction s with
  | nil => simp [iL]
  | cons c s ih =>
    simp only [iL, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      ih]
    clear ih
    have happ : ∀ t : List Bool, iL w.reverse (t ++ [c]) =
        iL w.reverse t ++ [c] ++ w.reverse := by
      intro t
      induction t with
      | nil => simp [iL]
      | cons d t iht => simp [iL, iht, List.append_assoc]
    simpa [List.append_assoc] using (happ s.reverse).symm

private theorem tIc (w s : List Bool) :
    (tM (iL w s)).mulVec ![1, 0] =
      (cT (tM w)).mulVec
        ((bP (tM w 0 0) (tM w 1 0 - tM w 0 1) s).mulVec ![1, 0]) := by
  let Q := tM w
  have hQdet : Q.det = 1 := dtM w
  induction s with
  | nil =>
    ext i
    fin_cases i <;> simp [iL, bP, cT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | cons c s ih =>
    change (tM (w ++ [c] ++ iL w s)).mulVec ![1, 0] = _
    rw [List.append_assoc, tMa, tMa]
    simp only [tM, mul_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      iwS (tM w) (dtM w) c,
      ← Matrix.mulVec_mulVec]
    simp only [bP, Matrix.mulVec_mulVec]

private theorem tIe (w s : List Bool) :
    let Q := tM w
    let p := Q 0 0
    let r := Q 1 0 - Q 0 1
    let B := bP p r s
    tM (iL w s) 0 0 = p * B 0 0 ∧
    tM (iL w s) 1 0 - tM (iL w s) 0 1 =
      r * B 0 0 + (B 1 0 - B 0 1) := by
  intro Q p r B
  have hv := tIc w s
  have hv0 : tM (iL w s) 0 0 = p * B 0 0 := by
    have h := congrFun hv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cT, Q, p, B] using h
  have hv1 : tM (iL w s) 1 0 = Q 1 0 * B 0 0 + B 1 0 := by
    have h := congrFun hv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cT, Q, B] using h
  have hrev := tIc w.reverse s.reverse
  have hQ' := kcE Q
  rw [← tMr] at hQ'
  have hQ'00 : tM w.reverse 0 0 = p := hQ'.1
  have hQ'10 : tM w.reverse 1 0 = -Q 0 1 := hQ'.2.1
  have hQ'01 : tM w.reverse 0 1 = -Q 1 0 := hQ'.2.2
  have hr' : tM w.reverse 1 0 - tM w.reverse 0 1 = r := by
    rw [hQ'10, hQ'01]; simp [r]; ring
  have hBrev := kcE B
  rw [← bPr] at hBrev
  have hBrev00 : bP p r s.reverse 0 0 = B 0 0 := hBrev.1
  have hBrev10 : bP p r s.reverse 1 0 = -B 0 1 := hBrev.2.1
  have hMrev0 := kcE (tM (iL w s))
  rw [← tMr, iLr] at hMrev0
  have hMrev : tM (iL w.reverse s.reverse) 1 0 = -tM (iL w s) 0 1 :=
    hMrev0.2.1
  have hv_rev1 := congrFun hrev 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cT, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero, one_mul] at hv_rev1
  dsimp only [Q, p, r, B] at hQ'00 hr' hQ'10 hBrev00 hBrev10
  rw [hQ'00, hr', hQ'10, hBrev00, hBrev10, hMrev] at hv_rev1
  have hv01 : tM (iL w s) 0 1 = Q 0 1 * B 0 0 + B 0 1 := by
    calc
      tM (iL w s) 0 1
          = -(-tM (iL w s) 0 1) := by ring
      _ = -(-Q 0 1 * B 0 0 + -B 0 1) := by rw [hv_rev1]
      _ = Q 0 1 * B 0 0 + B 0 1 := by ring
  refine ⟨hv0, ?_⟩
  rw [hv1, hv01]
  simp [r]
  ring

private theorem bsT (w : List Bool) (x y : Bool) :
    tM (w ++ [x] ++ w ++ [y] ++ w) 0 0 =
      tM (w ++ [y] ++ w ++ [x] ++ w) 0 0 ∧
    (tM (w ++ [x] ++ w ++ [y] ++ w) 1 0 - tM (w ++ [x] ++ w ++ [y] ++ w) 0 1) =
      (tM (w ++ [y] ++ w ++ [x] ++ w) 1 0 - tM (w ++ [y] ++ w ++ [x] ++ w) 0 1) := by
  have h1 : w ++ [x] ++ w ++ [y] ++ w = iL w [x, y] := by
    simp [iL, List.append_assoc]
  have h2 : w ++ [y] ++ w ++ [x] ++ w = iL w [y, x] := by
    simp [iL, List.append_assoc]
  rw [h1, h2]
  have e1 := tIe w [x, y]
  have e2 := tIe w [y, x]
  have hB := kcE (bP (tM w 0 0) (tM w 1 0 - tM w 0 1) [x, y])
  have hBrev : bP (tM w 0 0) (tM w 1 0 - tM w 0 1) [y, x] =
      kM * (bP (tM w 0 0) (tM w 1 0 - tM w 0 1) [x, y])ᵀ * kM := by
    simpa using bPr (tM w 0 0) (tM w 1 0 - tM w 0 1) [x, y]
  rw [← hBrev] at hB
  dsimp only at e1 e2
  rw [e1.1, e2.1, e1.2, e2.2, hB.1, hB.2.1, hB.2.2]
  refine ⟨rfl, ?_⟩
  ring

private theorem bsC (w : List Bool) (x y : Bool) :
    (tridiagMat (w ++ [x] ++ w ++ [y] ++ w)).charpoly =
      (tridiagMat (w ++ [y] ++ w ++ [x] ++ w)).charpoly := by
  rw [cpeT, cpeT]
  exact (bsT w x y).1

private theorem leS {a b c d : List Bool} (hl : a.length = c.length)
    (heq : a ++ b = c ++ d) : a = c ∧ b = d := by
  have h1 := congrArg (List.take a.length) heq
  rw [List.take_left, hl, List.take_left] at h1
  refine ⟨h1, ?_⟩
  rw [h1] at heq
  exact List.append_cancel_left heq

private theorem bsN {w1 w2 : List Bool} {x1 y1 x2 y2 : Bool}
    (hlen : w1.length = w2.length)
    (heq : w1 ++ [x1] ++ w1 ++ [y1] ++ w1 = w2 ++ [x2] ++ w2 ++ [y2] ++ w2) :
    w1 = w2 ∧ x1 = x2 ∧ y1 = y2 := by
  simp only [List.append_assoc] at heq
  obtain ⟨hw, hr1⟩ := leS hlen heq
  subst hw
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr1
  obtain ⟨hx, hr2⟩ := hr1
  subst hx
  have hr3 := List.append_cancel_left hr2
  exact ⟨rfl, rfl, (List.cons.inj hr3).1⟩

private theorem bsD (w : List Bool) (x y : Bool) (hxy : x ≠ y)
    (hpal : w ≠ w.reverse) :
    w ++ [x] ++ w ++ [y] ++ w ≠ w ++ [y] ++ w ++ [x] ++ w ∧
    (w ++ [x] ++ w ++ [y] ++ w).reverse ≠ w ++ [y] ++ w ++ [x] ++ w := by
  constructor
  · intro h
    obtain ⟨_, hx, _⟩ := bsN rfl h
    exact hxy hx
  · intro h
    have hrev : (w ++ [x] ++ w ++ [y] ++ w).reverse =
        w.reverse ++ [y] ++ w.reverse ++ [x] ++ w.reverse := by
      simp [List.append_assoc]
    rw [hrev] at h
    obtain ⟨hw, _, _⟩ := bsN (by simp) h
    exact hpal hw.symm

private def fam : ℕ → Finset (List Bool)
  | 0 => {[false, true], [true, false]}
  | j + 1 => (fam j).biUnion fun w =>
      {w ++ [false] ++ w ++ [true] ++ w, w ++ [true] ++ w ++ [false] ++ w}

private theorem famP (j : ℕ) :
    (∀ w ∈ fam j, w.length = 3 ^ (j + 1) - 1 ∧ w.reverse ∈ fam j ∧ w ≠ w.reverse) ∧
    (fam j).card = 2 ^ (j + 1) ∧
    ∃ p r : ℤ[X], ∀ w ∈ fam j, tM w 0 0 = p ∧ tM w 1 0 - tM w 0 1 = r := by
  induction j with
  | zero =>
    have h01_ne : ([false, true] : List Bool) ≠ [true, false] := by decide
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> decide
    · simp [fam, h01_ne]
    · refine ⟨tM [false, true] 0 0, tM [false, true] 1 0 - tM [false, true] 0 1, ?_⟩
      intro w hw
      simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · have hrev : ([true, false] : List Bool) = ([false, true] : List Bool).reverse := rfl
        have hk := kcE (tM [false, true])
        rw [hrev, tMr, hk.1, hk.2.1, hk.2.2]
        refine ⟨rfl, ?_⟩
        ring
  | succ j ih =>
    rcases ih with ⟨ih_mem, ih_card, p, r, ih_pr⟩
    have hpow_pos : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hlen_step : 3 * (3 ^ (j + 1) - 1) + 2 = 3 ^ (j + 2) - 1 := by
      have : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := by ring
      omega
    have hmem : ∀ w ∈ fam (j + 1),
        w.length = 3 ^ (j + 2) - 1 ∧ w.reverse ∈ fam (j + 1) ∧ w ≠ w.reverse := by
      intro u hu
      simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with ⟨w, hw, rfl | rfl⟩
      · obtain ⟨hwlen, hwrev, hwnp⟩ := ih_mem w hw
        refine ⟨by simp [List.length_append, hwlen]; omega, ?_, ?_⟩
        · simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨w.reverse, hwrev, Or.inr ?_⟩
          simp [List.append_assoc]
        · intro heq
          have hrev : (w ++ [false] ++ w ++ [true] ++ w).reverse =
              w.reverse ++ [true] ++ w.reverse ++ [false] ++ w.reverse := by
            simp [List.append_assoc]
          rw [hrev] at heq
          obtain ⟨hw', _⟩ := bsN (by simp) heq
          exact hwnp hw'
      · obtain ⟨hwlen, hwrev, hwnp⟩ := ih_mem w hw
        refine ⟨by simp [List.length_append, hwlen]; omega, ?_, ?_⟩
        · simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨w.reverse, hwrev, Or.inl ?_⟩
          simp [List.append_assoc]
        · intro heq
          have hrev : (w ++ [true] ++ w ++ [false] ++ w).reverse =
              w.reverse ++ [false] ++ w.reverse ++ [true] ++ w.reverse := by
            simp [List.append_assoc]
          rw [hrev] at heq
          obtain ⟨hw', _⟩ := bsN (by simp) heq
          exact hwnp hw'
    have hcard : (fam (j + 1)).card = 2 ^ (j + 2) := by
      have hdisj : ∀ w1 ∈ fam j, ∀ w2 ∈ fam j, w1 ≠ w2 →
          Disjoint
            ({w1 ++ [false] ++ w1 ++ [true] ++ w1, w1 ++ [true] ++ w1 ++ [false] ++ w1} : Finset (List Bool))
            ({w2 ++ [false] ++ w2 ++ [true] ++ w2, w2 ++ [true] ++ w2 ++ [false] ++ w2} : Finset (List Bool)) := by
        intro w1 hw1 w2 hw2 hne
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hl : w1.length = w2.length := by rw [(ih_mem w1 hw1).1, (ih_mem w2 hw2).1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hne (bsN hl h).1
        · exact hne (bsN hl h).1
        · exact hne (bsN hl h).1
        · exact hne (bsN hl h).1
      rw [fam, Finset.card_biUnion hdisj]
      have hpair : ∀ w ∈ fam j,
          ({w ++ [false] ++ w ++ [true] ++ w, w ++ [true] ++ w ++ [false] ++ w} : Finset (List Bool)).card = 2 := by
        intro w hw
        apply Finset.card_pair
        intro h
        have := (bsN rfl h).2.1
        contradiction
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, ih_card]
      ring
    refine ⟨hmem, hcard, ?_⟩
    let B0 := bP p r [false, true]
    refine ⟨p * B0 0 0, r * B0 0 0 + (B0 1 0 - B0 0 1), ?_⟩
    intro u hu
    simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨w, hw, rfl | rfl⟩
    · have hwpr := ih_pr w hw
      have h1 : w ++ [false] ++ w ++ [true] ++ w = iL w [false, true] := by
        simp [iL, List.append_assoc]
      rw [h1]
      have e := tIe w [false, true]
      dsimp only at e
      rw [hwpr.1, hwpr.2] at e
      exact e
    · have hwpr := ih_pr w hw
      have h1 : w ++ [true] ++ w ++ [false] ++ w = iL w [true, false] := by
        simp [iL, List.append_assoc]
      rw [h1]
      have e := tIe w [true, false]
      dsimp only at e
      rw [hwpr.1, hwpr.2] at e
      have hB := kcE B0
      have hBrev : bP p r [true, false] = kM * B0ᵀ * kM := by
        simpa [B0] using bPr p r [false, true]
      rw [← hBrev] at hB
      rw [e.1, e.2, hB.1, hB.2.1, hB.2.2]
      refine ⟨rfl, ?_⟩
      ring

private theorem gapB (k : ℕ) (hk : 1 ≤ k) :
    distinctCharpolyCount (3 * k + 2) + (2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1)) ≤
      2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1) := by
  let n := 3 * k + 2
  let f : (Fin n → Bool) → ℤ[X] := fun b => (tridiagMat (List.ofFn b)).charpoly
  let rF : ∀ m, (Fin m → Bool) → (Fin m → Bool) := fun _ b => b ∘ Fin.rev
  let Wnp : Finset (Fin k → Bool) :=
    Finset.univ.filter fun w => bI w < bI (rF k w)
  have hWnp_card : 2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1) ≤ Wnp.card := by
    have htot := rCcf k
    have hpal := pscl k
    have hsplit : (rC k).card = Wnp.card + (pS k).card := by
      have hsub : pS k ⊆ rC k := psrC k
      have hsdiff : rC k \ pS k = Wnp := by
        ext w
        simp only [Finset.mem_sdiff, rC, pS, Wnp, Finset.mem_filter, Finset.mem_univ,
          true_and, rF]
        constructor
        · rintro ⟨hle, hne⟩
          exact lt_of_le_of_ne hle fun h => hne (bIinj h).symm
        · intro hlt
          refine ⟨hlt.le, fun h => ?_⟩
          rw [h] at hlt
          exact lt_irrefl _ hlt
      rw [← hsdiff]
      exact (Finset.card_sdiff_add_card_inter (rC k) (pS k)).symm.trans (by
        rw [Finset.inter_eq_right.mpr hsub])
    have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ']
    have hhalf_pos : 0 < (k + 1) / 2 := by omega
    have hpow2 : 2 ^ ((k + 1) / 2) = 2 * 2 ^ ((k + 1) / 2 - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hhalf_pos.ne'
      rw [hm]; simp [pow_succ']
    omega
  let tF (L : List Bool) (hL : L.length = n) : Fin n → Bool := fun i => L[i.1]'(by omega)
  let mL (w : Fin k → Bool) (x y : Bool) : List Bool :=
    List.ofFn w ++ [x] ++ List.ofFn w ++ [y] ++ List.ofFn w
  have mkLen : ∀ w x y, (mL w x y).length = n := by
    intro w x y; simp [mL, n]; omega
  let mU (w : Fin k → Bool) : Fin n → Bool := tF (mL w false true) (mkLen w false true)
  let mV (w : Fin k → Bool) : Fin n → Bool := tF (mL w true false) (mkLen w true false)
  let cN (b : Fin n → Bool) : Fin n → Bool :=
    if bI b ≤ bI (rF n b) then b else rF n b
  have hcanon_mem : ∀ b, cN b ∈ rC n := by
    intro b
    simp only [cN]
    split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change bI (rF n b) ≤ bI (rF n (rF n b))
      have hrr : rF n (rF n b) = b := by ext i; simp [rF]
      rw [hrr]; omega
  have hofFn_toFn : ∀ (L : List Bool) (hL : L.length = n), List.ofFn (tF L hL) = L := by
    intro L hL
    exact List.ext_getElem (by rw [List.length_ofFn, hL]) fun i _ _ => by rw [List.getElem_ofFn]
  have hofFn_rev : ∀ b : Fin n → Bool, List.ofFn (rF n b) = (List.ofFn b).reverse := by
    intro b
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_reverse, List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_reverse, rF, Function.comp_apply,
        List.length_ofFn]
      congr 1; ext; simp [Fin.val_rev]; omega
  have hcanon_f : ∀ b, f (cN b) = f b := by
    intro b
    simp only [cN]
    split_ifs
    · rfl
    · dsimp only [f]; rw [hofFn_rev, cpR]
  have hcanon_case : ∀ (w : Fin k → Bool) (x y : Bool),
      (List.take k (List.ofFn (cN (tF (mL w x y) (mkLen w x y)))) = List.ofFn w ∧
        (cN (tF (mL w x y) (mkLen w x y))) ⟨k, by omega⟩ = x) ∨
      (List.take k (List.ofFn (cN (tF (mL w x y) (mkLen w x y)))) = (List.ofFn w).reverse ∧
        (cN (tF (mL w x y) (mkLen w x y))) ⟨k, by omega⟩ = y) := by
    intro w x y
    simp only [cN]
    split_ifs
    · left
      refine ⟨?_, ?_⟩
      · rw [hofFn_toFn _ (mkLen w x y)]
        simp [mL, List.append_assoc]
      · simp [tF, mL, List.append_assoc]
    · right
      have hrev_mk : (mL w x y).reverse =
          (List.ofFn w).reverse ++ [y] ++ (List.ofFn w).reverse ++ [x] ++ (List.ofFn w).reverse := by
        simp [mL, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [hofFn_rev, hofFn_toFn _ (mkLen w x y), hrev_mk]
        simp [List.append_assoc]
      · change (tF (mL w x y) (mkLen w x y)) (Fin.rev ⟨k, by omega⟩) = y
        have hsplit : mL w x y = (List.ofFn w ++ [x] ++ List.ofFn w) ++ ([y] ++ List.ofFn w) := by
          simp [mL, List.append_assoc]
        have hzero : n - (k + 1) - (k + (0 + 1) + k) = 0 := by dsimp only [n]; omega
        simp only [tF, Fin.val_rev, hsplit]
        rw [List.getElem_append_right (by simp [List.length_append, List.length_ofFn]; dsimp only [n]; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
          List.cons_append, List.nil_append]
        simp [hzero]
  have hofFn_rev_k : ∀ w : Fin k → Bool, List.ofFn (rF k w) = (List.ofFn w).reverse := by
    intro w
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_reverse, rF, Function.comp_apply,
        List.length_ofFn]
      congr 1; ext; simp [Fin.val_rev]; omega
  have hW_inj : ∀ w1 ∈ Wnp, ∀ w2 ∈ Wnp,
      (List.ofFn w1 = List.ofFn w2 ∨ List.ofFn w1 = (List.ofFn w2).reverse) ∨
      ((List.ofFn w1).reverse = List.ofFn w2 ∨ (List.ofFn w1).reverse = (List.ofFn w2).reverse) →
      w1 = w2 := by
    intro w1 hw1 w2 hw2 h
    simp only [Wnp, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hrr : ∀ w : Fin k → Bool, rF k (rF k w) = w := fun w => by ext i; simp [rF]
    have hrev_inj : Function.Injective (rF k) := fun a b hab => by
      rw [← hrr a, ← hrr b, hab]
    rcases h with (h | h) | (h | h)
    · exact List.ofFn_injective h
    · rw [← hofFn_rev_k w2] at h
      have heq : w1 = rF k w2 := List.ofFn_injective h
      subst heq
      rw [hrr] at hw1
      omega
    · rw [← hofFn_rev_k w1] at h
      have heq : rF k w1 = w2 := List.ofFn_injective h
      subst heq
      rw [hrr] at hw2
      omega
    · rw [← hofFn_rev_k w1, ← hofFn_rev_k w2] at h
      exact hrev_inj (List.ofFn_injective h)
  let U := Wnp.image fun w => cN (mU w)
  let V := Wnp.image fun w => cN (mV w)
  have hU_sub : U ⊆ rC n := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    exact hcanon_mem _
  have hV_sub : V ⊆ rC n := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    exact hcanon_mem _
  have hUV_disj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro b hbU hbV
    rcases Finset.mem_image.mp hbU with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp hbV with ⟨w2, hw2, hEq⟩
    have hrr : ∀ w : Fin k → Bool, rF k (rF k w) = w := fun w => by ext i; simp [rF]
    simp only [Wnp, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rcases hcanon_case w1 false true with ⟨ht1, hk1⟩ | ⟨ht1, hk1⟩ <;>
      rcases hcanon_case w2 true false with ⟨ht2, hk2⟩ | ⟨ht2, hk2⟩
    · have hbit := congrArg (fun g => g ⟨k, by omega⟩) hEq
      change cN (mV w2) ⟨k, _⟩ = cN (mU w1) ⟨k, _⟩ at hbit
      change cN (mU w1) ⟨k, _⟩ = false at hk1
      change cN (mV w2) ⟨k, _⟩ = true at hk2
      rw [hk1, hk2] at hbit
      contradiction
    · have htake : List.ofFn w1 = (List.ofFn w2).reverse := by
        change List.take k (List.ofFn (cN (mU w1))) = List.ofFn w1 at ht1
        change List.take k (List.ofFn (cN (mV w2))) = (List.ofFn w2).reverse at ht2
        rw [← ht1, ← ht2, hEq]
      rw [← hofFn_rev_k w2] at htake
      have heq := List.ofFn_injective htake
      subst heq
      rw [hrr] at hw1
      omega
    · have htake : (List.ofFn w1).reverse = List.ofFn w2 := by
        change List.take k (List.ofFn (cN (mU w1))) = (List.ofFn w1).reverse at ht1
        change List.take k (List.ofFn (cN (mV w2))) = List.ofFn w2 at ht2
        rw [← ht1, ← ht2, hEq]
      rw [← hofFn_rev_k w1] at htake
      have heq := List.ofFn_injective htake
      subst heq
      rw [hrr] at hw2
      omega
    · have hbit := congrArg (fun g => g ⟨k, by omega⟩) hEq
      change cN (mV w2) ⟨k, _⟩ = cN (mU w1) ⟨k, _⟩ at hbit
      change cN (mU w1) ⟨k, _⟩ = true at hk1
      change cN (mV w2) ⟨k, _⟩ = false at hk2
      rw [hk1, hk2] at hbit
      contradiction
  have hV_inj : Set.InjOn (fun w => cN (mV w)) Wnp := by
    intro w1 hw1 w2 hw2 hEq
    have ht := congrArg (fun b => List.take k (List.ofFn b)) hEq
    rcases hcanon_case w1 true false with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases hcanon_case w2 true false with ⟨h2, _⟩ | ⟨h2, _⟩
    · apply hW_inj w1 hw1 w2 hw2
      left; left; change List.take k (List.ofFn (cN (mV w1))) = _ at h1
      change List.take k (List.ofFn (cN (mV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      left; right; change List.take k (List.ofFn (cN (mV w1))) = _ at h1
      change List.take k (List.ofFn (cN (mV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      right; left; change List.take k (List.ofFn (cN (mV w1))) = _ at h1
      change List.take k (List.ofFn (cN (mV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      right; right; change List.take k (List.ofFn (cN (mV w1))) = _ at h1
      change List.take k (List.ofFn (cN (mV w2))) = _ at h2
      rw [← h1, ← h2, ht]
  have hV_card : V.card = Wnp.card := Finset.card_image_of_injOn hV_inj
  have himg_sub : (rC n).image f ⊆ (rC n \ V).image f := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
    by_cases hbV : b ∈ V
    · rcases Finset.mem_image.mp hbV with ⟨w, hw, rfl⟩
      refine Finset.mem_image.mpr ⟨cN (mU w), ?_, ?_⟩
      · exact Finset.mem_sdiff.mpr ⟨hU_sub (Finset.mem_image_of_mem _ hw),
          Finset.disjoint_left.mp hUV_disj (Finset.mem_image_of_mem _ hw)⟩
      · rw [hcanon_f, hcanon_f]
        dsimp only [f, mU, mV]
        rw [hofFn_toFn _ (mkLen w false true), hofFn_toFn _ (mkLen w true false)]
        exact bsC (List.ofFn w) false true
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbV⟩, rfl⟩
  have hcount_le : distinctCharpolyCount n ≤ (rC n).card - Wnp.card := by
    rw [distinctCharpolyCount, irE]
    calc
      ((rC n).image f).card ≤ ((rC n \ V).image f).card := Finset.card_le_card himg_sub
      _ ≤ (rC n \ V).card := Finset.card_image_le
      _ = (rC n).card - V.card := Finset.card_sdiff_of_subset hV_sub
      _ = (rC n).card - Wnp.card := by rw [hV_card]
  have hW_le_R : Wnp.card ≤ (rC n).card := by
    rw [← hV_card]
    exact Finset.card_le_card hV_sub
  have hR_le : (rC n).card ≤ 2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1) := by
    have h := rCcl n (by omega)
    simpa [n] using h
  dsimp only [n] at hcount_le hW_le_R hR_le
  omega

private theorem ASq :
    (tM [false, true]) ^ 2 = ((X : ℤ[X]) ^ 2 - X - 2) • tM [false, true] - 1 := by
  rw [sq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [tM, sM, bV, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem APw (k : ℕ) :
    ∃ α β : ℤ[X], (tM [false, true]) ^ k = α • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) + β • tM [false, true] := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨α, β, hk⟩
    refine ⟨-β, α + β * (X ^ 2 - X - 2), ?_⟩
    rw [pow_succ, hk, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, ASq]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem ecP (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : List Bool,
      u.length = 2 * k + 6 ∧ v.length = 2 * k + 6 ∧
      u ≠ v ∧ u.reverse ≠ v ∧
      (tridiagMat u).charpoly = (tridiagMat v).charpoly := by
  let rep01 : List Bool := (List.replicate k [false, true]).flatten
  let u := [false, false] ++ rep01 ++ [true, false, true, true]
  let v := [false, false, true, false] ++ rep01 ++ [true, true]
  have hrep_len : rep01.length = 2 * k := by
    simp [rep01, List.length_flatten, List.map_replicate, List.sum_replicate]
    ring
  have hu_len : u.length = 2 * k + 6 := by simp [u, hrep_len]
  have hv_len : v.length = 2 * k + 6 := by simp [v, hrep_len]
  have hu_ne_v : u ≠ v := by
    intro h
    have h2 := congrArg (fun l => l[2]?) h
    have hrep_head : ∃ tl, rep01 = false :: true :: tl := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨(List.replicate m [false, true]).flatten, by simp [rep01, List.replicate_succ]⟩
    rcases hrep_head with ⟨tl, htl⟩
    simp [u, v, htl] at h2
  have hurev_ne_v : u.reverse ≠ v := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h
    have hu_last : u.reverse[0]? = some true := by
      have : u = ([false, false] ++ rep01 ++ [true, false, true]) ++ [true] := by
        simp [u, List.append_assoc]
      rw [this]
      simp [List.reverse_append]
    have hv_head : v[0]? = some false := by simp [v]
    rw [hu_last, hv_head] at h0
    contradiction
  have htrans_rep : tM rep01 = (tM [false, true]) ^ k := by
    have haux : ∀ m : ℕ, tM (List.replicate m [false, true]).flatten =
        (tM [false, true]) ^ m := by
      intro m
      induction m with
      | zero => simp [tM]
      | succ m ih =>
        simp only [List.replicate_succ, List.flatten_cons, tMa, ih, pow_succ']
    exact haux k
  have hchar : (tridiagMat u).charpoly = (tridiagMat v).charpoly := by
    rw [cpeT, cpeT]
    have htu : tM u = tM [false, false] * (tM [false, true]) ^ k *
        tM [true, false] * tM [true, true] := by
      have hu_eq : u = [false, false] ++ (rep01 ++ ([true, false] ++ [true, true])) := by
        simp [u, List.append_assoc]
      rw [hu_eq, tMa, tMa, tMa, htrans_rep]
      simp [mul_assoc]
    have htv : tM v = tM [false, false] * tM [true, false] *
        (tM [false, true]) ^ k * tM [true, true] := by
      have hv_eq : v = ([false, false] ++ [true, false]) ++ (rep01 ++ [true, true]) := by
        simp [v, List.append_assoc]
      rw [hv_eq, tMa, tMa, tMa, htrans_rep]
      simp [mul_assoc]
    rcases APw k with ⟨α, β, hpow⟩
    rw [htu, htv, hpow]
    have hbase : (tM [false, false] * tM [false, true] *
        tM [true, false] * tM [true, true]) 0 0 =
        (tM [false, false] * tM [true, false] *
        tM [false, true] * tM [true, true]) 0 0 := by
      have h00 : tM [false, false] = !![X ^ 2 - 1, -X; X, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [tM, sM, bV]
        all_goals try ring
      have h01 : tM [false, true] = !![X ^ 2 - X - 1, -X; X - 1, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [tM, sM, bV]
        all_goals try ring
      have h10 : tM [true, false] = !![X ^ 2 - X - 1, 1 - X; X, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [tM, sM, bV]
        all_goals try ring
      have h11 : tM [true, true] = !![(X - 1) ^ 2 - 1, -(X - 1); X - 1, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [tM, sM, bV]
        all_goals try ring
      rw [h00, h01, h10, h11]
      simp
      try ring
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hbase]
  exact ⟨u, v, hu_len, hv_len, hu_ne_v, hurev_ne_v, hchar⟩

end P_mo_514920

theorem OMA.solution : type_of% @OMA.S_mo_514920.main := by
  refine ⟨P_mo_514920.cpR, P_mo_514920.dcu, ?_, ?_,
    P_mo_514920.gapB, P_mo_514920.ecP⟩
  · intro w x y
    exact ⟨P_mo_514920.bsC w x y, P_mo_514920.bsD w x y⟩
  · intro j
    obtain ⟨hmem, hcard, p, _, hp⟩ := P_mo_514920.famP j
    exact ⟨P_mo_514920.fam j, hcard, hmem, p, fun w hw => by
      rw [P_mo_514920.cpeT, (hp w hw).1]⟩
