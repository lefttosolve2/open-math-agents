import OMAStatements.S_mo_249940

namespace OMA.P_mo_249940

open OMA.S_mo_249940

/-!
# Proof of OMA.S_mo_249940.main
-/

/-! ## Section 1: Basic Perm, List, and Sum Lemmas -/

private theorem perm_ext {n : Nat} {p q : Perm n} (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have hfun : p.toFun = q.toFun := funext h
  cases p with
  | mk pf pi pl pr =>
    cases q with
    | mk qf qi ql qr =>
      dsimp only at hfun
      subst hfun
      have hinv : pi = qi := by
        funext x
        have h1 := pr x
        have h2 := qr x
        have h3 := congrArg pi (h1.trans h2.symm)
        rw [pl, pl] at h3
        exact h3
      subst hinv
      rfl

private theorem perm_mul_one {n : Nat} (p : Perm n) : Perm.mul p (Perm.one n) = p :=
  perm_ext (fun _ => rfl)

private theorem perm_one_mul {n : Nat} (p : Perm n) : Perm.mul (Perm.one n) p = p :=
  perm_ext (fun _ => rfl)

private theorem perm_inv_one (n : Nat) : Perm.inv (Perm.one n) = Perm.one n :=
  perm_ext (fun _ => rfl)

private theorem perm_simpleRefl_inv (n i : Nat) (hi : i + 1 < n) :
    Perm.inv (Perm.simpleRefl n i hi) = Perm.simpleRefl n i hi :=
  perm_ext (fun _ => rfl)

private theorem perm_simpleRefl_mul_self (n i : Nat) (hi : i + 1 < n) :
    Perm.mul (Perm.simpleRefl n i hi) (Perm.simpleRefl n i hi) = Perm.one n :=
  perm_ext (fun x => (Perm.simpleRefl n i hi).left_inv x)

private theorem perm_simpleRefl_ne_one (n i : Nat) (hi : i + 1 < n) :
    Perm.simpleRefl n i hi ≠ Perm.one n := by
  intro heq
  have h := congrArg (fun p : Perm n => (p.toFun ⟨i, by omega⟩).val) heq
  dsimp only [Perm.simpleRefl, Perm.one, id] at h
  rw [if_pos rfl] at h
  dsimp only at h
  omega

private theorem listIntSum_congr {α : Type} (l : List α) (f g : α -> Int)
    (h : ∀ x ∈ l, f x = g x) :
    listIntSum (l.map f) = listIntSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, listIntSum, List.foldr] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listIntSum_zero {α : Type} (l : List α) (f : α -> Int)
    (h : ∀ x ∈ l, f x = 0) :
    listIntSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, listIntSum, List.foldr] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rfl

private theorem listIntSum_single {α : Type} [DecidableEq α] (l : List α) (a : α) (f : α -> Int)
    (hnd : l.Nodup) (hmem : a ∈ l) (hz : ∀ x ∈ l, x ≠ a -> f x = 0) :
    listIntSum (l.map f) = f a := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    dsimp only [List.map, listIntSum, List.foldr]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      have htz : listIntSum (t.map f) = 0 :=
        listIntSum_zero t f (fun x hx => hz x (List.mem_cons_of_mem b hx) (fun hxb => hnd'.1 (hxb ▸ hx)))
      dsimp only [listIntSum] at htz
      rw [htz, Int.add_zero]
    · have hbz : f b = 0 := hz b (List.mem_cons_self ..) hba
      have hat : a ∈ t := by
        cases hmem with
        | head => exact False.elim (hba rfl)
        | tail _ h => exact h
      have hih := ih hnd'.2 hat (fun x hx hxa => hz x (List.mem_cons_of_mem b hx) hxa)
      dsimp only [listIntSum] at hih
      rw [hbz, hih, Int.zero_add]

private theorem algSum_congr {α K : Type} [Field K] (l : List α) (f g : α -> K)
    (h : ∀ x ∈ l, f x = g x) :
    algSum (l.map f) = algSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, algSum, List.foldr] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem algSum_zero {α K : Type} [Field K] (l : List α) (f : α -> K)
    (h : ∀ x ∈ l, f x = 0) :
    algSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.map, algSum, List.foldr] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), zero_add]

private theorem algSum_add {α K : Type} [Field K] (l : List α) (f g : α -> K) :
    algSum (l.map (fun x => f x + g x)) = algSum (l.map f) + algSum (l.map g) := by
  induction l with
  | nil =>
    dsimp only [List.map, algSum, List.foldr]
    rw [add_zero]
  | cons a t ih =>
    dsimp only [List.map, algSum, List.foldr] at ih ⊢
    rw [ih]
    rw [add_assoc, add_assoc]
    apply congrArg (f a + ·)
    rw [← add_assoc (g a), add_comm (g a), add_assoc]

private theorem algSum_single {α K : Type} [Field K] [DecidableEq α]
    (l : List α) (a : α) (f : α -> K)
    (hnd : l.Nodup) (hmem : a ∈ l) (hz : ∀ x ∈ l, x ≠ a -> f x = 0) :
    algSum (l.map f) = f a := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    dsimp only [List.map, algSum, List.foldr]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      have htz : algSum (t.map f) = 0 :=
        algSum_zero t f (fun x hx => hz x (List.mem_cons_of_mem b hx) (fun hxb => hnd'.1 (hxb ▸ hx)))
      dsimp only [algSum] at htz
      rw [htz, add_zero]
    · have hbz : f b = 0 := hz b (List.mem_cons_self ..) hba
      have hat : a ∈ t := by
        cases hmem with
        | head => exact False.elim (hba rfl)
        | tail _ h => exact h
      have hih := ih hnd'.2 hat (fun x hx hxa => hz x (List.mem_cons_of_mem b hx) hxa)
      dsimp only [algSum] at hih
      rw [hbz, hih, zero_add]

private theorem algSum_split_one {α K : Type} [Field K] [DecidableEq α]
    (l : List α) (a : α) (f : α -> K)
    (hnd : l.Nodup) (hmem : a ∈ l) :
    algSum (l.map f) = f a + algSum (l.map (fun x => if x = a then 0 else f x)) := by
  have hfn : ∀ x ∈ l, f x = (if x = a then f x else 0) + (if x = a then 0 else f x) := by
    intro x _
    by_cases hx : x = a
    · rw [if_pos hx, if_pos hx, add_zero]
    · rw [if_neg hx, if_neg hx, zero_add]
  rw [algSum_congr l f _ hfn, algSum_add]
  have h1 : algSum (l.map (fun x => if x = a then f x else 0)) = f a := by
    rw [algSum_single l a (fun x => if x = a then f x else 0) hnd hmem
          (fun x _ hxa => if_neg hxa), if_pos rfl]
  rw [h1]

private theorem algSum_two {α K : Type} [Field K] [DecidableEq α]
    (l : List α) (a b : α) (f : α -> K)
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hz : ∀ x ∈ l, x ≠ a -> x ≠ b -> f x = 0) :
    algSum (l.map f) = f a + f b := by
  rw [algSum_split_one l a f hnd ha]
  have h2 : algSum (l.map (fun x => if x = a then 0 else f x)) = f b := by
    rw [algSum_single l b (fun x => if x = a then 0 else f x) hnd hb
          (fun x hx hxb => by
            by_cases hxa : x = a
            · rw [if_pos hxa]
            · rw [if_neg hxa]; exact hz x hx hxa hxb),
        if_neg hab.symm]
  rw [h2]

/-! ## Section 2: Completeness and Nodup of allPerms -/

private def permDeleteLast {n : Nat} (p : Perm (n + 1)) : Perm n :=
  let pos := p.invFun ⟨n, by omega⟩
  let f : Fin n -> Fin n := fun i =>
    if h : i.val < pos.val then
      have hne : p.toFun ⟨i.val, by omega⟩ ≠ ⟨n, by omega⟩ := by
        intro heq
        have hinv := congrArg p.invFun heq
        rw [p.left_inv] at hinv
        have hv : i.val = pos.val := congrArg Fin.val hinv
        omega
      ⟨(p.toFun ⟨i.val, by omega⟩).val, by
        have hlt := (p.toFun ⟨i.val, by omega⟩).isLt
        have hne' : (p.toFun ⟨i.val, by omega⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega⟩
    else
      have hne : p.toFun ⟨i.val + 1, by omega⟩ ≠ ⟨n, by omega⟩ := by
        intro heq
        have hinv := congrArg p.invFun heq
        rw [p.left_inv] at hinv
        have hv : i.val + 1 = pos.val := congrArg Fin.val hinv
        omega
      ⟨(p.toFun ⟨i.val + 1, by omega⟩).val, by
        have hlt := (p.toFun ⟨i.val + 1, by omega⟩).isLt
        have hne' : (p.toFun ⟨i.val + 1, by omega⟩).val ≠ n := fun hv => hne (Fin.ext hv)
        omega⟩
  let g : Fin n -> Fin n := fun j =>
    let q := p.invFun ⟨j.val, by omega⟩
    have hne : q ≠ pos := by
      intro heq
      have hf := congrArg p.toFun heq
      rw [p.right_inv, p.right_inv] at hf
      have hv : j.val = n := congrArg Fin.val hf
      omega
    if hq : q.val < pos.val then
      ⟨q.val, by omega⟩
    else
      have hne' : q.val ≠ pos.val := fun hv => hne (Fin.ext hv)
      ⟨q.val - 1, by omega⟩
  { toFun := f
    invFun := g
    left_inv := by
      intro i
      dsimp only [f, g]
      by_cases h : i.val < pos.val
      · rw [dif_pos h]
        have hli : p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, by omega⟩ = ⟨i.val, by omega⟩ :=
          p.left_inv ⟨i.val, by omega⟩
        have hv : (p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, by omega⟩).val = i.val :=
          congrArg Fin.val hli
        dsimp only
        rw [dif_pos (by omega)]
        exact Fin.ext hv
      · rw [dif_neg h]
        have hli : p.invFun ⟨(p.toFun ⟨i.val + 1, by omega⟩).val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
          p.left_inv ⟨i.val + 1, by omega⟩
        have hv : (p.invFun ⟨(p.toFun ⟨i.val + 1, by omega⟩).val, by omega⟩).val = i.val + 1 :=
          congrArg Fin.val hli
        dsimp only
        rw [dif_neg (by omega)]
        exact Fin.ext (by dsimp; rw [hv]; omega)
    right_inv := by
      intro j
      dsimp only [f, g]
      by_cases hq : (p.invFun ⟨j.val, by omega⟩).val < pos.val
      · rw [dif_pos hq]
        dsimp only
        rw [dif_pos hq]
        have hri : p.toFun (p.invFun ⟨j.val, by omega⟩) = ⟨j.val, by omega⟩ :=
          p.right_inv ⟨j.val, by omega⟩
        exact Fin.ext (by dsimp; exact congrArg Fin.val hri)
      · rw [dif_neg hq]
        dsimp only
        have hne : p.invFun ⟨j.val, by omega⟩ ≠ pos := by
          intro heq
          have hf := congrArg p.toFun heq
          rw [p.right_inv, p.right_inv] at hf
          have hv : j.val = n := congrArg Fin.val hf
          omega
        have hne' : (p.invFun ⟨j.val, by omega⟩).val ≠ pos.val := fun hv => hne (Fin.ext hv)
        rw [dif_neg (by omega)]
        have hqe : (⟨(p.invFun ⟨j.val, by omega⟩).val - 1 + 1, by omega⟩ : Fin (n + 1)) =
            p.invFun ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hri : p.toFun ⟨(p.invFun ⟨j.val, by omega⟩).val - 1 + 1, by omega⟩ =
            ⟨j.val, by omega⟩ := by
          rw [hqe]; exact p.right_inv ⟨j.val, by omega⟩
        exact Fin.ext (by dsimp; exact congrArg Fin.val hri) }

private theorem insertAt_deleteLast {n : Nat} (p : Perm (n + 1)) :
    Perm.insertAt (p.invFun ⟨n, by omega⟩) (permDeleteLast p) = p := by
  apply perm_ext
  intro i
  dsimp only [Perm.insertAt, permDeleteLast]
  by_cases h1 : i.val < (p.invFun ⟨n, by omega⟩).val
  · rw [dif_pos h1]
    exact Fin.ext (by dsimp; rw [dif_pos h1])
  · rw [dif_neg h1]
    by_cases h2 : i.val = (p.invFun ⟨n, by omega⟩).val
    · rw [dif_pos h2]
      have hieq : i = p.invFun ⟨n, by omega⟩ := Fin.ext h2
      rw [hieq, p.right_inv]
    · rw [dif_neg h2]
      have hge : ¬ (i.val - 1 < (p.invFun ⟨n, by omega⟩).val) := by omega
      have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      exact Fin.ext (by dsimp; rw [dif_neg hge]; dsimp; rw [heq])

private theorem insertAt_inj {n : Nat} {pos1 pos2 : Fin (n + 1)} {p1 p2 : Perm n}
    (h : Perm.insertAt pos1 p1 = Perm.insertAt pos2 p2) :
    pos1 = pos2 ∧ p1 = p2 := by
  have hpos : pos1 = pos2 := by
    have h1 := congrArg (fun q : Perm (n + 1) => q.invFun ⟨n, by omega⟩) h
    dsimp only [Perm.insertAt] at h1
    rw [dif_neg (Nat.lt_irrefl n), dif_neg (Nat.lt_irrefl n)] at h1
    exact h1
  subst hpos
  refine ⟨rfl, perm_ext (fun i => ?_)⟩
  by_cases h1 : i.val < pos1.val
  · have hf := congrArg (fun q : Perm (n + 1) => (q.toFun ⟨i.val, by omega⟩).val) h
    dsimp only [Perm.insertAt] at hf
    rw [dif_pos h1, dif_pos h1] at hf
    exact Fin.ext hf
  · have hf := congrArg (fun q : Perm (n + 1) => (q.toFun ⟨i.val + 1, by omega⟩).val) h
    dsimp only [Perm.insertAt] at hf
    have hlt1 : ¬ (i.val + 1 < pos1.val) := by omega
    have heq1 : ¬ (i.val + 1 = pos1.val) := by omega
    rw [dif_neg hlt1, dif_neg heq1, dif_neg hlt1, dif_neg heq1] at hf
    dsimp only at hf
    have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp)
    rw [hi] at hf
    exact Fin.ext hf

private theorem mem_allPerms : ∀ (n : Nat) (p : Perm n), p ∈ allPerms n := by
  intro n
  induction n with
  | zero =>
    intro p
    dsimp only [allPerms]
    have h1 : p = Perm.one 0 := perm_ext (fun i => Fin.elim0 i)
    rw [h1]
    exact List.mem_cons_self ..
  | succ n ih =>
    intro p
    dsimp only [allPerms]
    rw [List.mem_flatMap]
    refine ⟨p.invFun ⟨n, by omega⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    exact ⟨permDeleteLast p, ih (permDeleteLast p), insertAt_deleteLast p⟩

private theorem nodup_map_inj {α β : Type} (f : α -> β) (hinj : ∀ x y, f x = f y -> x = y)
    (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hl' := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl'.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hbt, hba⟩
    exact hl'.1 (hinj b a hba ▸ hbt)

private theorem nodup_filter_aux {α : Type} (p : α -> Bool) (l : List α) (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hl' := List.nodup_cons.mp hl
    dsimp only [List.filter]
    cases p a
    · exact ih hl'.2
    · rw [List.nodup_cons]
      refine ⟨fun h => hl'.1 (List.mem_filter.mp h).1, ih hl'.2⟩

private theorem nodup_flatMap_aux {α β : Type} (l : List α) (f : α -> List β)
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b -> ∀ x, x ∈ f a -> x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have hl' := List.nodup_cons.mp hl
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hl'.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc)
    · intro x hxa y hyt hxy
      subst hxy
      rw [List.mem_flatMap] at hyt
      rcases hyt with ⟨b, hbt, hxb⟩
      have hab : a ≠ b := fun h => hl'.1 (h ▸ hbt)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hab x hxa hxb

private theorem allPerms_nodup : ∀ (n : Nat), (allPerms n).Nodup := by
  intro n
  induction n with
  | zero =>
    dsimp only [allPerms]
    rw [List.nodup_cons]
    exact ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    dsimp only [allPerms]
    apply nodup_flatMap_aux
    · exact List.nodup_finRange (n + 1)
    · intro pos _
      exact nodup_map_inj (Perm.insertAt pos) (fun _ _ h => (insertAt_inj h).2) (allPerms n) ih
    · intro pos1 _ pos2 _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨p1, _, rfl⟩
      rcases hx2 with ⟨p2, _, h2⟩
      exact hne (insertAt_inj h2).1.symm

/-! ## Section 3: Bruhat Order, Ehresmann Rank Sum, and Unitriangular Basis Theorem -/

private theorem bruhatLe_refl {n : Nat} (w : Perm n) : bruhatLe w w = true := by
  dsimp only [bruhatLe]
  rw [List.all_eq_true]
  intro i _
  rw [List.all_eq_true]
  intro j _
  exact decide_eq_true (Nat.le_refl _)

private theorem bruhatLe_iff {n : Nat} (y w : Perm n) :
    bruhatLe y w = true ↔ ∀ i j : Fin n, rankEntry w i j ≤ rankEntry y i j := by
  dsimp only [bruhatLe]
  rw [List.all_eq_true]
  constructor
  · intro h i j
    have hi := h i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    exact decide_eq_true_eq.mp (hi j (List.mem_finRange j))
  · intro h i _
    rw [List.all_eq_true]
    intro j _
    exact decide_eq_true (h i j)

private def listNatSum (l : List Nat) : Nat :=
  l.foldr (· + ·) 0

private def rankSum {n : Nat} (w : Perm n) : Nat :=
  listNatSum ((List.finRange n).map (fun i =>
    listNatSum ((List.finRange n).map (fun j => rankEntry w i j))))

private theorem listNatSum_le {α : Type} (l : List α) (f g : α -> Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    listNatSum (l.map f) ≤ listNatSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    dsimp only [List.map, listNatSum, List.foldr]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    dsimp only [listNatSum] at ht
    omega

private theorem listNatSum_eq_imp_forall_eq {α : Type} (l : List α) (f g : α -> Nat)
    (hle : ∀ x ∈ l, f x ≤ g x)
    (heq : listNatSum (l.map f) = listNatSum (l.map g)) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    dsimp only [List.map, listNatSum, List.foldr] at heq
    have ha := hle a (List.mem_cons_self ..)
    have ht := listNatSum_le t f g (fun x hx => hle x (List.mem_cons_of_mem a hx))
    dsimp only [listNatSum] at ht
    have haeq : f a = g a := by omega
    have hteq : listNatSum (t.map f) = listNatSum (t.map g) := by
      dsimp only [listNatSum]; omega
    intro x hx
    cases hx with
    | head => exact haeq
    | tail _ hxt => exact ih (fun z hz => hle z (List.mem_cons_of_mem a hz)) hteq x hxt

private theorem filter_length_split {α : Type} (l : List α) (p q : α -> Bool)
    (hdisj : ∀ x ∈ l, p x = true -> q x = false) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hih := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    dsimp only [List.filter]
    cases hp : p a
    · cases hq : q a
      · simp only [Bool.false_or]; exact hih
      · simp only [Bool.false_or, List.length]; omega
    · have hq : q a = false := hdisj a (List.mem_cons_self ..) hp
      rw [hq]
      simp only [Bool.true_or, List.length]; omega

private theorem filter_length_single {α : Type} [DecidableEq α] (l : List α) (a : α) (p : α -> Bool)
    (hnd : l.Nodup) (hmem : a ∈ l) (hother : ∀ x ∈ l, x ≠ a -> p x = false) :
    (l.filter p).length = if p a then 1 else 0 := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [List.filter]
    by_cases hba : b = a
    · subst hba
      have ht : t.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hne : x ≠ b := fun h => hnd'.1 (h ▸ hx)
        rw [hother x (List.mem_cons_of_mem b hx) hne]
        decide
      cases hpb : p b
      · rw [ht]; rfl
      · rw [ht]; rfl
    · have hpb : p b = false := hother b (List.mem_cons_self ..) hba
      rw [hpb]
      have hat : a ∈ t := by
        cases hmem with
        | head => exact False.elim (hba rfl)
        | tail _ h => exact h
      exact ih hnd'.2 hat (fun x hx hxa => hother x (List.mem_cons_of_mem b hx) hxa)

private theorem rankEntry_row_step {n : Nat} (w : Perm n) (i j : Fin n) :
    rankEntry w i j =
      (if h : i.val = 0 then 0 else rankEntry w ⟨i.val - 1, by omega⟩ j) +
      (if (w.toFun i).val ≤ j.val then 1 else 0) := by
  by_cases hi0 : i.val = 0
  · rw [dif_pos hi0, Nat.zero_add]
    dsimp only [rankEntry]
    have hsingle := filter_length_single (List.finRange n) i
      (fun a => decide (a.val ≤ i.val) && decide ((w.toFun a).val ≤ j.val))
      (List.nodup_finRange n) (List.mem_finRange i)
      (fun a _ hne => by
        have hv : ¬ (a.val ≤ i.val) := by
          intro hle
          apply hne
          exact Fin.ext (by omega)
        rw [decide_eq_false hv]; rfl)
    rw [hsingle, decide_eq_true (Nat.le_refl _), Bool.true_and]
    by_cases hle : (w.toFun i).val ≤ j.val
    · rw [decide_eq_true hle, if_pos rfl, if_pos hle]
    · rw [decide_eq_false hle, if_neg hle]; rfl
  · rw [dif_neg hi0]
    dsimp only [rankEntry]
    let p : Fin n -> Bool := fun a => decide (a.val ≤ i.val - 1) && decide ((w.toFun a).val ≤ j.val)
    let q : Fin n -> Bool := fun a => decide (a.val = i.val) && decide ((w.toFun a).val ≤ j.val)
    have hEq : (fun a : Fin n => decide (a.val ≤ i.val) && decide ((w.toFun a).val ≤ j.val)) =
        (fun a => p a || q a) := by
      funext a
      dsimp only [p, q]
      by_cases hw : (w.toFun a).val ≤ j.val
      · rw [decide_eq_true hw, Bool.and_true, Bool.and_true, Bool.and_true]
        by_cases hle : a.val ≤ i.val
        · rw [decide_eq_true hle]
          by_cases heq : a.val = i.val
          · rw [decide_eq_true heq, Bool.or_true]
          · rw [decide_eq_true (by omega : a.val ≤ i.val - 1), Bool.true_or]
        · rw [decide_eq_false hle, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false hw, Bool.and_false, Bool.and_false, Bool.and_false]; rfl
    rw [hEq]
    have hsplit := filter_length_split (List.finRange n) p q (fun a _ hp => by
      dsimp only [p, q] at hp ⊢
      have h1 := (Bool.and_eq_true_iff.mp hp).1
      have hlt : a.val ≤ i.val - 1 := decide_eq_true_eq.mp h1
      rw [decide_eq_false (by omega)]; rfl)
    rw [hsplit]
    have hq := filter_length_single (List.finRange n) i q
      (List.nodup_finRange n) (List.mem_finRange i)
      (fun a _ hne => by
        dsimp only [q]
        have hne' : a.val ≠ i.val := fun hv => hne (Fin.ext hv)
        rw [decide_eq_false hne']; rfl)
    rw [hq]
    by_cases hle : (w.toFun i).val ≤ j.val
    · have hqt : q i = true := by simp [q, hle]
      rw [hqt, if_pos rfl, if_pos hle]
    · have hqf : q i = false := by simp [q, hle]
      rw [hqf, if_neg Bool.false_ne_true, if_neg hle]

private theorem rankEntry_eq_imp_perm_eq {n : Nat} {y w : Perm n}
    (h : ∀ i j : Fin n, rankEntry w i j = rankEntry y i j) : y = w := by
  apply perm_ext
  intro i
  have hiff : ∀ j : Fin n, (w.toFun i).val ≤ j.val ↔ (y.toFun i).val ≤ j.val := by
    intro j
    have hw := rankEntry_row_step w i j
    have hy := rankEntry_row_step y i j
    have heq := h i j
    rw [hw, hy] at heq
    have hprev :
        (if h0 : i.val = 0 then 0 else rankEntry w ⟨i.val - 1, by omega⟩ j) =
        (if h0 : i.val = 0 then 0 else rankEntry y ⟨i.val - 1, by omega⟩ j) := by
      by_cases h0 : i.val = 0
      · rw [dif_pos h0, dif_pos h0]
      · rw [dif_neg h0, dif_neg h0]; exact h ⟨i.val - 1, by omega⟩ j
    rw [hprev] at heq
    by_cases h1 : (w.toFun i).val ≤ j.val <;> by_cases h2 : (y.toFun i).val ≤ j.val
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [if_pos h1, if_neg h2] at heq; omega
    · rw [if_neg h1, if_pos h2] at heq; omega
    · exact ⟨fun h' => False.elim (h1 h'), fun h' => False.elim (h2 h')⟩
  have h1 : (y.toFun i).val ≤ (w.toFun i).val := (hiff (w.toFun i)).mp (Nat.le_refl _)
  have h2 : (w.toFun i).val ≤ (y.toFun i).val := (hiff (y.toFun i)).mpr (Nat.le_refl _)
  exact Fin.ext (Nat.le_antisymm h1 h2)

private theorem rankSum_lt_of_bruhatLe_ne {n : Nat} {y w : Perm n}
    (hle : bruhatLe y w = true) (hne : y ≠ w) :
    rankSum w < rankSum y := by
  have hr : ∀ i j : Fin n, rankEntry w i j ≤ rankEntry y i j := (bruhatLe_iff y w).mp hle
  have hsum_le : rankSum w ≤ rankSum y := by
    dsimp only [rankSum]
    apply listNatSum_le
    intro i _
    apply listNatSum_le
    intro j _
    exact hr i j
  by_cases heq : rankSum w = rankSum y
  · exfalso
    apply hne
    apply rankEntry_eq_imp_perm_eq
    intro i j
    have hrow_eq := listNatSum_eq_imp_forall_eq (List.finRange n)
      (fun i' => listNatSum ((List.finRange n).map (fun j' => rankEntry w i' j')))
      (fun i' => listNatSum ((List.finRange n).map (fun j' => rankEntry y i' j')))
      (fun i' _ => listNatSum_le (List.finRange n) _ _ (fun j' _ => hr i' j'))
      heq i (List.mem_finRange i)
    exact listNatSum_eq_imp_forall_eq (List.finRange n)
      (fun j' => rankEntry w i j') (fun j' => rankEntry y i j')
      (fun j' _ => hr i j') hrow_eq j (List.mem_finRange j)
  · omega

private theorem unitriangular_unique {n : Nat} {K : Type} [Field K]
    (b : Perm n -> GroupAlg n K)
    (hdiag : ∀ w, b w w = 1)
    (hzero : ∀ y w, bruhatLe y w = false -> b w y = 0)
    (c1 c2 : Perm n -> K)
    (heq : algLinComb c1 b = algLinComb c2 b) :
    c1 = c2 := by
  have haux : ∀ m : Nat, ∀ u : Perm n, rankSum u ≤ m -> c1 u = c2 u := by
    intro m
    induction m with
    | zero =>
      intro u hu
      have hval := congrArg (fun f : GroupAlg n K => f u) heq
      dsimp only [algLinComb] at hval
      have h1 : algSum ((allPerms n).map (fun w => c1 w * b w u)) = c1 u := by
        rw [algSum_single (allPerms n) u _ (allPerms_nodup n) (mem_allPerms n u)
          (fun w _ hwu => by
            cases hle : bruhatLe u w
            · rw [hzero u w hle, mul_zero]
            · exfalso
              have hlt := rankSum_lt_of_bruhatLe_ne hle (Ne.symm hwu)
              omega), hdiag u, mul_one]
      have h2 : algSum ((allPerms n).map (fun w => c2 w * b w u)) = c2 u := by
        rw [algSum_single (allPerms n) u _ (allPerms_nodup n) (mem_allPerms n u)
          (fun w _ hwu => by
            cases hle : bruhatLe u w
            · rw [hzero u w hle, mul_zero]
            · exfalso
              have hlt := rankSum_lt_of_bruhatLe_ne hle (Ne.symm hwu)
              omega), hdiag u, mul_one]
      rw [h1, h2] at hval
      exact hval
    | succ m ih =>
      intro u hu
      have hval := congrArg (fun f : GroupAlg n K => f u) heq
      dsimp only [algLinComb] at hval
      have hsp1 := algSum_split_one (allPerms n) u (fun w => c1 w * b w u) (allPerms_nodup n) (mem_allPerms n u)
      have hsp2 := algSum_split_one (allPerms n) u (fun w => c2 w * b w u) (allPerms_nodup n) (mem_allPerms n u)
      rw [hsp1, hsp2, hdiag u, mul_one, mul_one] at hval
      have hrest :
          algSum ((allPerms n).map (fun w => if w = u then 0 else c1 w * b w u)) =
          algSum ((allPerms n).map (fun w => if w = u then 0 else c2 w * b w u)) := by
        apply algSum_congr
        intro w _
        by_cases hwu : w = u
        · rw [if_pos hwu, if_pos hwu]
        · rw [if_neg hwu, if_neg hwu]
          cases hle : bruhatLe u w
          · rw [hzero u w hle, mul_zero, mul_zero]
          · have hlt := rankSum_lt_of_bruhatLe_ne hle (Ne.symm hwu)
            rw [ih w (by omega)]
      rw [hrest] at hval
      have hcancel := congrArg (· - algSum ((allPerms n).map (fun w => if w = u then 0 else c2 w * b w u))) hval
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at hcancel
      exact hcancel
  funext u
  exact haux (rankSum u) u (Nat.le_refl _)

private def unitriangularCoeffAux {n : Nat} {K : Type} [Field K]
    (b : Perm n -> GroupAlg n K) (f : GroupAlg n K) : Nat -> Perm n -> K
  | 0 => fun u => if rankSum u = 0 then f u else 0
  | m + 1 =>
    let prev := unitriangularCoeffAux b f m
    fun u =>
      if rankSum u ≤ m then prev u
      else if rankSum u = m + 1 then
        f u - algSum ((allPerms n).map (fun w => if rankSum w ≤ m then prev w * b w u else 0))
      else 0

private theorem unitriangularCoeffAux_stable {n : Nat} {K : Type} [Field K]
    (b : Perm n -> GroupAlg n K) (f : GroupAlg n K) (m1 m2 : Nat) (hle : m1 ≤ m2)
    (u : Perm n) (hu : rankSum u ≤ m1) :
    unitriangularCoeffAux b f m2 u = unitriangularCoeffAux b f m1 u := by
  induction m2 with
  | zero =>
    have hm : m1 = 0 := by omega
    subst hm; rfl
  | succ m2 ih =>
    by_cases heq : m1 = m2 + 1
    · subst heq; rfl
    · dsimp only [unitriangularCoeffAux]
      rw [if_pos (by omega)]
      exact ih (by omega)

private theorem unitriangular_exists {n : Nat} {K : Type} [Field K]
    (b : Perm n -> GroupAlg n K)
    (hdiag : ∀ w, b w w = 1)
    (hzero : ∀ y w, bruhatLe y w = false -> b w y = 0)
    (f : GroupAlg n K) :
    ∃ c : Perm n -> K, algLinComb c b = f := by
  let c : Perm n -> K := fun u => unitriangularCoeffAux b f (rankSum u) u
  refine ⟨c, ?_⟩
  funext u
  dsimp only [algLinComb]
  rw [algSum_split_one (allPerms n) u _ (allPerms_nodup n) (mem_allPerms n u), hdiag u, mul_one]
  cases hr : rankSum u with
  | zero =>
    have hc : c u = f u := by
      dsimp only [c]; rw [hr]; dsimp only [unitriangularCoeffAux]; rw [if_pos hr]
    have hrest : algSum ((allPerms n).map (fun w => if w = u then 0 else c w * b w u)) = 0 := by
      apply algSum_zero
      intro w _
      by_cases hwu : w = u
      · rw [if_pos hwu]
      · rw [if_neg hwu]
        cases hle : bruhatLe u w
        · rw [hzero u w hle, mul_zero]
        · exfalso
          have hlt := rankSum_lt_of_bruhatLe_ne hle (Ne.symm hwu)
          omega
    rw [hc, hrest, add_zero]
  | succ m =>
    have hc : c u = f u - algSum ((allPerms n).map (fun w =>
        if rankSum w ≤ m then unitriangularCoeffAux b f m w * b w u else 0)) := by
      dsimp only [c]
      rw [hr]
      dsimp only [unitriangularCoeffAux]
      rw [if_neg (by omega), if_pos hr]
    have hrest :
        algSum ((allPerms n).map (fun w => if w = u then 0 else c w * b w u)) =
        algSum ((allPerms n).map (fun w =>
          if rankSum w ≤ m then unitriangularCoeffAux b f m w * b w u else 0)) := by
      apply algSum_congr
      intro w _
      by_cases hwu : w = u
      · rw [if_pos hwu]
        have hnot : ¬ (rankSum w ≤ m) := by rw [hwu]; omega
        rw [if_neg hnot]
      · rw [if_neg hwu]
        by_cases hwm : rankSum w ≤ m
        · rw [if_pos hwm]
          have hstab : unitriangularCoeffAux b f m w = c w :=
            unitriangularCoeffAux_stable b f (rankSum w) m hwm w (Nat.le_refl _)
          rw [hstab]
        · rw [if_neg hwm]
          cases hle : bruhatLe u w
          · rw [hzero u w hle, mul_zero]
          · exfalso
            have hlt := rankSum_lt_of_bruhatLe_ne hle (Ne.symm hwu)
            omega
    rw [hc, hrest, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

/-! ## Section 4: Poly Evaluation, Sign Pow, and Conjuncts (1), (2), (3) -/

private theorem polyEvalOne_polyOne (d : Nat) : polyEvalOne d polyOne = 1 := by
  dsimp only [polyEvalOne]
  rw [List.range_succ_eq_map]
  dsimp only [List.map, listIntSum, List.foldr, polyOne]
  rw [if_pos rfl]
  have hz : listIntSum (((List.range d).map Nat.succ).map polyOne) = 0 := by
    apply listIntSum_zero
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨m, _, rfl⟩
    dsimp only [polyOne]
    rw [if_neg (Nat.succ_ne_zero m)]
  dsimp only [listIntSum] at hz
  rw [hz, Int.add_zero]

private theorem polyEvalOne_congr (d : Nat) (p q : Poly) (h : ∀ k ≤ d, p k = q k) :
    polyEvalOne d p = polyEvalOne d q := by
  dsimp only [polyEvalOne]
  apply listIntSum_congr
  intro k hk
  exact h k (by have := List.mem_range.mp hk; omega)

private theorem signPow_add_self (a : Nat) : signPow (a + a) = 1 := by
  dsimp only [signPow]
  rw [if_pos (by omega)]

private theorem intCast_one {K : Type} [Field K] : ((1 : Int) : K) = 1 := by
  have h := AddGroupWithOne.intCast_ofNat (R := K) 1
  have h1 : ((1 : Nat) : K) = 1 :=
    (AddMonoidWithOne.natCast_succ (R := K) 0).trans (by rw [AddMonoidWithOne.natCast_zero, zero_add])
  rw [h1] at h
  exact h

private theorem intCast_neg_one {K : Type} [Field K] : ((-1 : Int) : K) = -1 := by
  have h := AddGroupWithOne.intCast_negSucc (R := K) 0
  have h1 : ((0 + 1 : Nat) : K) = 1 :=
    (AddMonoidWithOne.natCast_succ (R := K) 0).trans (by rw [AddMonoidWithOne.natCast_zero, zero_add])
  rw [h1] at h
  exact h

private theorem intCast_two {K : Type} [Field K] : ((2 : Int) : K) = (2 : K) :=
  AddGroupWithOne.intCast_ofNat (R := K) 2

private theorem signPow_cast_mul_add {K : Type} [Field K] (a b : Nat) :
    (signPow a : K) * (signPow (a + b) : K) = (signPow b : K) := by
  dsimp only [signPow]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · rw [if_pos ha, if_pos (by omega), if_pos hb, intCast_one, mul_one]
  · rw [if_pos ha, if_neg (by omega), if_neg hb, intCast_one, one_mul]
  · rw [if_neg ha, if_neg (by omega), if_pos hb, intCast_neg_one, intCast_one, neg_mul, mul_neg,
        one_mul, neg_neg]
  · rw [if_neg ha, if_pos (by omega), if_neg hb, intCast_neg_one, intCast_one, mul_one]

private theorem conjunct1 {n : Nat} {K : Type} [Field K]
    (P : Perm n -> Perm n -> Poly) (hP : IsKLFamily n P) (w : Perm n) :
    klBasisC' n (K := K) P w w = 1 ∧
    klBasisC n (K := K) P w w = 1 ∧
    ∀ y : Perm n, bruhatLe y w = false ->
      klBasisC' n (K := K) P w y = 0 ∧ klBasisC n (K := K) P w y = 0 := by
  have hev : polyEvalOne (invLen w) (P w w) = 1 := by
    rw [polyEvalOne_congr (invLen w) (P w w) polyOne (fun k _ => hP.diag w k)]
    exact polyEvalOne_polyOne (invLen w)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [klBasisC']
    rw [bruhatLe_refl w, if_pos rfl, hev, intCast_one]
  · dsimp only [klBasisC]
    rw [bruhatLe_refl w, if_pos rfl, signPow_add_self, hev, intCast_one, mul_one]
  · intro y hy
    dsimp only [klBasisC', klBasisC]
    rw [hy]
    exact ⟨rfl, rfl⟩

private theorem conjunct2 {n : Nat} {K : Type} [Field K]
    (P : Perm n -> Perm n -> Poly) (hP : IsKLFamily n P) (f : GroupAlg n K) :
    (∃ c : Perm n -> K,
      algLinComb c (klBasisC' n (K := K) P) = f ∧
      ∀ c' : Perm n -> K, algLinComb c' (klBasisC' n (K := K) P) = f -> c' = c) ∧
    (∃ c : Perm n -> K,
      algLinComb c (klBasisC n (K := K) P) = f ∧
      ∀ c' : Perm n -> K, algLinComb c' (klBasisC n (K := K) P) = f -> c' = c) := by
  constructor
  · rcases unitriangular_exists (klBasisC' n (K := K) P)
        (fun w => (conjunct1 P hP w).1)
        (fun y w hy => ((conjunct1 P hP w).2.2 y hy).1) f with ⟨c, hc⟩
    exact ⟨c, hc, fun c' hc' => unitriangular_unique (klBasisC' n (K := K) P)
        (fun w => (conjunct1 P hP w).1)
        (fun y w hy => ((conjunct1 P hP w).2.2 y hy).1) c' c (hc'.trans hc.symm)⟩
  · rcases unitriangular_exists (klBasisC n (K := K) P)
        (fun w => (conjunct1 P hP w).2.1)
        (fun y w hy => ((conjunct1 P hP w).2.2 y hy).2) f with ⟨c, hc⟩
    exact ⟨c, hc, fun c' hc' => unitriangular_unique (klBasisC n (K := K) P)
        (fun w => (conjunct1 P hP w).2.1)
        (fun y w hy => ((conjunct1 P hP w).2.2 y hy).2) c' c (hc'.trans hc.symm)⟩

private theorem conjunct3 {n : Nat} {K : Type} [Field K]
    (P : Perm n -> Perm n -> Poly) (_hP : IsKLFamily n P) (w : Perm n) :
    signAut (klBasisC' n (K := K) P w) =
      algSmul (signPow (invLen w) : K) (klBasisC n (K := K) P w) := by
  funext y
  dsimp only [signAut, algSmul, klBasisC', klBasisC]
  cases hy : bruhatLe y w
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  · simp only [↓reduceIte]
    rw [← mul_assoc, signPow_cast_mul_add]

/-! ## Section 5: Simple Reflections in General S_n (Conjunct 4) -/

private theorem foldl_add_zero {α : Type} (l : List α) (f : α -> Nat)
    (h : ∀ x ∈ l, f x = 0) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    dsimp only [List.foldl]
    rw [h a (List.mem_cons_self ..), Nat.add_zero]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) acc

private theorem foldl_add_single {α : Type} [DecidableEq α] (l : List α) (a : α) (f : α -> Nat)
    (hnd : l.Nodup) (hmem : a ∈ l) (hz : ∀ x ∈ l, x ≠ a -> f x = 0) (acc : Nat) :
    l.foldl (fun s x => s + f x) acc = acc + f a := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons b t ih =>
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [List.foldl]
    by_cases hba : b = a
    · subst hba
      exact foldl_add_zero t f (fun x hx => hz x (List.mem_cons_of_mem b hx) (fun h => hnd'.1 (h ▸ hx))) _
    · rw [hz b (List.mem_cons_self ..) hba, Nat.add_zero]
      have hat : a ∈ t := by
        cases hmem with
        | head => exact False.elim (hba rfl)
        | tail _ h => exact h
      exact ih hnd'.2 hat (fun x hx hxa => hz x (List.mem_cons_of_mem b hx) hxa) acc

private theorem simpleRefl_val (n i : Nat) (hi : i + 1 < n) (x : Fin n) :
    ((Perm.simpleRefl n i hi).toFun x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
  dsimp only [Perm.simpleRefl]
  by_cases h1 : x.val = i
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x.val = i + 1
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

private theorem invLen_one (n : Nat) : invLen (Perm.one n) = 0 := by
  dsimp only [invLen]
  apply foldl_add_zero
  intro a _
  have hempty : (List.finRange n).filter (fun j =>
      decide (a.val < j.val) && decide (((Perm.one n).toFun j).val < ((Perm.one n).toFun a).val)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _ htrue
    have hboth := Bool.and_eq_true_iff.mp htrue
    have h1 : a.val < j.val := decide_eq_true_eq.mp hboth.1
    have h2 : j.val < a.val := decide_eq_true_eq.mp hboth.2
    omega
  rw [hempty]; rfl

private theorem invLen_simpleRefl (n i : Nat) (hi : i + 1 < n) :
    invLen (Perm.simpleRefl n i hi) = 1 := by
  dsimp only [invLen]
  have hsingle := foldl_add_single (List.finRange n) ⟨i, by omega⟩
    (fun a => ((List.finRange n).filter (fun j =>
      decide (a.val < j.val) &&
      decide (((Perm.simpleRefl n i hi).toFun j).val < ((Perm.simpleRefl n i hi).toFun a).val))).length)
    (List.nodup_finRange n) (List.mem_finRange _)
    (fun a _ hne => by
      have hempty : (List.finRange n).filter (fun j =>
          decide (a.val < j.val) &&
          decide (((Perm.simpleRefl n i hi).toFun j).val < ((Perm.simpleRefl n i hi).toFun a).val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j _ htrue
        have hboth := Bool.and_eq_true_iff.mp htrue
        have h1 : a.val < j.val := decide_eq_true_eq.mp hboth.1
        have h2 : ((Perm.simpleRefl n i hi).toFun j).val < ((Perm.simpleRefl n i hi).toFun a).val :=
          decide_eq_true_eq.mp hboth.2
        rw [simpleRefl_val, simpleRefl_val] at h2
        have hne' : a.val ≠ i := fun hv => hne (Fin.ext hv)
        split at h2 <;> (try split at h2) <;> (try split at h2) <;> omega
      rw [hempty]; rfl) 0
  rw [hsingle, Nat.zero_add]
  have hj := filter_length_single (List.finRange n) ⟨i + 1, hi⟩
    (fun j => decide (i < j.val) &&
      decide (((Perm.simpleRefl n i hi).toFun j).val < ((Perm.simpleRefl n i hi).toFun ⟨i, by omega⟩).val))
    (List.nodup_finRange n) (List.mem_finRange _)
    (fun j _ hne => by
      have hne' : j.val ≠ i + 1 := fun hv => hne (Fin.ext hv)
      rw [Bool.eq_false_iff]
      intro htrue
      have hboth := Bool.and_eq_true_iff.mp htrue
      have h1 : i < j.val := decide_eq_true_eq.mp hboth.1
      have h2 : ((Perm.simpleRefl n i hi).toFun j).val < ((Perm.simpleRefl n i hi).toFun ⟨i, by omega⟩).val :=
        decide_eq_true_eq.mp hboth.2
      rw [simpleRefl_val, simpleRefl_val] at h2
      dsimp only at h2
      rw [if_neg (by omega), if_neg hne', if_pos rfl] at h2
      omega)
  dsimp only at hj ⊢
  rw [hj]
  have hcond : (decide (i < i + 1) &&
      decide (((Perm.simpleRefl n i hi).toFun ⟨i + 1, hi⟩).val <
        ((Perm.simpleRefl n i hi).toFun ⟨i, by omega⟩).val)) = true := by
    rw [Bool.and_eq_true_iff]
    refine ⟨decide_eq_true (by omega), decide_eq_true ?_⟩
    rw [simpleRefl_val, simpleRefl_val]
    dsimp only
    rw [if_neg (by omega), if_pos rfl, if_pos rfl]
    omega
  rw [hcond]; rfl

private theorem finRange_count_lt (n m : Nat) (hm : m ≤ n) :
    ((List.finRange n).filter (fun u => decide (u.val < m))).length = m := by
  induction m with
  | zero =>
    have hempty : (List.finRange n).filter (fun u => decide (u.val < 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro u _; simp
    rw [hempty]; rfl
  | succ m ih =>
    have hEq : (fun u : Fin n => decide (u.val < m + 1)) =
        (fun u => decide (u.val < m) || decide (u.val = m)) := by
      funext u
      by_cases h : u.val < m + 1
      · rw [decide_eq_true h]
        by_cases heq : u.val = m
        · rw [decide_eq_true heq, Bool.or_true]
        · rw [decide_eq_true (by omega), Bool.true_or]
      · rw [decide_eq_false h, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    rw [hEq, filter_length_split (List.finRange n) _ _ (fun u _ hu => by
      have hlt : u.val < m := decide_eq_true_eq.mp hu
      exact decide_eq_false (by omega))]
    rw [ih (by omega)]
    have hs := filter_length_single (List.finRange n) ⟨m, hm⟩ (fun u => decide (u.val = m))
      (List.nodup_finRange n) (List.mem_finRange _)
      (fun u _ hne => decide_eq_false (fun hv => hne (Fin.ext hv)))
    rw [hs, decide_eq_true rfl]; rfl

private theorem rankEntry_le_row {n : Nat} (y : Perm n) (a b : Fin n) :
    rankEntry y a b ≤ a.val + 1 := by
  dsimp only [rankEntry]
  have hsub : ∀ (l : List (Fin n)),
      (l.filter (fun u => decide (u.val ≤ a.val) && decide ((y.toFun u).val ≤ b.val))).length ≤
      (l.filter (fun u => decide (u.val ≤ a.val))).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x t ih =>
      dsimp only [List.filter]
      cases decide (x.val ≤ a.val)
      · exact ih
      · cases decide ((y.toFun x).val ≤ b.val)
        · simp only [Bool.true_and, List.length]; omega
        · simp only [Bool.true_and, List.length]; omega
  have h1 := hsub (List.finRange n)
  have heq_f : (fun u : Fin n => decide (u.val ≤ a.val)) =
      (fun u : Fin n => decide (u.val < a.val + 1)) := by
    funext u
    by_cases h : u.val ≤ a.val
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  rw [heq_f, finRange_count_lt n (a.val + 1) a.isLt] at h1
  exact h1

private theorem filter_length_map_bij {n : Nat} (y : Perm n) (p : Fin n -> Bool) :
    ((List.finRange n).filter (fun u => p (y.toFun u))).length =
    ((List.finRange n).filter p).length := by
  have h1 : ∀ (l : List (Fin n)), (l.filter (fun u => p (y.toFun u))).length =
      ((l.map y.toFun).filter p).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      dsimp only [List.map, List.filter]
      cases p (y.toFun a)
      · exact ih
      · dsimp only [List.length]; omega
  rw [h1]
  have hnodup1 : ((List.finRange n).map y.toFun).Nodup :=
    nodup_map_inj y.toFun (fun a b hab => by
      have := congrArg y.invFun hab
      rw [y.left_inv, y.left_inv] at this; exact this) (List.finRange n) (List.nodup_finRange n)
  have hnodup2 : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : ∀ x : Fin n, x ∈ (List.finRange n).map y.toFun ↔ x ∈ List.finRange n := by
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; rw [List.mem_map]; exact ⟨y.invFun x, List.mem_finRange _, y.right_inv x⟩
  have hperm : ∀ (l1 l2 : List (Fin n)), l1.Nodup -> l2.Nodup -> (∀ x, x ∈ l1 ↔ x ∈ l2) ->
      l1.length = l2.length := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons a _ => exact False.elim ((hiff a).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons a t ih =>
      intro l2 hnd1 hnd2 hiff
      have hnd1' := List.nodup_cons.mp hnd1
      have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
      have hnd_e : (l2.erase a).Nodup := List.Nodup.erase a hnd2
      have hiff_e : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
        intro x
        rw [List.Nodup.mem_erase_iff hnd2]
        constructor
        · intro hxt
          exact ⟨fun hxa => hnd1'.1 (hxa ▸ hxt), (hiff x).mp (List.mem_cons_of_mem a hxt)⟩
        · rintro ⟨hne, hx2⟩
          cases (hiff x).mpr hx2 with
          | head => exact False.elim (hne rfl)
          | tail _ hxt => exact hxt
      have hlen_e : (l2.erase a).length + 1 = l2.length := by
        have h1 := List.length_erase_of_mem ha2
        have hpos : 0 < l2.length := List.length_pos_of_mem ha2
        omega
      have ht := ih (l2.erase a) hnd1'.2 hnd_e hiff_e
      dsimp only [List.length]; omega
  apply hperm
  · exact nodup_filter_aux p _ hnodup1
  · exact nodup_filter_aux p _ hnodup2
  · intro x
    rw [List.mem_filter, List.mem_filter, hmem]

private theorem rankEntry_le_col {n : Nat} (y : Perm n) (a b : Fin n) :
    rankEntry y a b ≤ b.val + 1 := by
  dsimp only [rankEntry]
  have hsub : ∀ (l : List (Fin n)),
      (l.filter (fun u => decide (u.val ≤ a.val) && decide ((y.toFun u).val ≤ b.val))).length ≤
      (l.filter (fun u => decide ((y.toFun u).val ≤ b.val))).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x t ih =>
      dsimp only [List.filter]
      cases decide ((y.toFun x).val ≤ b.val)
      · rw [Bool.and_false]; exact ih
      · rw [Bool.and_true]
        cases decide (x.val ≤ a.val)
        · dsimp only [List.length]; omega
        · dsimp only [List.length]; omega
  have h1 := hsub (List.finRange n)
  rw [filter_length_map_bij y (fun v => decide (v.val ≤ b.val))] at h1
  have heq_f : (fun v : Fin n => decide (v.val ≤ b.val)) =
      (fun v : Fin n => decide (v.val < b.val + 1)) := by
    funext v
    by_cases h : v.val ≤ b.val
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  rw [heq_f, finRange_count_lt n (b.val + 1) b.isLt] at h1
  exact h1

private theorem rankEntry_one {n : Nat} (a b : Fin n) :
    rankEntry (Perm.one n) a b = min a.val b.val + 1 := by
  dsimp only [rankEntry, Perm.one, id]
  have hEq : (fun u : Fin n => decide (u.val ≤ a.val) && decide (u.val ≤ b.val)) =
      (fun u : Fin n => decide (u.val < min a.val b.val + 1)) := by
    funext u
    by_cases h1 : u.val ≤ a.val <;> by_cases h2 : u.val ≤ b.val
    · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h1, Bool.false_and, decide_eq_false (by omega)]
    · rw [decide_eq_false h1, Bool.false_and, decide_eq_false (by omega)]
  rw [hEq]
  exact finRange_count_lt n (min a.val b.val + 1) (by omega)

private theorem rankEntry_simpleRefl {n i : Nat} (hi : i + 1 < n) (a b : Fin n) :
    rankEntry (Perm.simpleRefl n i hi) a b =
      if a.val = i ∧ b.val = i then i else min a.val b.val + 1 := by
  by_cases hab : a.val = i ∧ b.val = i
  · rw [if_pos hab]
    dsimp only [rankEntry]
    have hEq : (fun u : Fin n => decide (u.val ≤ a.val) &&
        decide (((Perm.simpleRefl n i hi).toFun u).val ≤ b.val)) =
        (fun u : Fin n => decide (u.val < i)) := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [Perm.simpleRefl, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hu1 : u.val = i <;> by_cases hu2 : u.val = i + 1 <;>
        simp only [hu1, hu2, ↓reduceIte, decide_eq_true_eq] <;> constructor <;> omega
    rw [hEq]
    exact finRange_count_lt n i (by omega)
  · rw [if_neg hab, ← rankEntry_one a b]
    dsimp only [rankEntry]
    by_cases hcase : b.val = i ∧ a.val ≥ i + 1
    · have hbi : b.val = i := hcase.1
      have hai : a.val ≥ i + 1 := hcase.2
      have h1 : ((List.finRange n).filter (fun u =>
          decide (u.val ≤ a.val) && decide (((Perm.simpleRefl n i hi).toFun u).val ≤ b.val))).length =
          ((List.finRange n).filter (fun u =>
            decide (u.val < i) || decide (u.val = i + 1))).length := by
        congr 1; apply List.filter_congr
        intro u _
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq,
            decide_eq_true_eq, decide_eq_true_eq, simpleRefl_val]
        by_cases hu1 : u.val = i
        · rw [if_pos hu1]; constructor
          · rintro ⟨_, h2⟩; omega
          · rintro (h2 | h2) <;> omega
        · rw [if_neg hu1]
          by_cases hu2 : u.val = i + 1
          · rw [if_pos hu2]; constructor
            · intro _; exact Or.inr hu2
            · intro _; exact ⟨by omega, by omega⟩
          · rw [if_neg hu2]; constructor
            · rintro ⟨h1, h2⟩; exact Or.inl (by omega)
            · rintro (h1 | h1)
              · exact ⟨by omega, by omega⟩
              · exact False.elim (hu2 h1)
      have h2 : ((List.finRange n).filter (fun u =>
          decide (u.val ≤ a.val) && decide (((Perm.one n).toFun u).val ≤ b.val))).length =
          ((List.finRange n).filter (fun u =>
            decide (u.val < i) || decide (u.val = i))).length := by
        congr 1; apply List.filter_congr
        intro u _
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq,
            decide_eq_true_eq, decide_eq_true_eq]
        dsimp only [Perm.one, id]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hu : u.val = i
          · exact Or.inr hu
          · exact Or.inl (by omega)
        · rintro (h1 | h1) <;> exact ⟨by omega, by omega⟩
      rw [h1, h2]
      rw [filter_length_split (List.finRange n) _ _ (fun u _ hu => by
            have hlt : u.val < i := decide_eq_true_eq.mp hu; exact decide_eq_false (by omega)),
          filter_length_split (List.finRange n) _ _ (fun u _ hu => by
            have hlt : u.val < i := decide_eq_true_eq.mp hu; exact decide_eq_false (by omega))]
      have hs1 := filter_length_single (List.finRange n) ⟨i + 1, hi⟩ (fun u => decide (u.val = i + 1))
        (List.nodup_finRange n) (List.mem_finRange _)
        (fun u _ hne => decide_eq_false (fun hv => hne (Fin.ext hv)))
      have hs2 := filter_length_single (List.finRange n) ⟨i, by omega⟩ (fun u => decide (u.val = i))
        (List.nodup_finRange n) (List.mem_finRange _)
        (fun u _ hne => decide_eq_false (fun hv => hne (Fin.ext hv)))
      rw [hs1, hs2, decide_eq_true rfl, decide_eq_true rfl]
    · congr 1
      apply List.filter_congr
      intro u _
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq, simpleRefl_val]
      dsimp only [Perm.one, id]
      by_cases hu1 : u.val = i
      · rw [if_pos hu1]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · rw [if_neg hu1]
        by_cases hu2 : u.val = i + 1
        · rw [if_pos hu2]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        · rw [if_neg hu2]

private theorem bruhatLe_simpleRefl_iff {n i : Nat} (hi : i + 1 < n) (y : Perm n) :
    bruhatLe y (Perm.simpleRefl n i hi) = true ↔
      y = Perm.one n ∨ y = Perm.simpleRefl n i hi := by
  constructor
  · intro hle
    have hr := (bruhatLe_iff y (Perm.simpleRefl n i hi)).mp hle
    have hupper : ∀ a b : Fin n, rankEntry y a b ≤ min a.val b.val + 1 := by
      intro a b
      have h1 := rankEntry_le_row y a b
      have h2 := rankEntry_le_col y a b
      omega
    have hother : ∀ a b : Fin n, ¬ (a.val = i ∧ b.val = i) ->
        rankEntry y a b = min a.val b.val + 1 := by
      intro a b hne
      have hlo := hr a b
      rw [rankEntry_simpleRefl hi a b, if_neg hne] at hlo
      exact Nat.le_antisymm (hupper a b) hlo
    have hii_lo := hr ⟨i, by omega⟩ ⟨i, by omega⟩
    rw [rankEntry_simpleRefl hi ⟨i, by omega⟩ ⟨i, by omega⟩, if_pos ⟨rfl, rfl⟩] at hii_lo
    have hii_hi := hupper ⟨i, by omega⟩ ⟨i, by omega⟩
    dsimp only at hii_hi
    by_cases hval : rankEntry y ⟨i, by omega⟩ ⟨i, by omega⟩ = i + 1
    · left
      apply rankEntry_eq_imp_perm_eq
      intro a b
      rw [rankEntry_one a b]
      by_cases hab : a.val = i ∧ b.val = i
      · have hrew : rankEntry y a b = rankEntry y ⟨i, by omega⟩ ⟨i, by omega⟩ := by
          congr 1
          · exact Fin.ext hab.1
          · exact Fin.ext hab.2
        rw [hrew, hval]; omega
      · exact (hother a b hab).symm
    · right
      have hval' : rankEntry y ⟨i, by omega⟩ ⟨i, by omega⟩ = i := by omega
      apply rankEntry_eq_imp_perm_eq
      intro a b
      rw [rankEntry_simpleRefl hi a b]
      by_cases hab : a.val = i ∧ b.val = i
      · rw [if_pos hab]
        have hrew : rankEntry y a b = rankEntry y ⟨i, by omega⟩ ⟨i, by omega⟩ := by
          congr 1
          · exact Fin.ext hab.1
          · exact Fin.ext hab.2
        rw [hrew, hval']
      · rw [if_neg hab]
        exact (hother a b hab).symm
  · rintro (rfl | rfl)
    · rw [bruhatLe_iff]
      intro a b
      rw [rankEntry_one, rankEntry_simpleRefl hi]
      by_cases hab : a.val = i ∧ b.val = i
      · rw [if_pos hab]; omega
      · rw [if_neg hab]; exact Nat.le_refl _
    · exact bruhatLe_refl _

private theorem firstDescentAux_simpleRefl {n i : Nat} (hi : i + 1 < n) :
    ∀ m (hm : m ≤ n),
      firstDescentAux (Perm.simpleRefl n i hi) m hm =
        if i + 1 < m then some ⟨i, hi⟩ else none := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    cases m with
    | zero =>
      dsimp only [firstDescentAux]
      rw [if_neg (by omega)]
    | succ m =>
      dsimp only [firstDescentAux]
      rw [ih (by omega)]
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1]
        dsimp only
        rw [if_pos (by omega)]
      · rw [if_neg h1]
        dsimp only
        by_cases h2 : i = m
        · subst h2
          have hcond : ((Perm.simpleRefl n i hi).toFun ⟨i + 1, by omega⟩).val <
              ((Perm.simpleRefl n i hi).toFun ⟨i, by omega⟩).val := by
            rw [simpleRefl_val, simpleRefl_val]
            dsimp only
            rw [if_neg (by omega), if_pos rfl, if_pos rfl]
            omega
          rw [if_pos hcond, if_pos (by omega)]
        · have hcond : ¬ (((Perm.simpleRefl n i hi).toFun ⟨m + 1, by omega⟩).val <
              ((Perm.simpleRefl n i hi).toFun ⟨m, by omega⟩).val) := by
            rw [simpleRefl_val, simpleRefl_val]
            dsimp only
            split <;> (try split) <;> (try split) <;> (try split) <;> omega
          rw [if_neg hcond, if_neg (by omega)]

private theorem klR_one_simpleRefl_zero {n i : Nat} (hi : i + 1 < n) :
    klR (Perm.one n) (Perm.simpleRefl n i hi) 0 = -1 := by
  dsimp only [klR]
  rw [invLen_simpleRefl n i hi]
  dsimp only [klRAux]
  have hle : bruhatLe (Perm.one n) (Perm.simpleRefl n i hi) = true :=
    (bruhatLe_simpleRefl_iff hi (Perm.one n)).mpr (Or.inl rfl)
  rw [hle]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hne : Perm.one n ≠ Perm.simpleRefl n i hi := (perm_simpleRefl_ne_one n i hi).symm
  rw [if_neg hne, firstDescentAux_simpleRefl hi n (Nat.le_refl n), if_pos hi]
  dsimp only
  have hnot : ¬ (((Perm.one n).toFun ⟨i + 1, hi⟩).val < ((Perm.one n).toFun ⟨i, by omega⟩).val) := by
    dsimp only [Perm.one, id]; omega
  rw [if_neg hnot]
  dsimp only [polyAdd, polyShift1, polyMulQSub1]
  have hss : swapRight (Perm.simpleRefl n i hi) i hi = Perm.one n :=
    perm_simpleRefl_mul_self n i hi
  rw [hss, if_pos rfl]
  rfl

private theorem klP_one_simpleRefl {n i : Nat} (hi : i + 1 < n)
    (P : Perm n -> Perm n -> Poly) (hP : IsKLFamily n P) :
    P (Perm.one n) (Perm.simpleRefl n i hi) 0 = 1 ∧
    ∀ k, 0 < k -> P (Perm.one n) (Perm.simpleRefl n i hi) k = 0 := by
  have hlt : bruhatLt (Perm.one n) (Perm.simpleRefl n i hi) = true := by
    dsimp only [bruhatLt]
    rw [(bruhatLe_simpleRefl_iff hi (Perm.one n)).mpr (Or.inl rfl),
        invLen_one, invLen_simpleRefl]
    rfl
  have hpos : ∀ k, 0 < k -> P (Perm.one n) (Perm.simpleRefl n i hi) k = 0 := by
    intro k hk
    apply hP.deg_bound (Perm.one n) (Perm.simpleRefl n i hi) hlt k
    rw [invLen_one, invLen_simpleRefl]; omega
  refine ⟨?_, hpos⟩
  have hbar := hP.bar_inv (Perm.one n) (Perm.simpleRefl n i hi) hlt 0
  rw [invLen_one, invLen_simpleRefl] at hbar
  dsimp only [polySub, polyRev] at hbar
  rw [if_pos (Nat.zero_le 1), hpos 1 (by omega)] at hbar
  have hrhs : klRhs n P (Perm.one n) (Perm.simpleRefl n i hi) 0 = -1 := by
    dsimp only [klRhs]
    rw [listIntSum_single (allPerms n) (Perm.simpleRefl n i hi) _
      (allPerms_nodup n) (mem_allPerms n _)
      (fun z _ hne => by
        by_cases hcond : (bruhatLt (Perm.one n) z &&
            (decide (z = Perm.simpleRefl n i hi) || bruhatLt z (Perm.simpleRefl n i hi))) = true
        · exfalso
          have h12 := Bool.and_eq_true_iff.mp hcond
          have h2 := Bool.or_eq_true_iff.mp h12.2
          rcases h2 with hzeq | hzlt
          · exact hne (decide_eq_true_eq.mp hzeq)
          · have hzle : bruhatLe z (Perm.simpleRefl n i hi) = true :=
              (Bool.and_eq_true_iff.mp hzlt).1
            rcases (bruhatLe_simpleRefl_iff hi z).mp hzle with rfl | rfl
            · have h0 := (Bool.and_eq_true_iff.mp h12.1).2
              have h0' : invLen (Perm.one n) < invLen (Perm.one n) := decide_eq_true_eq.mp h0
              omega
            · exact hne rfl
        · rw [if_neg hcond])]
    rw [hlt, decide_eq_true rfl, Bool.true_or, Bool.and_true, if_pos rfl]
    dsimp only [polyMul, List.range, List.range.loop, List.map, listIntSum, List.foldr]
    rw [klR_one_simpleRefl_zero hi, hP.diag (Perm.simpleRefl n i hi) 0]
    rfl
  rw [hrhs] at hbar
  omega

private theorem conjunct4 {n : Nat} {K : Type} [Field K]
    (P : Perm n -> Perm n -> Poly) (hP : IsKLFamily n P) (i : Nat) (hi : i + 1 < n) :
    let e : Perm n := Perm.one n
    let s : Perm n := Perm.simpleRefl n i hi
    klBasisC' n (K := K) P s = algAdd (algBasis e) (algBasis s) ∧
    klBasisC n (K := K) P s = algSub (algBasis s) (algBasis e) ∧
    algMul (klBasisC' n (K := K) P s) (klBasisC' n (K := K) P s) =
      algSmul (2 : K) (klBasisC' n (K := K) P s) ∧
    algMul (klBasisC n (K := K) P s) (klBasisC n (K := K) P s) =
      algSmul (-2 : K) (klBasisC n (K := K) P s) := by
  let e : Perm n := Perm.one n
  let s : Perm n := Perm.simpleRefl n i hi
  have hne : e ≠ s := (perm_simpleRefl_ne_one n i hi).symm
  have hPe := klP_one_simpleRefl hi P hP
  have hev_es : polyEvalOne (invLen s) (P e s) = 1 := by
    rw [polyEvalOne_congr (invLen s) (P e s) polyOne (fun k _ => by
      cases k with
      | zero => exact hPe.1
      | succ m => exact hPe.2 (m + 1) (Nat.succ_pos m))]
    exact polyEvalOne_polyOne (invLen s)
  have hev_ss : polyEvalOne (invLen s) (P s s) = 1 := by
    rw [polyEvalOne_congr (invLen s) (P s s) polyOne (fun k _ => hP.diag s k)]
    exact polyEvalOne_polyOne (invLen s)
  have hC' : klBasisC' n (K := K) P s = algAdd (algBasis e) (algBasis s) := by
    funext y
    dsimp only [klBasisC', algAdd, algBasis]
    by_cases hye : y = e
    · subst hye
      rw [(bruhatLe_simpleRefl_iff hi e).mpr (Or.inl rfl), if_pos rfl, hev_es,
          if_pos rfl, if_neg hne, intCast_one, add_zero]
    · by_cases hys : y = s
      · subst hys
        rw [bruhatLe_refl s, if_pos rfl, hev_ss, if_neg hye, if_pos rfl, intCast_one, zero_add]
      · have hnot : bruhatLe y s = false := by
          cases h : bruhatLe y s
          · rfl
          · exfalso
            rcases (bruhatLe_simpleRefl_iff hi y).mp h with rfl | rfl
            · exact hye rfl
            · exact hys rfl
        rw [hnot, if_neg Bool.false_ne_true, if_neg hye, if_neg hys, add_zero]
  have hC : klBasisC n (K := K) P s = algSub (algBasis s) (algBasis e) := by
    funext y
    dsimp only [klBasisC, algSub, algBasis]
    by_cases hye : y = e
    · subst hye
      rw [(bruhatLe_simpleRefl_iff hi e).mpr (Or.inl rfl), if_pos rfl, hev_es,
          invLen_simpleRefl, invLen_one, if_neg hne, if_pos rfl]
      dsimp only [signPow]
      rw [if_neg (by omega), intCast_neg_one, intCast_one, mul_one, sub_eq_add_neg, zero_add]
    · by_cases hys : y = s
      · subst hys
        rw [bruhatLe_refl s, if_pos rfl, hev_ss, signPow_add_self, intCast_one, mul_one,
            if_pos rfl, if_neg hye, sub_eq_add_neg, neg_zero, add_zero]
      · have hnot : bruhatLe y s = false := by
          cases h : bruhatLe y s
          · rfl
          · exfalso
            rcases (bruhatLe_simpleRefl_iff hi y).mp h with rfl | rfl
            · exact hye rfl
            · exact hys rfl
        rw [hnot, if_neg Bool.false_ne_true, if_neg hys, if_neg hye, sub_eq_add_neg, neg_zero, add_zero]
  have hC'2 : algMul (klBasisC' n (K := K) P s) (klBasisC' n (K := K) P s) =
      algSmul (2 : K) (klBasisC' n (K := K) P s) := by
    rw [hC']
    funext w
    dsimp only [algMul, algSmul, algAdd, algBasis]
    rw [algSum_two (allPerms n) e s _ (allPerms_nodup n) (mem_allPerms n e) (mem_allPerms n s) hne
      (fun u _ hue hus => by rw [if_neg hue, if_neg hus, add_zero, zero_mul])]
    rw [if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl, add_zero, zero_add, one_mul, one_mul,
        perm_inv_one, perm_one_mul, perm_simpleRefl_inv]
    by_cases hwe : w = e
    · subst hwe
      rw [perm_mul_one, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl, add_zero, zero_add]
      rw [two_mul]
    · by_cases hws : w = s
      · subst hws
        rw [perm_simpleRefl_mul_self, if_neg hne.symm, if_pos rfl, if_pos rfl, if_neg hne,
            zero_add, add_zero, two_mul]
      · have hsw_e : Perm.mul s w ≠ e := by
          intro h
          have h' := congrArg (Perm.mul s) h
          have hassoc : Perm.mul s (Perm.mul s w) = w :=
            perm_ext (fun x => s.left_inv (w.toFun x))
          rw [hassoc, perm_mul_one] at h'
          exact hws h'
        have hsw_s : Perm.mul s w ≠ s := by
          intro h
          have h' := congrArg (Perm.mul s) h
          have hassoc : Perm.mul s (Perm.mul s w) = w :=
            perm_ext (fun x => s.left_inv (w.toFun x))
          rw [hassoc, perm_simpleRefl_mul_self] at h'
          exact hwe h'
        rw [if_neg hwe, if_neg hws, if_neg hsw_e, if_neg hsw_s, add_zero, add_zero, mul_zero]
  have hC2 : algMul (klBasisC n (K := K) P s) (klBasisC n (K := K) P s) =
      algSmul (-2 : K) (klBasisC n (K := K) P s) := by
    rw [hC]
    funext w
    dsimp only [algMul, algSmul, algSub, algBasis]
    rw [algSum_two (allPerms n) e s _ (allPerms_nodup n) (mem_allPerms n e) (mem_allPerms n s) hne
      (fun u _ hue hus => by rw [if_neg hus, if_neg hue, sub_eq_add_neg, neg_zero, add_zero, zero_mul])]
    have h01 : (0 : K) - 1 = -1 := by rw [sub_eq_add_neg, zero_add]
    have h10 : (1 : K) - 0 = 1 := by rw [sub_eq_add_neg, neg_zero, add_zero]
    rw [if_neg hne, if_pos rfl, if_pos rfl, if_neg hne.symm, h01, h10,
        perm_inv_one, perm_one_mul, perm_simpleRefl_inv, neg_mul, one_mul, one_mul]
    by_cases hwe : w = e
    · subst hwe
      rw [perm_mul_one, if_neg hne, if_pos rfl, if_pos rfl, if_neg hne.symm,
          sub_eq_add_neg, zero_add, sub_eq_add_neg, neg_zero, add_zero, neg_neg,
          neg_mul, mul_neg, neg_neg, two_mul]
    · by_cases hws : w = s
      · subst hws
        rw [perm_simpleRefl_mul_self, if_pos rfl, if_neg hne.symm, if_neg hne, if_pos rfl,
            sub_eq_add_neg, neg_zero, add_zero, sub_eq_add_neg, zero_add,
            neg_mul, two_mul, neg_add_rev]
      · have hsw_e : Perm.mul s w ≠ e := by
          intro h
          have h' := congrArg (Perm.mul s) h
          have hassoc : Perm.mul s (Perm.mul s w) = w :=
            perm_ext (fun x => s.left_inv (w.toFun x))
          rw [hassoc, perm_mul_one] at h'
          exact hws h'
        have hsw_s : Perm.mul s w ≠ s := by
          intro h
          have h' := congrArg (Perm.mul s) h
          have hassoc : Perm.mul s (Perm.mul s w) = w :=
            perm_ext (fun x => s.left_inv (w.toFun x))
          rw [hassoc, perm_simpleRefl_mul_self] at h'
          exact hwe h'
        rw [if_neg hws, if_neg hwe, if_neg hsw_s, if_neg hsw_e,
            sub_eq_add_neg, neg_zero, add_zero, neg_zero, add_zero, mul_zero]
  exact ⟨hC', hC, hC'2, hC2⟩

/-! ## Section 6: General S_n Uniqueness + Explicit S_3 and S_4 KL Families (Conjunct 5) -/

private theorem klRAux_zero_of_gt {n : Nat} :
    ∀ fuel : Nat, ∀ (y w : Perm n) (k : Nat), fuel < k -> klRAux fuel y w k = 0 := by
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
      · rw [if_pos heq]; dsimp only [polyOne]; rw [if_neg (by omega)]
      · rw [if_neg heq]
        cases firstDescentAux w n (Nat.le_refl n) with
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

private theorem kl_unique_low_deg {n : Nat} (P : Perm n -> Perm n -> Poly)
    (hP : IsKLFamily n P) (y w : Perm n) (hlt : bruhatLt y w = true)
    (k : Nat) (hk : 2 * k < invLen w - invLen y) :
    P y w k = - klRhs n P y w k := by
  have hbar := hP.bar_inv y w hlt k
  dsimp only [polySub, polyRev] at hbar
  have hkle : k ≤ invLen w - invLen y := by omega
  rw [if_pos hkle] at hbar
  have hhigh : P y w (invLen w - invLen y - k) = 0 :=
    hP.deg_bound y w hlt (invLen w - invLen y - k) (by omega)
  rw [hhigh] at hbar
  omega

private theorem kl_unique_by_len {n : Nat} (P1 P2 : Perm n -> Perm n -> Poly)
    (h1 : IsKLFamily n P1) (h2 : IsKLFamily n P2) :
    ∀ d : Nat, ∀ y w : Perm n, bruhatLt y w = true ->
      invLen w - invLen y ≤ d -> ∀ k : Nat, P1 y w k = P2 y w k := by
  intro d
  induction d with
  | zero =>
    intro y w hlt hle
    dsimp only [bruhatLt] at hlt
    have hlt' : invLen y < invLen w := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hlt).2
    omega
  | succ d ih =>
    intro y w hlt hle k
    by_cases hk : 2 * k < invLen w - invLen y
    · rw [kl_unique_low_deg P1 h1 y w hlt k hk, kl_unique_low_deg P2 h2 y w hlt k hk]
      congr 1
      dsimp only [klRhs]
      apply listIntSum_congr
      intro z _
      by_cases hc : (bruhatLt y z && (decide (z = w) || bruhatLt z w)) = true
      · rw [if_pos hc, if_pos hc]
        dsimp only [polyMul]
        apply listIntSum_congr
        intro j _
        congr 1
        have h12 := Bool.and_eq_true_iff.mp hc
        have hyz_lt : invLen y < invLen z :=
          decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h12.1).2
        rcases Bool.or_eq_true_iff.mp h12.2 with hzw | hzw_lt
        · have hz : z = w := decide_eq_true_eq.mp hzw
          subst hz
          rw [h1.diag z, h2.diag z]
        · exact ih z w hzw_lt (by omega) (k - j)
      · rw [if_neg hc, if_neg hc]
    · rw [h1.deg_bound y w hlt k (by omega), h2.deg_bound y w hlt k (by omega)]

/-! ### Explicit S_3 KL Family -/

private def klP3 (y w : Perm 3) (k : Nat) : Int :=
  if bruhatLe y w && decide (k = 0) then 1 else 0

private theorem s3_invLen_le : ∀ w ∈ allPerms 3, invLen w ≤ 3 := by decide

private theorem s3_bruhatLt_of_le_ne :
    ∀ y ∈ allPerms 3, ∀ w ∈ allPerms 3,
      bruhatLe y w = true -> y ≠ w -> bruhatLt y w = true := by
  decide

private theorem s3_bar_inv_fin :
    ∀ y ∈ allPerms 3, ∀ w ∈ allPerms 3,
      bruhatLt y w = true ->
      ∀ k ∈ [0, 1, 2, 3, 4],
        polySub (polyRev (invLen w - invLen y) (klP3 y w)) (klP3 y w) k =
          klRhs 3 klP3 y w k := by
  decide

private theorem klP3_isKL : IsKLFamily 3 klP3 where
  zero_of_not_le y w hnot k := by
    dsimp only [klP3]; rw [hnot]; rfl
  diag w k := by
    dsimp only [klP3, polyOne]
    rw [bruhatLe_refl w, Bool.true_and]
    by_cases hk : k = 0
    · rw [decide_eq_true hk, if_pos rfl, if_pos hk]
    · rw [decide_eq_false hk, if_neg hk]; rfl
  deg_bound y w hlt k hk := by
    dsimp only [bruhatLt] at hlt
    have hlt' : invLen y < invLen w := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hlt).2
    have hne : k ≠ 0 := by omega
    dsimp only [klP3]
    rw [decide_eq_false hne, Bool.and_false]; rfl
  bar_inv y w hlt k := by
    by_cases hk : k ≤ 4
    · have hkmem : k ∈ [0, 1, 2, 3, 4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact s3_bar_inv_fin y (mem_allPerms 3 y) w (mem_allPerms 3 w) hlt k hkmem
    · have hwle := s3_invLen_le w (mem_allPerms 3 w)
      have hlhs : polySub (polyRev (invLen w - invLen y) (klP3 y w)) (klP3 y w) k = 0 := by
        dsimp only [polySub, polyRev, klP3]
        rw [if_neg (by omega), decide_eq_false (by omega), Bool.and_false]; rfl
      have hrhs : klRhs 3 klP3 y w k = 0 := by
        dsimp only [klRhs]
        apply listIntSum_zero
        intro z _
        by_cases hc : (bruhatLt y z && (decide (z = w) || bruhatLt z w)) = true
        · rw [if_pos hc]
          dsimp only [polyMul]
          apply listIntSum_zero
          intro j hjmem
          have hjle : j ≤ k := by have := List.mem_range.mp hjmem; omega
          by_cases hj : j = k
          · subst hj
            have hzle := s3_invLen_le z (mem_allPerms 3 z)
            rw [klR_zero_of_gt y z j (by omega), Int.zero_mul]
          · dsimp only [klP3]
            rw [decide_eq_false (by omega), Bool.and_false]
            exact Int.mul_zero _
        · rw [if_neg hc]
      rw [hlhs, hrhs]

/-! ### Explicit S_4 KL Family -/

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

private theorem list_getD_of_ge (l : List Int) : ∀ k : Nat, l.length ≤ k -> l.getD k 0 = 0 := by
  induction l with
  | nil => intro k _; rfl
  | cons a t ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ m => exact ih m (by simp at hk; omega)

private theorem klR4_step_ok (fuel : Nat)
    (ih : ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel -> ∀ k : Nat,
      klRAux fuel y w k = klR4Fast y w k)
    (hstep : ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel + 1 ->
      ∀ k ∈ [0, 1, 2, 3, 4, 5, 6],
        (if !bruhatLe y w then polyZero k
         else if y = w then polyOne k
         else
           match firstDescentAux w 4 (Nat.le_refl 4) with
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
      (match firstDescentAux w 4 (Nat.le_refl 4) with
       | none => true
       | some ⟨i, hi⟩ => decide (invLen (swapRight w i hi) = fuel)) = true) :
    ∀ y ∈ allPerms 4, ∀ w ∈ allPerms 4, invLen w = fuel + 1 -> ∀ k : Nat,
      klRAux (fuel + 1) y w k = klR4Fast y w k := by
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
      · rw [if_pos heq, if_pos heq]
      · rw [if_neg heq, if_neg heq]
        have hd := hdec w hw hlen
        cases hfd : firstDescentAux w 4 (Nat.le_refl 4) with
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
  [57, 56, 54, 50, 52, 49, 45, 44, 30, 14, 28, 13, 39, 35, 27, 11, 19, 7, 36, 33, 24, 9, 18, 6]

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
      (decide (z = w) || bruhatLt z w) = bruhatLeCode4 (code4 z) (code4 w) := by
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
    dsimp only [klP4]; rw [hnot]; rfl
  diag w k := by
    dsimp only [klP4, polyOne]
    rw [bruhatLe_refl w]
    by_cases hk : k = 0
    · subst hk; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg hk]
      by_cases h1 : k = 1 ∧ isSingularPair4 w w = true
      · have hgt := s4_singular_deg w (mem_allPerms 4 w) w (mem_allPerms 4 w) h1.2
        omega
      · simp [h1]
  deg_bound y w hylt k hk := by
    dsimp only [bruhatLt] at hylt
    have hlt' : invLen y < invLen w := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hylt).2
    dsimp only [klP4]
    by_cases hb : (!bruhatLe y w) = true
    · rw [if_pos hb]
    · rw [if_neg hb, if_neg (by omega)]
      by_cases h1 : k = 1 ∧ isSingularPair4 y w = true
      · have hgt := s4_singular_deg y (mem_allPerms 4 y) w (mem_allPerms 4 w) h1.2
        omega
      · simp [h1]
  bar_inv y w hylt k := by
    by_cases hk : k ≤ 7
    · have hkmem : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact s4_bar_inv_fin y (mem_allPerms 4 y) w (mem_allPerms 4 w) k hkmem hylt
    · have hwle := s4_invLen_le w (mem_allPerms 4 w)
      have hlhs : polySub (polyRev (invLen w - invLen y) (klP4 y w)) (klP4 y w) k = 0 := by
        dsimp only [polySub, polyRev, klP4]
        rw [if_neg (by omega)]
        by_cases hb : (!bruhatLe y w) = true
        · rw [if_pos hb]; rfl
        · rw [if_neg hb, if_neg (by omega)]
          have hne1 : ¬ (k = 1 ∧ isSingularPair4 y w = true) := by omega
          simp [hne1]
      have hrhs : klRhs 4 klP4 y w k = 0 := by
        dsimp only [klRhs]
        apply listIntSum_zero
        intro z _
        by_cases hc : (bruhatLt y z && (decide (z = w) || bruhatLt z w)) = true
        · rw [if_pos hc]
          dsimp only [polyMul]
          apply listIntSum_zero
          intro j _
          by_cases hj : j ≤ 6
          · have hkl : klP4 z w (k - j) = 0 := by
              dsimp only [klP4]
              by_cases hb : (!bruhatLe z w) = true
              · rw [if_pos hb]
              · rw [if_neg hb, if_neg (by omega)]
                have hne1 : ¬ (k - j = 1 ∧ isSingularPair4 z w = true) := by omega
                simp [hne1]
            rw [hkl, Int.mul_zero]
          · have hzle := s4_invLen_le z (mem_allPerms 4 z)
            rw [klR_zero_of_gt y z j (by omega), Int.zero_mul]
        · rw [if_neg hc]
      rw [hlhs, hrhs]

private theorem s4_coeff_two {K : Type} [Field K]
    (P4 : Perm 4 -> Perm 4 -> Poly) (hP4 : IsKLFamily 4 P4)
    (y w : Perm 4) (hlt : bruhatLt y w = true)
    (heval : polyEvalOne (invLen w) (klP4 y w) = 2) :
    klBasisC' 4 (K := K) P4 w y = (2 : K) := by
  have hle : bruhatLe y w = true := (Bool.and_eq_true_iff.mp hlt).1
  dsimp only [klBasisC']
  rw [hle, if_pos rfl]
  have hcongr : polyEvalOne (invLen w) (P4 y w) = polyEvalOne (invLen w) (klP4 y w) :=
    polyEvalOne_congr (invLen w) (P4 y w) (klP4 y w) (fun k _ =>
      kl_unique_by_len P4 klP4 hP4 klP4_isKL (invLen w - invLen y) y w hlt (Nat.le_refl _) k)
  rw [hcongr, heval]
  exact intCast_two

private theorem conjunct5 :
    (∃ P3 : Perm 3 -> Perm 3 -> Poly, IsKLFamily 3 P3) ∧
    (∀ (K : Type) [Field K] (P3 : Perm 3 -> Perm 3 -> Poly), IsKLFamily 3 P3 ->
      ∀ y w : Perm 3, bruhatLe y w = true -> klBasisC' 3 (K := K) P3 w y = 1) ∧
    (∃ P4 : Perm 4 -> Perm 4 -> Poly, IsKLFamily 4 P4) ∧
    (∀ (K : Type) [Field K] (P4 : Perm 4 -> Perm 4 -> Poly), IsKLFamily 4 P4 ->
      klBasisC' 4 (K := K) P4 perm3412 perm1234 = (2 : K) ∧
      klBasisC' 4 (K := K) P4 perm3412 perm1324 = (2 : K) ∧
      klBasisC' 4 (K := K) P4 perm4231 perm1234 = (2 : K) ∧
      klBasisC' 4 (K := K) P4 perm4231 perm1243 = (2 : K) ∧
      klBasisC' 4 (K := K) P4 perm4231 perm2134 = (2 : K) ∧
      klBasisC' 4 (K := K) P4 perm4231 perm2143 = (2 : K)) := by
  refine ⟨⟨klP3, klP3_isKL⟩, ?_, ⟨klP4, klP4_isKL⟩, ?_⟩
  · intro K _ P3 hP3 y w hle
    by_cases heq : y = w
    · subst heq; exact (conjunct1 P3 hP3 y).1
    · have hlt : bruhatLt y w = true :=
        s3_bruhatLt_of_le_ne y (mem_allPerms 3 y) w (mem_allPerms 3 w) hle heq
      dsimp only [klBasisC']
      rw [hle, if_pos rfl]
      have hcongr : polyEvalOne (invLen w) (P3 y w) = polyEvalOne (invLen w) polyOne :=
        polyEvalOne_congr (invLen w) (P3 y w) polyOne (fun k _ => by
          rw [kl_unique_by_len P3 klP3 hP3 klP3_isKL (invLen w - invLen y) y w hlt (Nat.le_refl _) k]
          dsimp only [klP3, polyOne]
          rw [hle, Bool.true_and]
          by_cases hk : k = 0
          · rw [decide_eq_true hk, if_pos rfl, if_pos hk]
          · rw [decide_eq_false hk, if_neg hk]; rfl)
      rw [hcongr, polyEvalOne_polyOne]
      exact intCast_one
  · intro K _ P4 hP4
    refine ⟨s4_coeff_two P4 hP4 perm1234 perm3412 (by decide) (by decide),
            s4_coeff_two P4 hP4 perm1324 perm3412 (by decide) (by decide),
            s4_coeff_two P4 hP4 perm1234 perm4231 (by decide) (by decide),
            s4_coeff_two P4 hP4 perm1243 perm4231 (by decide) (by decide),
            s4_coeff_two P4 hP4 perm2134 perm4231 (by decide) (by decide),
            s4_coeff_two P4 hP4 perm2143 perm4231 (by decide) (by decide)⟩

end OMA.P_mo_249940

theorem OMA.solution : type_of% @OMA.S_mo_249940.main :=
  ⟨fun _ _ _ P hP w => OMA.P_mo_249940.conjunct1 P hP w,
   fun _ _ _ P hP f => OMA.P_mo_249940.conjunct2 P hP f,
   fun _ _ _ P hP w => OMA.P_mo_249940.conjunct3 P hP w,
   fun _ _ _ P hP i hi => OMA.P_mo_249940.conjunct4 P hP i hi,
   OMA.P_mo_249940.conjunct5⟩
