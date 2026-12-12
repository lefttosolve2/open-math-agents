import OMAStatements.S_mo_414412

open OMA.S_mo_414412

namespace OMA.P_mo_414412

/-! ## Section 1: FreeAb Algebra, Support-Independent Sums, and Linear Extensions -/

private theorem freeAb_ext {α : Type} {x y : FreeAb α} (h : ∀ a, x.1 a = y.1 a) : x = y :=
  Subtype.ext (funext h)

private theorem freeAb_add_zero {α : Type} (x : FreeAb α) : FreeAb.add x FreeAb.zero = x :=
  freeAb_ext fun a => Int.add_zero (x.1 a)

private theorem freeAb_zero_add {α : Type} (x : FreeAb α) : FreeAb.add FreeAb.zero x = x :=
  freeAb_ext fun a => Int.zero_add (x.1 a)

private theorem freeAb_add_comm {α : Type} (x y : FreeAb α) :
    FreeAb.add x y = FreeAb.add y x :=
  freeAb_ext fun a => Int.add_comm (x.1 a) (y.1 a)

private theorem freeAb_add_assoc {α : Type} (x y z : FreeAb α) :
    FreeAb.add (FreeAb.add x y) z = FreeAb.add x (FreeAb.add y z) :=
  freeAb_ext fun a => Int.add_assoc (x.1 a) (y.1 a) (z.1 a)

private theorem freeAb_add_neg {α : Type} (x : FreeAb α) :
    FreeAb.add x (FreeAb.neg x) = FreeAb.zero :=
  freeAb_ext fun a => Int.add_right_neg (x.1 a)

private theorem freeAb_sub_add_cancel {α : Type} (x y : FreeAb α) :
    FreeAb.add (FreeAb.sub x y) y = x := by
  apply freeAb_ext; intro a; change x.1 a + -y.1 a + y.1 a = x.1 a; omega

private def freeAbSmul {α : Type} (c : Int) (x : FreeAb α) : FreeAb α :=
  ⟨fun a => c * x.1 a,
    let ⟨sx, hx⟩ := x.2
    ⟨sx, fun a h => hx a (fun h0 => h (by simp [h0]))⟩⟩

private theorem freeAb_zero_smul {α : Type} (x : FreeAb α) :
    freeAbSmul 0 x = FreeAb.zero :=
  freeAb_ext fun a => Int.zero_mul (x.1 a)

private theorem freeAb_one_smul {α : Type} (x : FreeAb α) :
    freeAbSmul 1 x = x :=
  freeAb_ext fun a => Int.one_mul (x.1 a)

private theorem freeAb_neg_one_smul {α : Type} (x : FreeAb α) :
    freeAbSmul (-1) x = FreeAb.neg x :=
  freeAb_ext fun a => by change (-1) * x.1 a = -x.1 a; omega

private theorem freeAb_add_smul {α : Type} (c₁ c₂ : Int) (x : FreeAb α) :
    freeAbSmul (c₁ + c₂) x = FreeAb.add (freeAbSmul c₁ x) (freeAbSmul c₂ x) :=
  freeAb_ext fun a => Int.add_mul c₁ c₂ (x.1 a)

private theorem freeAb_mul_smul {α : Type} (c₁ c₂ : Int) (x : FreeAb α) :
    freeAbSmul (c₁ * c₂) x = freeAbSmul c₁ (freeAbSmul c₂ x) :=
  freeAb_ext fun a => Int.mul_assoc c₁ c₂ (x.1 a)

private theorem freeAb_single_self {α : Type} (a : α) :
    (FreeAb.single a).1 a = 1 := by
  change (@ite _ (a = a) (Classical.propDecidable _) (1 : Int) 0) = 1
  simp

private theorem freeAb_single_ne {α : Type} {a b : α} (h : b ≠ a) :
    (FreeAb.single a).1 b = 0 := by
  change (@ite _ (b = a) (Classical.propDecidable _) (1 : Int) 0) = 0
  simp [h]

private theorem linMap_neg {α β : Type} (L : LinMap α β) (x : FreeAb α) :
    L.toFun (FreeAb.neg x) = FreeAb.neg (L.toFun x) := by
  have h1 : FreeAb.add (L.toFun x) (L.toFun (FreeAb.neg x)) = FreeAb.zero := by
    rw [← L.map_add, freeAb_add_neg, L.map_zero]
  apply freeAb_ext; intro b
  have hb : (L.toFun x).1 b + (L.toFun (FreeAb.neg x)).1 b = 0 :=
    congrArg (fun f => f.1 b) h1
  change (L.toFun (FreeAb.neg x)).1 b = -(L.toFun x).1 b
  omega

private theorem linMap_sub {α β : Type} (L : LinMap α β) (x y : FreeAb α) :
    L.toFun (FreeAb.sub x y) = FreeAb.sub (L.toFun x) (L.toFun y) := by
  unfold FreeAb.sub
  rw [L.map_add, linMap_neg]

private theorem linMap_smul_nat {α β : Type} (L : LinMap α β) (n : Nat) (x : FreeAb α) :
    L.toFun (freeAbSmul (Int.ofNat n) x) = freeAbSmul (Int.ofNat n) (L.toFun x) := by
  induction n with
  | zero =>
    change L.toFun (freeAbSmul 0 x) = freeAbSmul 0 (L.toFun x)
    rw [freeAb_zero_smul, L.map_zero, freeAb_zero_smul]
  | succ k ih =>
    have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [h1, freeAb_add_smul, freeAb_one_smul, L.map_add, ih, freeAb_add_smul, freeAb_one_smul]

private theorem linMap_smul {α β : Type} (L : LinMap α β) (c : Int) (x : FreeAb α) :
    L.toFun (freeAbSmul c x) = freeAbSmul c (L.toFun x) := by
  cases c with
  | ofNat n => exact linMap_smul_nat L n x
  | negSucc n =>
    have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have h2 : ∀ {γ : Type} (z : FreeAb γ),
        freeAbSmul (-(Int.ofNat (n + 1))) z = FreeAb.neg (freeAbSmul (Int.ofNat (n + 1)) z) := by
      intro γ z; apply freeAb_ext; intro a
      exact Int.neg_mul (Int.ofNat (n + 1)) (z.1 a)
    rw [h1, h2, linMap_neg, linMap_smul_nat, h2]

private theorem intLinMap_neg {α : Type} (L : IntLinMap α) (x : FreeAb α) :
    L.toFun (FreeAb.neg x) = -L.toFun x := by
  have h1 : L.toFun x + L.toFun (FreeAb.neg x) = 0 := by
    rw [← L.map_add, freeAb_add_neg, L.map_zero]
  omega

private theorem intLinMap_sub {α : Type} (L : IntLinMap α) (x y : FreeAb α) :
    L.toFun (FreeAb.sub x y) = L.toFun x - L.toFun y := by
  unfold FreeAb.sub
  rw [L.map_add, intLinMap_neg]
  omega

private theorem intLinMap_smul_nat {α : Type} (L : IntLinMap α) (n : Nat) (x : FreeAb α) :
    L.toFun (freeAbSmul (Int.ofNat n) x) = Int.ofNat n * L.toFun x := by
  induction n with
  | zero =>
    change L.toFun (freeAbSmul 0 x) = 0 * L.toFun x
    rw [freeAb_zero_smul, L.map_zero, Int.zero_mul]
  | succ k ih =>
    have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [h1, freeAb_add_smul, freeAb_one_smul, L.map_add, ih, Int.add_mul, Int.one_mul]

private theorem intLinMap_smul {α : Type} (L : IntLinMap α) (c : Int) (x : FreeAb α) :
    L.toFun (freeAbSmul c x) = c * L.toFun x := by
  cases c with
  | ofNat n => exact intLinMap_smul_nat L n x
  | negSucc n =>
    have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have h2 : freeAbSmul (-(Int.ofNat (n + 1))) x =
        FreeAb.neg (freeAbSmul (Int.ofNat (n + 1)) x) := by
      apply freeAb_ext; intro a
      exact Int.neg_mul (Int.ofNat (n + 1)) (x.1 a)
    rw [h1, h2, intLinMap_neg, intLinMap_smul_nat, Int.neg_mul]

/-- Classical deduplication of a list. -/
private noncomputable def dedupList {α : Type} : List α → List α
  | [] => []
  | a :: t =>
    let r := dedupList t
    @ite _ (a ∈ r) (Classical.propDecidable _) r (a :: r)

private theorem mem_dedupList {α : Type} (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a t ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList t
    · simp only [h, ↓reduceIte, ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        cases hx with
        | head => exact ih.mp h
        | tail _ ht => exact ht
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList t
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]; exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Erase first occurrence of `a` from a list (classically). -/
private noncomputable def eraseElem {α : Type} (a : α) : List α → List α
  | [] => []
  | b :: t => @ite _ (b = a) (Classical.propDecidable _) t (b :: eraseElem a t)

private theorem mem_eraseElem_of_ne {α : Type} {a x : α} (hne : x ≠ a) (l : List α) :
    x ∈ eraseElem a l ↔ x ∈ l := by
  induction l with
  | nil => simp [eraseElem]
  | cons b t ih =>
    simp only [eraseElem]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | ht; exact absurd rfl hne; exact ht
    · simp only [hba, ↓reduceIte, List.mem_cons, ih]

private theorem not_mem_eraseElem_of_nodup {α : Type} {a : α} {l : List α}
    (hnd : l.Nodup) : a ∉ eraseElem a l := by
  induction l with
  | nil => simp [eraseElem]
  | cons b t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
    simp only [eraseElem]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte]; exact hbt
    · simp only [hba, ↓reduceIte, List.mem_cons]
      intro h; rcases h with rfl | ht
      · exact hba rfl
      · exact ih hndt ht

private theorem nodup_eraseElem {α : Type} {a : α} {l : List α}
    (hnd : l.Nodup) : (eraseElem a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
    simp only [eraseElem]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]; exact hndt
    · simp only [hba, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h => hbt ((mem_eraseElem_of_ne hba t).mp h), ih hndt⟩

/-- Sum of an integer function over a list. -/
private def listSumInt {α : Type} (l : List α) (g : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => g a + listSumInt t g

private theorem foldl_add_eq_listSumInt {α : Type} (l : List α) (g : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + g a) init = init + listSumInt l g := by
  induction l generalizing init with
  | nil => simp [listSumInt]
  | cons a t ih =>
    simp only [List.foldl, listSumInt, ih]
    omega

private theorem foldl_zero_eq_listSumInt {α : Type} (l : List α) (g : α → Int) :
    l.foldl (fun acc a => acc + g a) 0 = listSumInt l g := by
  rw [foldl_add_eq_listSumInt, Int.zero_add]

private theorem listSumInt_zero {α : Type} (l : List α) (g : α → Int)
    (h : ∀ a ∈ l, g a = 0) : listSumInt l g = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumInt, h a List.mem_cons_self, Int.zero_add]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem listSumInt_add {α : Type} (l : List α) (g₁ g₂ : α → Int) :
    listSumInt l (fun a => g₁ a + g₂ a) = listSumInt l g₁ + listSumInt l g₂ := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [listSumInt, ih]; omega

private theorem listSumInt_congr {α : Type} (l : List α) (g₁ g₂ : α → Int)
    (h : ∀ a ∈ l, g₁ a = g₂ a) : listSumInt l g₁ = listSumInt l g₂ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumInt, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem listSumInt_erase {α : Type} (a : α) (l : List α) (g : α → Int)
    (hmem : a ∈ l) : listSumInt l g = g a + listSumInt (eraseElem a l) g := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    simp only [eraseElem]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte, listSumInt]
    · simp only [hba, ↓reduceIte, listSumInt]
      have ht : a ∈ t := by
        cases hmem with
        | head => exact absurd rfl hba
        | tail _ hm => exact hm
      rw [ih ht]; omega

private theorem listSumInt_nodup_eq {α : Type} (s₁ s₂ : List α) (g : α → Int)
    (h1 : s₁.Nodup) (h2 : s₂.Nodup)
    (hs1 : ∀ a, g a ≠ 0 → a ∈ s₁) (hs2 : ∀ a, g a ≠ 0 → a ∈ s₂) :
    listSumInt s₁ g = listSumInt s₂ g := by
  induction s₁ generalizing s₂ g with
  | nil =>
    simp only [listSumInt]
    symm
    apply listSumInt_zero
    intro a _
    by_contra hne
    exact absurd (hs1 a hne) (by simp)
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨hat, hndt⟩
    simp only [listSumInt]
    by_cases hga : g a = 0
    · rw [hga, Int.zero_add]
      exact ih s₂ g hndt h2
        (fun b hgb => by
          have hb := hs1 b hgb
          cases hb with
          | head => exact absurd hga hgb
          | tail _ ht => exact ht)
        hs2
    · have ha2 : a ∈ s₂ := hs2 a hga
      rw [listSumInt_erase a s₂ g ha2]
      congr 1
      let g' : α → Int := fun b => @ite _ (b = a) (Classical.propDecidable _) 0 (g b)
      have hL : listSumInt t g = listSumInt t g' := by
        apply listSumInt_congr; intro b hb
        have hba : b ≠ a := fun h => hat (h ▸ hb)
        simp [g', hba]
      have hR : listSumInt (eraseElem a s₂) g = listSumInt (eraseElem a s₂) g' := by
        apply listSumInt_congr; intro b hb
        have hba : b ≠ a := fun h => not_mem_eraseElem_of_nodup h2 (h ▸ hb)
        simp [g', hba]
      rw [hL, hR]
      apply ih (eraseElem a s₂) g' hndt (nodup_eraseElem h2)
      · intro b hgb'
        have hba : b ≠ a := by intro h; subst h; simp [g'] at hgb'
        have hgb : g b ≠ 0 := by simpa [g', hba] using hgb'
        cases hs1 b hgb with
        | head => exact absurd rfl hba
        | tail _ ht => exact ht
      · intro b hgb'
        have hba : b ≠ a := by intro h; subst h; simp [g'] at hgb'
        have hgb : g b ≠ 0 := by simpa [g', hba] using hgb'
        exact (mem_eraseElem_of_ne hba s₂).mpr (hs2 b hgb)

/-- Sum of `FreeAb β` elements over a list. -/
private def listSumFreeAb {α β : Type} (l : List α) (g : α → FreeAb β) : FreeAb β :=
  match l with
  | [] => FreeAb.zero
  | a :: t => FreeAb.add (g a) (listSumFreeAb t g)

private theorem listSumFreeAb_val {α β : Type} (l : List α) (g : α → FreeAb β) (b : β) :
    (listSumFreeAb l g).1 b = listSumInt l (fun a => (g a).1 b) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (g a).1 b + (listSumFreeAb t g).1 b = (g a).1 b + listSumInt t (fun a => (g a).1 b)
    rw [ih]

private theorem listSumFreeAb_add {α β : Type} (l : List α) (g₁ g₂ : α → FreeAb β) :
    listSumFreeAb l (fun a => FreeAb.add (g₁ a) (g₂ a)) =
    FreeAb.add (listSumFreeAb l g₁) (listSumFreeAb l g₂) := by
  apply freeAb_ext; intro b
  change (listSumFreeAb l (fun a => FreeAb.add (g₁ a) (g₂ a))).1 b =
    (listSumFreeAb l g₁).1 b + (listSumFreeAb l g₂).1 b
  rw [listSumFreeAb_val, listSumFreeAb_val, listSumFreeAb_val]
  exact listSumInt_add l (fun a => (g₁ a).1 b) (fun a => (g₂ a).1 b)

private theorem linMap_listSumFreeAb {α β γ : Type} (L : LinMap β γ)
    (l : List α) (g : α → FreeAb β) :
    L.toFun (listSumFreeAb l g) = listSumFreeAb l (fun a => L.toFun (g a)) := by
  induction l with
  | nil => exact L.map_zero
  | cons a t ih =>
    simp only [listSumFreeAb, L.map_add, ih]

private theorem intLinMap_listSumFreeAb {α β : Type} (L : IntLinMap β)
    (l : List α) (g : α → FreeAb β) :
    L.toFun (listSumFreeAb l g) = listSumInt l (fun a => L.toFun (g a)) := by
  induction l with
  | nil => exact L.map_zero
  | cons a t ih =>
    simp only [listSumFreeAb, listSumInt, L.map_add, ih]

private theorem listSumFreeAb_nodup_eq {α β : Type} (s₁ s₂ : List α) (g : α → FreeAb β)
    (h1 : s₁.Nodup) (h2 : s₂.Nodup)
    (hs1 : ∀ a, g a ≠ FreeAb.zero → a ∈ s₁) (hs2 : ∀ a, g a ≠ FreeAb.zero → a ∈ s₂) :
    listSumFreeAb s₁ g = listSumFreeAb s₂ g := by
  apply freeAb_ext; intro b
  rw [listSumFreeAb_val, listSumFreeAb_val]
  apply listSumInt_nodup_eq s₁ s₂ (fun a => (g a).1 b) h1 h2
  · intro a hne; exact hs1 a (fun h0 => hne (by rw [h0]; rfl))
  · intro a hne; exact hs2 a (fun h0 => hne (by rw [h0]; rfl))

private theorem freeAb_eq_listSum {α : Type} (x : FreeAb α) (s : List α)
    (hnd : s.Nodup) (hs : ∀ a, x.1 a ≠ 0 → a ∈ s) :
    x = listSumFreeAb s (fun a => freeAbSmul (x.1 a) (FreeAb.single a)) := by
  apply freeAb_ext; intro b
  rw [listSumFreeAb_val]
  symm
  have h1 := listSumInt_nodup_eq s [b]
    (fun a => (freeAbSmul (x.1 a) (FreeAb.single a)).1 b)
    hnd (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun a hne => by
      by_cases hab : b = a
      · subst hab
        have hxb : x.1 b ≠ 0 := by
          intro h0; apply hne; change x.1 b * (FreeAb.single b).1 b = 0; simp [h0]
        exact hs b hxb
      · exfalso; apply hne
        change x.1 a * (FreeAb.single a).1 b = 0
        rw [freeAb_single_ne hab, Int.mul_zero])
    (fun a hne => by
      by_cases hab : b = a
      · subst hab; exact List.mem_cons_self
      · exfalso; apply hne
        change x.1 a * (FreeAb.single a).1 b = 0
        rw [freeAb_single_ne hab, Int.mul_zero])
  rw [h1]
  simp only [listSumInt]
  change x.1 b * (FreeAb.single b).1 b + 0 = x.1 b
  rw [freeAb_single_self, Int.mul_one, Int.add_zero]

/-- Universal linear extension `FreeAb α → FreeAb β` of a map on basis elements `α → FreeAb β`. -/
private noncomputable def freeAbLift {α β : Type} (g : α → FreeAb β) : LinMap α β where
  toFun x :=
    let s := dedupList (Classical.choose x.2)
    listSumFreeAb s (fun a => freeAbSmul (x.1 a) (g a))
  map_zero := by
    dsimp only
    apply listSumFreeAb_nodup_eq _ [] _ (nodup_dedupList _) List.nodup_nil
    · intro a hne; exfalso; apply hne; exact freeAb_zero_smul (g a)
    · intro a hne; exfalso; apply hne; exact freeAb_zero_smul (g a)
  map_add x y := by
    dsimp only
    let sx := dedupList (Classical.choose x.2)
    let sy := dedupList (Classical.choose y.2)
    let sxy := dedupList (Classical.choose (FreeAb.add x y).2)
    let su := dedupList (sx ++ sy ++ sxy)
    have hndu : su.Nodup := nodup_dedupList _
    have hL : listSumFreeAb sxy (fun a => freeAbSmul ((FreeAb.add x y).1 a) (g a)) =
        listSumFreeAb su (fun a => freeAbSmul ((FreeAb.add x y).1 a) (g a)) := by
      apply listSumFreeAb_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : (FreeAb.add x y).1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        exact (mem_dedupList _ _).mpr (Classical.choose_spec (FreeAb.add x y).2 a hnz)
      · intro a hne
        have hnz : (FreeAb.add x y).1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        have hm : a ∈ sxy := (mem_dedupList _ _).mpr (Classical.choose_spec (FreeAb.add x y).2 a hnz)
        exact (mem_dedupList _ _).mpr (List.mem_append_right _ hm)
    have hRx : listSumFreeAb sx (fun a => freeAbSmul (x.1 a) (g a)) =
        listSumFreeAb su (fun a => freeAbSmul (x.1 a) (g a)) := by
      apply listSumFreeAb_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : x.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        exact (mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz)
      · intro a hne
        have hnz : x.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        have hm : a ∈ sx := (mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz)
        exact (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_append_left _ hm))
    have hRy : listSumFreeAb sy (fun a => freeAbSmul (y.1 a) (g a)) =
        listSumFreeAb su (fun a => freeAbSmul (y.1 a) (g a)) := by
      apply listSumFreeAb_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : y.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        exact (mem_dedupList _ _).mpr (Classical.choose_spec y.2 a hnz)
      · intro a hne
        have hnz : y.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
        have hm : a ∈ sy := (mem_dedupList _ _).mpr (Classical.choose_spec y.2 a hnz)
        exact (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_append_right _ hm))
    rw [hL, hRx, hRy, ← listSumFreeAb_add]
    congr 1; funext a
    exact freeAb_add_smul (x.1 a) (y.1 a) (g a)

private theorem freeAbLift_eq_sum {α β : Type} (g : α → FreeAb β) (x : FreeAb α)
    (s : List α) (hnd : s.Nodup) (hs : ∀ a, x.1 a ≠ 0 → a ∈ s) :
    (freeAbLift g).toFun x = listSumFreeAb s (fun a => freeAbSmul (x.1 a) (g a)) := by
  apply listSumFreeAb_nodup_eq _ _ _ (nodup_dedupList _) hnd
  · intro a hne
    have hnz : x.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
    exact (mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz)
  · intro a hne
    have hnz : x.1 a ≠ 0 := fun h0 => hne (by rw [h0]; exact freeAb_zero_smul _)
    exact hs a hnz

private theorem freeAbLift_single {α β : Type} (g : α → FreeAb β) (a : α) :
    (freeAbLift g).toFun (FreeAb.single a) = g a := by
  have h1 := freeAbLift_eq_sum g (FreeAb.single a) [a]
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun b hne => by
      by_cases hba : b = a
      · subst hba; exact List.mem_cons_self
      · exfalso; exact hne (freeAb_single_ne hba))
  rw [h1]
  simp only [listSumFreeAb, freeAb_single_self, freeAb_one_smul, freeAb_add_zero]

private theorem linMap_ext_single {α β : Type} {L₁ L₂ : LinMap α β}
    (h : ∀ a, L₁.toFun (FreeAb.single a) = L₂.toFun (FreeAb.single a))
    (x : FreeAb α) : L₁.toFun x = L₂.toFun x := by
  rcases x.2 with ⟨s, hs⟩
  let sd := dedupList s
  have hx := freeAb_eq_listSum x sd (nodup_dedupList s) (fun a ha => (mem_dedupList s a).mpr (hs a ha))
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [linMap_listSumFreeAb, linMap_listSumFreeAb]
  congr 1; funext a
  rw [linMap_smul, linMap_smul, h a]

private theorem intLinMap_ext_single {α : Type} {L₁ L₂ : IntLinMap α}
    (h : ∀ a, L₁.toFun (FreeAb.single a) = L₂.toFun (FreeAb.single a))
    (x : FreeAb α) : L₁.toFun x = L₂.toFun x := by
  rcases x.2 with ⟨s, hs⟩
  let sd := dedupList s
  have hx := freeAb_eq_listSum x sd (nodup_dedupList s) (fun a ha => (mem_dedupList s a).mpr (hs a ha))
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [intLinMap_listSumFreeAb, intLinMap_listSumFreeAb]
  congr 1; funext a
  rw [intLinMap_smul, intLinMap_smul, h a]

/-- Universal integer-valued linear extension `FreeAb α → Int`. -/
private noncomputable def freeAbLiftInt {α : Type} (g : α → Int) : IntLinMap α where
  toFun x :=
    let s := dedupList (Classical.choose x.2)
    listSumInt s (fun a => x.1 a * g a)
  map_zero := by
    dsimp only
    apply listSumInt_zero
    intro a _; exact Int.zero_mul (g a)
  map_add x y := by
    dsimp only
    let sx := dedupList (Classical.choose x.2)
    let sy := dedupList (Classical.choose y.2)
    let sxy := dedupList (Classical.choose (FreeAb.add x y).2)
    let su := dedupList (sx ++ sy ++ sxy)
    have hndu : su.Nodup := nodup_dedupList _
    have hL : listSumInt sxy (fun a => (FreeAb.add x y).1 a * g a) =
        listSumInt su (fun a => (FreeAb.add x y).1 a * g a) := by
      apply listSumInt_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : (FreeAb.add x y).1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (Classical.choose_spec (FreeAb.add x y).2 a hnz)
      · intro a hne
        have hnz : (FreeAb.add x y).1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (List.mem_append_right _
          ((mem_dedupList _ _).mpr (Classical.choose_spec (FreeAb.add x y).2 a hnz)))
    have hRx : listSumInt sx (fun a => x.1 a * g a) =
        listSumInt su (fun a => x.1 a * g a) := by
      apply listSumInt_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : x.1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz)
      · intro a hne
        have hnz : x.1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_append_left _
          ((mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz))))
    have hRy : listSumInt sy (fun a => y.1 a * g a) =
        listSumInt su (fun a => y.1 a * g a) := by
      apply listSumInt_nodup_eq _ _ _ (nodup_dedupList _) hndu
      · intro a hne
        have hnz : y.1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (Classical.choose_spec y.2 a hnz)
      · intro a hne
        have hnz : y.1 a ≠ 0 := fun h0 => hne (by simp [h0])
        exact (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_append_right _
          ((mem_dedupList _ _).mpr (Classical.choose_spec y.2 a hnz))))
    rw [hL, hRx, hRy, ← listSumInt_add]
    congr 1; funext a
    exact Int.add_mul (x.1 a) (y.1 a) (g a)

private theorem freeAbLiftInt_eq_sum {α : Type} (g : α → Int) (x : FreeAb α)
    (s : List α) (hnd : s.Nodup) (hs : ∀ a, x.1 a ≠ 0 → a ∈ s) :
    (freeAbLiftInt g).toFun x = listSumInt s (fun a => x.1 a * g a) := by
  apply listSumInt_nodup_eq _ _ _ (nodup_dedupList _) hnd
  · intro a hne
    have hnz : x.1 a ≠ 0 := fun h0 => hne (by simp [h0])
    exact (mem_dedupList _ _).mpr (Classical.choose_spec x.2 a hnz)
  · intro a hne
    have hnz : x.1 a ≠ 0 := fun h0 => hne (by simp [h0])
    exact hs a hnz

private theorem freeAbLiftInt_single {α : Type} (g : α → Int) (a : α) :
    (freeAbLiftInt g).toFun (FreeAb.single a) = g a := by
  have h1 := freeAbLiftInt_eq_sum g (FreeAb.single a) [a]
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun b hne => by
      by_cases hba : b = a
      · subst hba; exact List.mem_cons_self
      · exfalso; exact hne (freeAb_single_ne hba))
  rw [h1]
  simp only [listSumInt, freeAb_single_self, Int.one_mul, Int.add_zero]

private theorem inSub_zero {α : Type} (S : α → Prop) : InSub S FreeAb.zero :=
  fun _ h => absurd rfl h

private theorem inSub_add {α : Type} {S : α → Prop} {x y : FreeAb α}
    (hx : InSub S x) (hy : InSub S y) : InSub S (FreeAb.add x y) := by
  intro a hne
  by_cases hxa : x.1 a = 0
  · have hya : y.1 a ≠ 0 := fun h0 => hne (by change x.1 a + y.1 a = 0; simp [hxa, h0])
    exact hy a hya
  · exact hx a hxa

private theorem inSub_neg {α : Type} {S : α → Prop} {x : FreeAb α}
    (hx : InSub S x) : InSub S (FreeAb.neg x) := by
  intro a hne
  exact hx a (fun h0 => hne (by change -x.1 a = 0; simp [h0]))

private theorem inSub_sub {α : Type} {S : α → Prop} {x y : FreeAb α}
    (hx : InSub S x) (hy : InSub S y) : InSub S (FreeAb.sub x y) :=
  inSub_add hx (inSub_neg hy)

private theorem inSub_smul {α : Type} {S : α → Prop} (c : Int) {x : FreeAb α}
    (hx : InSub S x) : InSub S (freeAbSmul c x) := by
  intro a hne
  exact hx a (fun h0 => hne (by change c * x.1 a = 0; simp [h0]))

private theorem inSub_single {α : Type} {S : α → Prop} {a : α} (ha : S a) :
    InSub S (FreeAb.single a) := by
  intro b hne
  by_cases hba : b = a
  · subst hba; exact ha
  · exfalso; exact hne (freeAb_single_ne hba)

private theorem inSub_listSumFreeAb {α β : Type} {T : β → Prop}
    (l : List α) (g : α → FreeAb β) (h : ∀ a ∈ l, InSub T (g a)) :
    InSub T (listSumFreeAb l g) := by
  induction l with
  | nil => exact inSub_zero T
  | cons a t ih =>
    exact inSub_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem linMap_inSub {α β : Type} {S : α → Prop} {T : β → Prop}
    (L : LinMap α β) (hL : ∀ a, S a → InSub T (L.toFun (FreeAb.single a)))
    {x : FreeAb α} (hx : InSub S x) : InSub T (L.toFun x) := by
  rcases x.2 with ⟨s, hs⟩
  let sd := dedupList s
  have hxeq := freeAb_eq_listSum x sd (nodup_dedupList s) (fun a ha => (mem_dedupList s a).mpr (hs a ha))
  rw [hxeq, linMap_listSumFreeAb]
  apply inSub_listSumFreeAb
  intro a _
  rw [linMap_smul]
  by_cases hxa : x.1 a = 0
  · rw [hxa, freeAb_zero_smul]; exact inSub_zero T
  · exact inSub_smul (x.1 a) (hL a (hx a hxa))

private theorem inSub_mono {α : Type} {S T : α → Prop} (hST : ∀ a, S a → T a)
    {x : FreeAb α} (hx : InSub S x) : InSub T x :=
  fun a ha => hST a (hx a ha)

/-! ## Section 2: Construction of PolyChainComplex P (Part 1 of main) -/

private theorem poly_iso_of_quot_eq {P : Polycomplex} {n : Nat} {x y : P.Cell n}
    (h : Quot.mk (@Polycomplex.Iso P n) x = Quot.mk (@Polycomplex.Iso P n) y) :
    P.Iso x y := by
  let pred : CellClass P n → Prop :=
    Quot.lift (fun z => P.Iso x z) (fun a b hab =>
      propext ⟨fun hxa => P.iso_trans hxa hab, fun hxb => P.iso_trans hxb (P.iso_symm hab)⟩)
  have hx : pred (Quot.mk _ x) := P.iso_refl x
  rw [h] at hx
  exact hx

private def boolSign (b : Bool) : Int := if b then -1 else 1

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> rfl

private noncomputable def cellRep (P : Polycomplex) (n : Nat) (c : CellClass P n) : P.Cell n :=
  Classical.choose (Quot.exists_rep c)

private theorem cellRep_mk (P : Polycomplex) (n : Nat) (c : CellClass P n) :
    Quot.mk (@Polycomplex.Iso P n) (cellRep P n c) = c :=
  Classical.choose_spec (Quot.exists_rep c)

private theorem iso_to_cellRep (P : Polycomplex) (n : Nat) (x : P.Cell n) :
    P.Iso x (cellRep P n (Quot.mk _ x)) :=
  poly_iso_of_quot_eq (cellRep_mk P n (Quot.mk _ x)).symm

private noncomputable def signToRep (P : Polycomplex) (n : Nat) (x : P.Cell n) : Bool :=
  P.isoSign x (cellRep P n (Quot.mk _ x)) (iso_to_cellRep P n x)

private theorem signToRep_cellRep (P : Polycomplex) (n : Nat) (c : CellClass P n) :
    signToRep P n (cellRep P n c) = false := by
  unfold signToRep
  have h1 : cellRep P n (Quot.mk _ (cellRep P n c)) = cellRep P n c := by
    rw [cellRep_mk]
  have h2 : ∀ (y : P.Cell n) (hy : y = cellRep P n c) (h : P.Iso (cellRep P n c) y),
      P.isoSign (cellRep P n c) y h = false := by
    intro y hy h; subst hy; exact P.isoSign_refl _
  exact h2 _ h1 _

private theorem signToRep_iso (P : Polycomplex) (n : Nat) {x y : P.Cell n} (h : P.Iso x y) :
    xor (P.isoSign x y h) (signToRep P n y) = signToRep P n x := by
  unfold signToRep
  have hmk : Quot.mk (@Polycomplex.Iso P n) x = Quot.mk (@Polycomplex.Iso P n) y := Quot.sound h
  have hrep : cellRep P n (Quot.mk _ x) = cellRep P n (Quot.mk _ y) := by rw [hmk]
  have h3 : ∀ (z₁ z₂ : P.Cell n) (_ : z₁ = z₂)
      (hx : P.Iso x z₁) (hy : P.Iso y z₂),
      xor (P.isoSign x y h) (P.isoSign y z₂ hy) = P.isoSign x z₁ hx := by
    intro z₁ z₂ hzz hx hy; subst hzz
    rw [← P.isoSign_trans h hy]
  exact h3 _ _ hrep (iso_to_cellRep P n x) (iso_to_cellRep P n y)

private noncomputable def orientToChain (P : Polycomplex) (n : Nat)
    (p : OrientedCell P n) : FreeAb (CellClass P n) :=
  freeAbSmul (boolSign (xor p.2 (signToRep P n p.1))) (FreeAb.single (Quot.mk _ p.1))

private noncomputable def rawToChain (P : Polycomplex) (n : Nat) :
    LinMap (OrientedCell P n) (CellClass P n) :=
  freeAbLift (orientToChain P n)

private theorem rawToChain_rel (P : Polycomplex) (n : Nat)
    {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) :
    (rawToChain P n).toFun x = (rawToChain P n).toFun y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 =>
    rw [(rawToChain P n).map_add, (rawToChain P n).map_add, ih1, ih2]
  | neg_orient p =>
    rw [linMap_neg]
    change (freeAbLift (orientToChain P n)).toFun (FreeAb.single (p.1, !p.2)) =
      FreeAb.neg ((freeAbLift (orientToChain P n)).toFun (FreeAb.single p))
    rw [freeAbLift_single, freeAbLift_single]
    unfold orientToChain
    have hx : xor (!p.2) (signToRep P n p.1) = !(xor p.2 (signToRep P n p.1)) := by
      cases p.2 <;> cases signToRep P n p.1 <;> rfl
    rw [hx, boolSign_not]
    apply freeAb_ext; intro c
    change (-boolSign (xor p.2 (signToRep P n p.1))) * (FreeAb.single _).1 c =
      -(boolSign (xor p.2 (signToRep P n p.1)) * (FreeAb.single _).1 c)
    exact Int.neg_mul _ _
  | iso_ident x y hxy b =>
    change (freeAbLift (orientToChain P n)).toFun (FreeAb.single (x, b)) =
      (freeAbLift (orientToChain P n)).toFun (FreeAb.single (y, xor b (P.isoSign x y hxy)))
    rw [freeAbLift_single, freeAbLift_single]
    unfold orientToChain
    have hmk : Quot.mk (@Polycomplex.Iso P n) x = Quot.mk (@Polycomplex.Iso P n) y :=
      Quot.sound hxy
    have hxor : xor (xor b (P.isoSign x y hxy)) (signToRep P n y) =
        xor b (signToRep P n x) := by
      rw [← signToRep_iso P n hxy]
      cases b <;> cases P.isoSign x y hxy <;> cases signToRep P n y <;> rfl
    rw [hmk, hxor]

private noncomputable def quotToChainAux (P : Polycomplex) (n : Nat) :
    PolyQuot P n → FreeAb (CellClass P n) :=
  Quot.lift (rawToChain P n).toFun (fun _ _ h => rawToChain_rel P n h)

private noncomputable def chainToRaw (P : Polycomplex) (n : Nat) :
    LinMap (CellClass P n) (OrientedCell P n) :=
  freeAbLift (fun c => FreeAb.single (cellRep P n c, false))

private noncomputable def chainToQuotAux (P : Polycomplex) (n : Nat)
    (x : FreeAb (CellClass P n)) : PolyQuot P n :=
  Quot.mk (PolyRel P n) ((chainToRaw P n).toFun x)

private theorem polyRel_neg {P : Polycomplex} {n : Nat}
    {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) :
    PolyRel P n (FreeAb.neg x) (FreeAb.neg y) := by
  have h1 : PolyRel P n (FreeAb.add (FreeAb.neg x) x) (FreeAb.add (FreeAb.neg x) y) :=
    PolyRel.add_congr (PolyRel.refl _) h
  have h2 : FreeAb.add (FreeAb.neg x) x = FreeAb.zero := by
    rw [freeAb_add_comm]; exact freeAb_add_neg x
  rw [h2] at h1
  have h3 := PolyRel.add_congr h1 (PolyRel.refl (FreeAb.neg y))
  rw [freeAb_zero_add, freeAb_add_assoc, freeAb_add_neg, freeAb_add_zero] at h3
  exact PolyRel.symm h3

private theorem polyRel_smul {P : Polycomplex} {n : Nat} (c : Int)
    {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) :
    PolyRel P n (freeAbSmul c x) (freeAbSmul c y) := by
  have hnat : ∀ (k : Nat), PolyRel P n (freeAbSmul (Int.ofNat k) x) (freeAbSmul (Int.ofNat k) y) := by
    intro k
    induction k with
    | zero =>
      change PolyRel P n (freeAbSmul 0 x) (freeAbSmul 0 y)
      rw [freeAb_zero_smul, freeAb_zero_smul]; exact PolyRel.refl _
    | succ m ih =>
      have hk : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [hk, freeAb_add_smul, freeAb_add_smul, freeAb_one_smul, freeAb_one_smul]
      exact PolyRel.add_congr ih h
  cases c with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hk : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    have hneg : ∀ z : FreeAb (OrientedCell P n),
        freeAbSmul (-(Int.ofNat (k + 1))) z = FreeAb.neg (freeAbSmul (Int.ofNat (k + 1)) z) := by
      intro z; apply freeAb_ext; intro a; exact Int.neg_mul _ _
    rw [hk, hneg, hneg]
    exact polyRel_neg (hnat (k + 1))

private theorem polyRel_listSum {P : Polycomplex} {n : Nat} {α : Type}
    (l : List α) (g₁ g₂ : α → FreeAb (OrientedCell P n))
    (h : ∀ a ∈ l, PolyRel P n (g₁ a) (g₂ a)) :
    PolyRel P n (listSumFreeAb l g₁) (listSumFreeAb l g₂) := by
  induction l with
  | nil => exact PolyRel.refl _
  | cons a t ih =>
    exact PolyRel.add_congr (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem polyChain_left_inv (P : Polycomplex) (n : Nat) (q : PolyQuot P n) :
    chainToQuotAux P n (quotToChainAux P n q) = q := by
  induction q using Quot.ind with
  | _ x =>
    change Quot.mk (PolyRel P n) ((chainToRaw P n).toFun ((rawToChain P n).toFun x)) =
      Quot.mk (PolyRel P n) x
    apply Quot.sound
    rcases x.2 with ⟨s, hs⟩
    let sd := dedupList s
    have hx := freeAb_eq_listSum x sd (nodup_dedupList s) (fun a ha => (mem_dedupList s a).mpr (hs a ha))
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [linMap_listSumFreeAb, linMap_listSumFreeAb]
    apply polyRel_listSum
    intro p _
    rw [linMap_smul, linMap_smul]
    apply polyRel_smul
    unfold rawToChain
    rw [freeAbLift_single]
    unfold orientToChain
    rw [linMap_smul]
    change PolyRel P n
      (freeAbSmul (boolSign (xor p.2 (signToRep P n p.1)))
        ((freeAbLift (fun c => FreeAb.single (cellRep P n c, false))).toFun (FreeAb.single (Quot.mk _ p.1))))
      (FreeAb.single p)
    rw [freeAbLift_single]
    have hiso := PolyRel.iso_ident p.1 (cellRep P n (Quot.mk _ p.1)) (iso_to_cellRep P n p.1) p.2
    have hxor : xor p.2 (P.isoSign p.1 (cellRep P n (Quot.mk _ p.1)) (iso_to_cellRep P n p.1)) =
        xor p.2 (signToRep P n p.1) := rfl
    rw [hxor] at hiso
    cases hsb : xor p.2 (signToRep P n p.1)
    · simp only [hsb] at hiso
      change PolyRel P n (freeAbSmul 1 (FreeAb.single (cellRep P n (Quot.mk _ p.1), false))) (FreeAb.single p)
      rw [freeAb_one_smul]
      exact PolyRel.symm hiso
    · simp only [hsb] at hiso
      change PolyRel P n (freeAbSmul (-1) (FreeAb.single (cellRep P n (Quot.mk _ p.1), false))) (FreeAb.single p)
      rw [freeAb_neg_one_smul]
      have hneg := PolyRel.neg_orient (cellRep P n (Quot.mk _ p.1), false)
      change PolyRel P n (FreeAb.single (cellRep P n (Quot.mk _ p.1), true))
        (FreeAb.neg (FreeAb.single (cellRep P n (Quot.mk _ p.1), false))) at hneg
      exact PolyRel.trans (PolyRel.symm hneg) (PolyRel.symm hiso)

private theorem polyChain_right_inv (P : Polycomplex) (n : Nat) (x : FreeAb (CellClass P n)) :
    quotToChainAux P n (chainToQuotAux P n x) = x := by
  change (LinMap.comp (rawToChain P n) (chainToRaw P n)).toFun x = (LinMap.id (CellClass P n)).toFun x
  apply linMap_ext_single
  intro c
  change (rawToChain P n).toFun ((chainToRaw P n).toFun (FreeAb.single c)) = FreeAb.single c
  unfold chainToRaw rawToChain
  rw [freeAbLift_single, freeAbLift_single]
  unfold orientToChain
  rw [signToRep_cellRep, cellRep_mk]
  change freeAbSmul 1 (FreeAb.single c) = FreeAb.single c
  exact freeAb_one_smul _

private theorem rawToChain_bdry_iso (P : Polycomplex) (n : Nat)
    {x y : P.Cell (n + 1)} (h : P.Iso x y) :
    (rawToChain P n).toFun (P.bdry n y) =
    freeAbSmul (boolSign (P.isoSign x y h)) ((rawToChain P n).toFun (P.bdry n x)) := by
  apply freeAb_ext; intro c
  rcases (P.bdry n x).2 with ⟨sx, hsx⟩
  rcases (P.bdry n y).2 with ⟨sy, hsy⟩
  let su := dedupList (sx ++ sy)
  have hnd : su.Nodup := nodup_dedupList _
  have hsux : ∀ p, (P.bdry n x).1 p ≠ 0 → p ∈ su := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_left sy (hsx p hp))
  have hsuy : ∀ p, (P.bdry n y).1 p ≠ 0 → p ∈ su := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_right sx (hsy p hp))
  have hLx := freeAbLift_eq_sum (orientToChain P n) (P.bdry n x) su hnd hsux
  have hLy := freeAbLift_eq_sum (orientToChain P n) (P.bdry n y) su hnd hsuy
  change ((freeAbLift (orientToChain P n)).toFun (P.bdry n y)).1 c =
    boolSign (P.isoSign x y h) * ((freeAbLift (orientToChain P n)).toFun (P.bdry n x)).1 c
  rw [hLx, hLy, listSumFreeAb_val, listSumFreeAb_val]
  let f : P.Cell n × Bool → Int := fun p => (orientToChain P n p).1 c
  have hf_iso : ∀ (u v : P.Cell n) (huv : P.Iso u v) (b : Bool),
      f (v, xor b (P.isoSign u v huv)) = f (u, b) := by
    intro u v huv b
    dsimp only [f, orientToChain]
    have hmk : Quot.mk (@Polycomplex.Iso P n) u = Quot.mk (@Polycomplex.Iso P n) v :=
      Quot.sound huv
    have hxor : xor (xor b (P.isoSign u v huv)) (signToRep P n v) =
        xor b (signToRep P n u) := by
      rw [← signToRep_iso P n huv]
      cases b <;> cases P.isoSign u v huv <;> cases signToRep P n v <;> rfl
    rw [hmk, hxor]
  have hf_neg : ∀ (u : P.Cell n) (b : Bool), f (u, !b) = -f (u, b) := by
    intro u b
    dsimp only [f, orientToChain]
    have hx : xor (!b) (signToRep P n u) = !(xor b (signToRep P n u)) := by
      cases b <;> cases signToRep P n u <;> rfl
    rw [hx, boolSign_not]
    change (-boolSign (xor b (signToRep P n u))) * (FreeAb.single _).1 c =
      -(boolSign (xor b (signToRep P n u)) * (FreeAb.single _).1 c)
    exact Int.neg_mul _ _
  have hb := P.bdry_iso n x y h f hf_iso hf_neg su hsux hsuy hnd
  rw [foldl_zero_eq_listSumInt, foldl_zero_eq_listSumInt] at hb
  exact hb

private noncomputable def polyD (P : Polycomplex) (n : Nat) :
    LinMap (CellClass P (n + 1)) (CellClass P n) :=
  freeAbLift (fun c => (rawToChain P n).toFun (P.bdry n (cellRep P (n + 1) c)))

private theorem polyD_compat (P : Polycomplex) (n : Nat) (x : P.Cell (n + 1)) :
    (polyD P n).toFun (quotToChainAux P (n + 1) (Quot.mk _ (FreeAb.single (x, false)))) =
    quotToChainAux P n (Quot.mk _ (P.bdry n x)) := by
  change (polyD P n).toFun ((rawToChain P (n + 1)).toFun (FreeAb.single (x, false))) =
    (rawToChain P n).toFun (P.bdry n x)
  unfold rawToChain polyD
  rw [freeAbLift_single]
  unfold orientToChain
  rw [linMap_smul, freeAbLift_single]
  have h1 := rawToChain_bdry_iso P n (iso_to_cellRep P (n + 1) x)
  change freeAbSmul (boolSign (xor false (signToRep P (n + 1) x)))
      ((rawToChain P n).toFun (P.bdry n (cellRep P (n + 1) (Quot.mk _ x)))) =
    (rawToChain P n).toFun (P.bdry n x)
  rw [h1, ← freeAb_mul_smul]
  have hsq : boolSign (xor false (signToRep P (n + 1) x)) *
      boolSign (P.isoSign x (cellRep P (n + 1) (Quot.mk _ x)) (iso_to_cellRep P (n + 1) x)) = 1 := by
    change boolSign (xor false (signToRep P (n + 1) x)) * boolSign (signToRep P (n + 1) x) = 1
    cases signToRep P (n + 1) x <;> rfl
  rw [hsq, freeAb_one_smul]

private theorem polyD_comp_d (P : Polycomplex) (n : Nat) (x : FreeAb (CellClass P (n + 2))) :
    (polyD P n).toFun ((polyD P (n + 1)).toFun x) = FreeAb.zero := by
  let L0 : LinMap (CellClass P (n + 2)) (CellClass P n) :=
    { toFun := fun _ => FreeAb.zero
      map_zero := rfl
      map_add := fun _ _ => (freeAb_add_zero _).symm }
  change (LinMap.comp (polyD P n) (polyD P (n + 1))).toFun x = L0.toFun x
  apply linMap_ext_single
  intro c
  change (polyD P n).toFun ((polyD P (n + 1)).toFun (FreeAb.single c)) = FreeAb.zero
  have h1 : (polyD P (n + 1)).toFun (FreeAb.single c) =
      (rawToChain P (n + 1)).toFun (P.bdry (n + 1) (cellRep P (n + 2) c)) :=
    freeAbLift_single _ c
  rw [h1]
  let z := cellRep P (n + 2) c
  rcases (P.bdry (n + 1) z).2 with ⟨sx0, hsx0⟩
  let sx := dedupList sx0
  have hndsx : sx.Nodup := nodup_dedupList _
  have hsx : ∀ p, (P.bdry (n + 1) z).1 p ≠ 0 → p ∈ sx :=
    fun p hp => (mem_dedupList _ _).mpr (hsx0 p hp)
  have hstep1 : (rawToChain P (n + 1)).toFun (P.bdry (n + 1) z) =
      listSumFreeAb sx (fun p => freeAbSmul ((P.bdry (n + 1) z).1 p) (orientToChain P (n + 1) p)) :=
    freeAbLift_eq_sum (orientToChain P (n + 1)) (P.bdry (n + 1) z) sx hndsx hsx
  rw [hstep1, linMap_listSumFreeAb]
  let sy0 : List (P.Cell n × Bool) := sx.flatMap (fun p => Classical.choose (P.bdry n p.1).2)
  let sy := dedupList sy0
  have hndsy : sy.Nodup := nodup_dedupList _
  have hsy : ∀ p ∈ sx, ∀ q, (P.bdry n p.1).1 q ≠ 0 → q ∈ sy := by
    intro p hp q hq
    apply (mem_dedupList _ _).mpr
    exact List.mem_flatMap.mpr ⟨p, hp, Classical.choose_spec (P.bdry n p.1).2 q hq⟩
  apply freeAb_ext; intro d
  rw [listSumFreeAb_val]
  let f : P.Cell n × Bool → Int := fun q => (orientToChain P n q).1 d
  have hf_iso : ∀ (u v : P.Cell n) (huv : P.Iso u v) (b : Bool),
      f (v, xor b (P.isoSign u v huv)) = f (u, b) := by
    intro u v huv b
    dsimp only [f, orientToChain]
    have hmk : Quot.mk (@Polycomplex.Iso P n) u = Quot.mk (@Polycomplex.Iso P n) v :=
      Quot.sound huv
    have hxor : xor (xor b (P.isoSign u v huv)) (signToRep P n v) =
        xor b (signToRep P n u) := by
      rw [← signToRep_iso P n huv]
      cases b <;> cases P.isoSign u v huv <;> cases signToRep P n v <;> rfl
    rw [hmk, hxor]
  have hf_neg : ∀ (u : P.Cell n) (b : Bool), f (u, !b) = -f (u, b) := by
    intro u b
    dsimp only [f, orientToChain]
    have hx : xor (!b) (signToRep P n u) = !(xor b (signToRep P n u)) := by
      cases b <;> cases signToRep P n u <;> rfl
    rw [hx, boolSign_not]
    change (-boolSign (xor b (signToRep P n u))) * (FreeAb.single _).1 d =
      -(boolSign (xor b (signToRep P n u)) * (FreeAb.single _).1 d)
    exact Int.neg_mul _ _
  have hsq := P.bdry_sq n z f hf_iso hf_neg sx sy hsx hndsx hsy hndsy
  rw [foldl_zero_eq_listSumInt] at hsq
  change listSumInt sx (fun p => ((polyD P n).toFun (freeAbSmul ((P.bdry (n + 1) z).1 p)
      (orientToChain P (n + 1) p))).1 d) = 0
  rw [← hsq]
  apply listSumInt_congr
  intro p hp
  rw [linMap_smul]
  unfold orientToChain
  rw [linMap_smul]
  have hd_single : (polyD P n).toFun (FreeAb.single (Quot.mk _ p.1)) =
      (rawToChain P n).toFun (P.bdry n (cellRep P (n + 1) (Quot.mk _ p.1))) :=
    freeAbLift_single _ _
  rw [hd_single, rawToChain_bdry_iso P n (iso_to_cellRep P (n + 1) p.1)]
  unfold rawToChain
  rw [freeAbLift_eq_sum (orientToChain P n) (P.bdry n p.1) sy hndsy (hsy p hp)]
  rw [foldl_zero_eq_listSumInt]
  change (P.bdry (n + 1) z).1 p *
      (boolSign (xor p.2 (signToRep P (n + 1) p.1)) *
        (boolSign (signToRep P (n + 1) p.1) *
          (listSumFreeAb sy (fun q => freeAbSmul ((P.bdry n p.1).1 q) (orientToChain P n q))).1 d)) =
    (P.bdry (n + 1) z).1 p * (if p.2 then -1 else 1) *
      listSumInt sy (fun q => (P.bdry n p.1).1 q * f q)
  rw [listSumFreeAb_val]
  have hsign : boolSign (xor p.2 (signToRep P (n + 1) p.1)) *
      boolSign (signToRep P (n + 1) p.1) = (if p.2 then -1 else 1) := by
    cases p.2 <;> cases signToRep P (n + 1) p.1 <;> rfl
  rw [← Int.mul_assoc (boolSign _), hsign, Int.mul_assoc]; rfl

private theorem poly_aug_comp_d (P : Polycomplex) (x : FreeAb (CellClass P 1)) :
    (freeAbLiftInt (fun _ : CellClass P 0 => 1)).toFun ((polyD P 0).toFun x) = 0 := by
  let L1 : IntLinMap (CellClass P 1) :=
    { toFun := fun y => (freeAbLiftInt (fun _ => 1)).toFun ((polyD P 0).toFun y)
      map_zero := by rw [(polyD P 0).map_zero, (freeAbLiftInt _).map_zero]
      map_add := fun a b => by rw [(polyD P 0).map_add, (freeAbLiftInt _).map_add] }
  let L2 : IntLinMap (CellClass P 1) :=
    { toFun := fun _ => 0
      map_zero := rfl
      map_add := fun _ _ => rfl }
  change L1.toFun x = L2.toFun x
  apply intLinMap_ext_single
  intro c
  change (freeAbLiftInt (fun _ => 1)).toFun ((polyD P 0).toFun (FreeAb.single c)) = 0
  unfold polyD
  rw [freeAbLift_single]
  let z := cellRep P 1 c
  rcases (P.bdry 0 z).2 with ⟨s0, hs0⟩
  let s := dedupList s0
  have hnd : s.Nodup := nodup_dedupList _
  have hs : ∀ p, (P.bdry 0 z).1 p ≠ 0 → p ∈ s :=
    fun p hp => (mem_dedupList _ _).mpr (hs0 p hp)
  unfold rawToChain
  rw [freeAbLift_eq_sum (orientToChain P 0) (P.bdry 0 z) s hnd hs, intLinMap_listSumFreeAb]
  have haug := P.bdry_aug z s hs hnd
  rw [foldl_zero_eq_listSumInt] at haug
  rw [← haug]
  apply listSumInt_congr
  intro p _
  rw [intLinMap_smul]
  unfold orientToChain
  rw [intLinMap_smul, freeAbLiftInt_single, Int.mul_one]
  have hs0z : signToRep P 0 p.1 = false := P.isoSign_zero p.1 _ _
  rw [hs0z]
  have hxb : xor p.2 false = p.2 := by cases p.2 <;> rfl
  rw [hxb]
  rfl

private theorem polyD_face (P : Polycomplex) (n : Nat) (c : CellClass P (n + 1))
    (c' : CellClass P n) (h : ((polyD P n).toFun (FreeAb.single c)).1 c' ≠ 0) :
    ClassFaceLe P ⟨n, c'⟩ ⟨n + 1, c⟩ := by
  have h1 : (polyD P n).toFun (FreeAb.single c) =
      (rawToChain P n).toFun (P.bdry n (cellRep P (n + 1) c)) :=
    freeAbLift_single _ c
  rw [h1] at h
  have hsub : InSub (fun d : CellClass P n => ClassFaceLe P ⟨n, d⟩ ⟨n + 1, c⟩)
      ((rawToChain P n).toFun (P.bdry n (cellRep P (n + 1) c))) := by
    exact linMap_inSub (T := fun d : CellClass P n => ClassFaceLe P ⟨n, d⟩ ⟨n + 1, c⟩)
      (S := fun p => P.FaceLe ⟨n, p.1⟩ ⟨n + 1, cellRep P (n + 1) c⟩) (rawToChain P n) (by
    · intro p hp
      change InSub _ ((freeAbLift (orientToChain P n)).toFun (FreeAb.single p))
      rw [freeAbLift_single]
      unfold orientToChain
      apply inSub_smul
      apply inSub_single
      exact ⟨p.1, cellRep P (n + 1) c, rfl, cellRep_mk P (n + 1) c, hp⟩
    ) (fun p hp => P.bdry_face n (cellRep P (n + 1) c) p.1 p.2 hp)
  exact hsub c' h

private noncomputable def buildPolyChainComplex (P : Polycomplex) : PolyChainComplex P where
  chain :=
    { d := polyD P
      d_comp_d := polyD_comp_d P
      aug := freeAbLiftInt (fun _ => 1)
      aug_single := fun b => freeAbLiftInt_single _ b
      aug_comp_d := poly_aug_comp_d P }
  quotToChain := quotToChainAux P
  chainToQuot := chainToQuotAux P
  left_inv := polyChain_left_inv P
  right_inv := polyChain_right_inv P
  map_add := fun n x y => (rawToChain P n).map_add x y
  d_compat := polyD_compat P
  d_face := polyD_face P

/-! ## Section 3: Acyclic Carrier Theorem, Homology Isomorphism, Subdivision Invariance -/

private structure PartialChainMap {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D) (N : Nat) where
  f : (n : Nat) → n ≤ N → LinMap (B₁ n) (B₂ n)
  carried : ∀ (n : Nat) (hn : n ≤ N) (b : B₁ n),
    InSub (K.carrier n b n) ((f n hn).toFun (FreeAb.single b))
  aug_eq : ∀ x, D.aug.toFun ((f 0 (Nat.zero_le N)).toFun x) = C.aug.toFun x
  comm : ∀ (n : Nat) (hn : n + 1 ≤ N) (x : FreeAb (B₁ (n + 1))),
    (D.d n).toFun ((f (n + 1) hn).toFun x) = (f n (Nat.le_of_succ_le hn)).toFun ((C.d n).toFun x)

private noncomputable def basePartialChainMap {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D) :
    PartialChainMap C D K 0 :=
  
    let f0 := freeAbLift (fun b : B₁ 0 => Classical.choose (K.acyclic 0 b).1)
    { f := fun n hn => by
        cases n with
        | zero => exact f0
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hn)
      carried := fun n hn b => by
        cases n with
        | zero =>
          change InSub (K.carrier 0 b 0) (f0.toFun (FreeAb.single b))
          rw [freeAbLift_single]
          exact (Classical.choose_spec (K.acyclic 0 b).1).1
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hn)
      aug_eq := fun x => by
        let L1 : IntLinMap (B₁ 0) :=
          { toFun := fun y => D.aug.toFun (f0.toFun y)
            map_zero := by rw [f0.map_zero, D.aug.map_zero]
            map_add := fun a b => by rw [f0.map_add, D.aug.map_add] }
        change L1.toFun x = C.aug.toFun x
        apply intLinMap_ext_single
        intro b
        change D.aug.toFun (f0.toFun (FreeAb.single b)) = C.aug.toFun (FreeAb.single b)
        rw [freeAbLift_single, C.aug_single]
        exact (Classical.choose_spec (K.acyclic 0 b).1).2
      comm := fun _ hn => False.elim (Nat.not_succ_le_zero _ hn) }

private noncomputable def extendPartialChainMap {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D)
    (N : Nat) (prev : PartialChainMap C D K N) : PartialChainMap C D K (N + 1) :=
    have hfill : ∀ b : B₁ (N + 1),
        ∃ y : FreeAb (B₂ (N + 1)),
          InSub (K.carrier (N + 1) b (N + 1)) y ∧
          (D.d N).toFun y = (prev.f N (Nat.le_refl N)).toFun ((C.d N).toFun (FreeAb.single b)) := by
      intro b
      let z := (prev.f N (Nat.le_refl N)).toFun ((C.d N).toFun (FreeAb.single b))
      have hz_car : InSub (K.carrier (N + 1) b N) z :=
        linMap_inSub (T := K.carrier (N + 1) b N)
          (S := fun b' => ((C.d N).toFun (FreeAb.single b)).1 b' ≠ 0)
          (prev.f N (Nat.le_refl N))
          (fun b' hb' => inSub_mono (K.monotone N b b' hb' N) (prev.carried N (Nat.le_refl N) b'))
          (fun _ hb' => hb')
      cases N with
      | zero =>
        have haug : D.aug.toFun z = 0 := by
          dsimp only [z]
          rw [prev.aug_eq, C.aug_comp_d]
        exact (K.acyclic 1 b).2.1 z hz_car haug
      | succ M =>
        have hdz : (D.d M).toFun z = FreeAb.zero := by
          dsimp only [z]
          rw [prev.comm M (Nat.le_refl (M + 1)), C.d_comp_d, (prev.f M _).map_zero]
        exact (K.acyclic (M + 2) b).2.2 M z hz_car hdz
    let fNext := freeAbLift (fun b : B₁ (N + 1) => Classical.choose (hfill b))
    { f := fun n hn =>
        if h : n ≤ N then prev.f n h
        else
          have heq : n = N + 1 := by omega
          heq ▸ fNext
      carried := fun n hn b => by
        by_cases h : n ≤ N
        · simp only [h, ↓reduceDIte]; exact prev.carried n h b
        · have heq : n = N + 1 := by omega
          subst heq
          simp only [h, ↓reduceDIte]
          change InSub (K.carrier (N + 1) b (N + 1)) (fNext.toFun (FreeAb.single b))
          rw [freeAbLift_single]
          exact (Classical.choose_spec (hfill b)).1
      aug_eq := fun x => by
        have h0 : 0 ≤ N := Nat.zero_le N
        simp only [h0, ↓reduceDIte]
        exact prev.aug_eq x
      comm := fun n hn x => by
        by_cases h : n + 1 ≤ N
        · have hn' : n ≤ N := Nat.le_of_succ_le h
          simp only [h, hn', ↓reduceDIte]
          exact prev.comm n h x
        · have heq : n = N := by omega
          subst n
          have hn' : N ≤ N := Nat.le_refl N
          simp only [h, hn', ↓reduceDIte]
          change (LinMap.comp (D.d N) fNext).toFun x =
            (LinMap.comp (prev.f N hn') (C.d N)).toFun x
          apply linMap_ext_single
          intro b
          change (D.d N).toFun (fNext.toFun (FreeAb.single b)) =
            (prev.f N hn').toFun ((C.d N).toFun (FreeAb.single b))
          rw [freeAbLift_single]
          exact (Classical.choose_spec (hfill b)).2 }

private noncomputable def buildPartialChainMap {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D) :
    (N : Nat) → PartialChainMap C D K N
  | 0 => basePartialChainMap C D K
  | N + 1 => extendPartialChainMap C D K N (buildPartialChainMap C D K N)

private theorem buildPartialChainMap_agree {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D)
    (N : Nat) (n : Nat) (hn : n ≤ N) :
    (buildPartialChainMap C D K (N + 1)).f n (Nat.le_succ_of_le hn) =
    (buildPartialChainMap C D K N).f n hn := by
  simp only [buildPartialChainMap, extendPartialChainMap, hn, ↓reduceDIte]

private theorem acyclic_carrier_exists {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D) :
    ∃ φ : ChainMap C D, φ.PreservesAug ∧ φ.CarriedBy K := by
  let φ : ChainMap C D :=
    { f := fun n => (buildPartialChainMap C D K n).f n (Nat.le_refl n)
      comm := fun n x => by
        have h1 := (buildPartialChainMap C D K (n + 1)).comm n (Nat.le_refl (n + 1)) x
        rw [buildPartialChainMap_agree C D K n n (Nat.le_refl n)] at h1
        exact h1 }
  refine ⟨φ, ?_, ?_⟩
  · intro x
    exact (buildPartialChainMap C D K 0).aug_eq x
  · intro n b
    exact (buildPartialChainMap C D K n).carried n (Nat.le_refl n) b

private structure PartialHomotopy {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (K : AcyclicCarrier C D) (φ ψ : ChainMap C D) (N : Nat) where
  H : (n : Nat) → n ≤ N → LinMap (B₁ n) (B₂ (n + 1))
  carried : ∀ (n : Nat) (hn : n ≤ N) (b : B₁ n),
    InSub (K.carrier n b (n + 1)) ((H n hn).toFun (FreeAb.single b))
  hom_zero : ∀ x : FreeAb (B₁ 0),
    (D.d 0).toFun ((H 0 (Nat.zero_le N)).toFun x) =
    FreeAb.sub ((ψ.f 0).toFun x) ((φ.f 0).toFun x)
  hom_succ : ∀ (n : Nat) (hn : n + 1 ≤ N) (x : FreeAb (B₁ (n + 1))),
    FreeAb.add ((D.d (n + 1)).toFun ((H (n + 1) hn).toFun x))
      ((H n (Nat.le_of_succ_le hn)).toFun ((C.d n).toFun x)) =
    FreeAb.sub ((ψ.f (n + 1)).toFun x) ((φ.f (n + 1)).toFun x)

private noncomputable def basePartialHomotopy {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (K : AcyclicCarrier C D) (φ ψ : ChainMap C D)
    (hφ_aug : φ.PreservesAug) (hψ_aug : ψ.PreservesAug)
    (hφ_car : φ.CarriedBy K) (hψ_car : ψ.CarriedBy K) :
    PartialHomotopy K φ ψ 0 :=
    have hfill : ∀ b : B₁ 0,
        ∃ y : FreeAb (B₂ 1),
          InSub (K.carrier 0 b 1) y ∧
          (D.d 0).toFun y = FreeAb.sub ((ψ.f 0).toFun (FreeAb.single b))
            ((φ.f 0).toFun (FreeAb.single b)) := by
      intro b
      let z := FreeAb.sub ((ψ.f 0).toFun (FreeAb.single b)) ((φ.f 0).toFun (FreeAb.single b))
      have hz_car : InSub (K.carrier 0 b 0) z := inSub_sub (hψ_car 0 b) (hφ_car 0 b)
      have hz_aug : D.aug.toFun z = 0 := by
        dsimp only [z]
        rw [intLinMap_sub, hψ_aug, hφ_aug]
        omega
      exact (K.acyclic 0 b).2.1 z hz_car hz_aug
    let H0 := freeAbLift (fun b : B₁ 0 => Classical.choose (hfill b))
    { H := fun n hn => by
        cases n with
        | zero => exact H0
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hn)
      carried := fun n hn b => by
        cases n with
        | zero =>
          change InSub (K.carrier 0 b 1) (H0.toFun (FreeAb.single b))
          rw [freeAbLift_single]
          exact (Classical.choose_spec (hfill b)).1
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ hn)
      hom_zero := fun x => by
        let L1 : LinMap (B₁ 0) (B₂ 0) := LinMap.comp (D.d 0) H0
        let L2 : LinMap (B₁ 0) (B₂ 0) :=
          { toFun := fun y => FreeAb.sub ((ψ.f 0).toFun y) ((φ.f 0).toFun y)
            map_zero := by
              rw [(ψ.f 0).map_zero, (φ.f 0).map_zero]
              apply freeAb_ext; intro _; rfl
            map_add := fun a b => by
              rw [(ψ.f 0).map_add, (φ.f 0).map_add]
              apply freeAb_ext; intro c
              change ((ψ.f 0).toFun a).1 c + ((ψ.f 0).toFun b).1 c +
                -(((φ.f 0).toFun a).1 c + ((φ.f 0).toFun b).1 c) =
                (((ψ.f 0).toFun a).1 c + -((φ.f 0).toFun a).1 c) +
                (((ψ.f 0).toFun b).1 c + -((φ.f 0).toFun b).1 c)
              omega }
        change L1.toFun x = L2.toFun x
        apply linMap_ext_single
        intro b
        change (D.d 0).toFun (H0.toFun (FreeAb.single b)) =
          FreeAb.sub ((ψ.f 0).toFun (FreeAb.single b)) ((φ.f 0).toFun (FreeAb.single b))
        rw [freeAbLift_single]
        exact (Classical.choose_spec (hfill b)).2
      hom_succ := fun _ hn => False.elim (Nat.not_succ_le_zero _ hn) }

private noncomputable def extendPartialHomotopy {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (K : AcyclicCarrier C D) (φ ψ : ChainMap C D)
    (hφ_car : φ.CarriedBy K) (hψ_car : ψ.CarriedBy K)
    (N : Nat) (prev : PartialHomotopy K φ ψ N) : PartialHomotopy K φ ψ (N + 1) :=
    have hfill : ∀ b : B₁ (N + 1),
        ∃ y : FreeAb (B₂ (N + 2)),
          InSub (K.carrier (N + 1) b (N + 2)) y ∧
          (D.d (N + 1)).toFun y =
            FreeAb.sub
              (FreeAb.sub ((ψ.f (N + 1)).toFun (FreeAb.single b))
                ((φ.f (N + 1)).toFun (FreeAb.single b)))
              ((prev.H N (Nat.le_refl N)).toFun ((C.d N).toFun (FreeAb.single b))) := by
      intro b
      let z := FreeAb.sub
        (FreeAb.sub ((ψ.f (N + 1)).toFun (FreeAb.single b))
          ((φ.f (N + 1)).toFun (FreeAb.single b)))
        ((prev.H N (Nat.le_refl N)).toFun ((C.d N).toFun (FreeAb.single b)))
      have hz_car : InSub (K.carrier (N + 1) b (N + 1)) z :=
        inSub_sub (inSub_sub (hψ_car (N + 1) b) (hφ_car (N + 1) b))
          (linMap_inSub (T := K.carrier (N + 1) b (N + 1))
            (S := fun b' => ((C.d N).toFun (FreeAb.single b)).1 b' ≠ 0)
            (prev.H N (Nat.le_refl N))
            (fun b' hb' => inSub_mono (K.monotone N b b' hb' (N + 1)) (prev.carried N (Nat.le_refl N) b'))
            (fun _ hb' => hb'))
      have hdz : (D.d N).toFun z = FreeAb.zero := by
        dsimp only [z]
        rw [linMap_sub, linMap_sub, ψ.comm, φ.comm]
        cases N with
        | zero =>
          rw [prev.hom_zero]
          apply freeAb_ext; intro a
          change (((ψ.f 0).toFun ((C.d 0).toFun (FreeAb.single b))).1 a +
            -((φ.f 0).toFun ((C.d 0).toFun (FreeAb.single b))).1 a) +
            -(((ψ.f 0).toFun ((C.d 0).toFun (FreeAb.single b))).1 a +
            -((φ.f 0).toFun ((C.d 0).toFun (FreeAb.single b))).1 a) = 0
          omega
        | succ M =>
          have hprev := prev.hom_succ M (Nat.le_refl (M + 1)) ((C.d (M + 1)).toFun (FreeAb.single b))
          rw [C.d_comp_d, (prev.H M _).map_zero, freeAb_add_zero] at hprev
          rw [hprev]
          apply freeAb_ext; intro a
          change (((ψ.f (M + 1)).toFun ((C.d (M + 1)).toFun (FreeAb.single b))).1 a +
            -((φ.f (M + 1)).toFun ((C.d (M + 1)).toFun (FreeAb.single b))).1 a) +
            -(((ψ.f (M + 1)).toFun ((C.d (M + 1)).toFun (FreeAb.single b))).1 a +
            -((φ.f (M + 1)).toFun ((C.d (M + 1)).toFun (FreeAb.single b))).1 a) = 0
          omega
      exact (K.acyclic (N + 1) b).2.2 N z hz_car hdz
    let HNext := freeAbLift (fun b : B₁ (N + 1) => Classical.choose (hfill b))
    { H := fun n hn =>
        if h : n ≤ N then prev.H n h
        else
          have heq : n = N + 1 := by omega
          heq ▸ HNext
      carried := fun n hn b => by
        by_cases h : n ≤ N
        · simp only [h, ↓reduceDIte]; exact prev.carried n h b
        · have heq : n = N + 1 := by omega
          subst heq
          simp only [h, ↓reduceDIte]
          change InSub (K.carrier (N + 1) b (N + 2)) (HNext.toFun (FreeAb.single b))
          rw [freeAbLift_single]
          exact (Classical.choose_spec (hfill b)).1
      hom_zero := fun x => by
        have h0 : 0 ≤ N := Nat.zero_le N
        simp only [h0, ↓reduceDIte]
        exact prev.hom_zero x
      hom_succ := fun n hn x => by
        by_cases h : n + 1 ≤ N
        · have hn' : n ≤ N := Nat.le_of_succ_le h
          simp only [h, hn', ↓reduceDIte]
          exact prev.hom_succ n h x
        · have heq : n = N := by omega
          subst n
          have hn' : N ≤ N := Nat.le_refl N
          simp only [h, hn', ↓reduceDIte]
          let L1 : LinMap (B₁ (N + 1)) (B₂ (N + 1)) :=
            { toFun := fun y => FreeAb.add ((D.d (N + 1)).toFun (HNext.toFun y))
                ((prev.H N hn').toFun ((C.d N).toFun y))
              map_zero := by
                rw [HNext.map_zero, (D.d (N + 1)).map_zero, (C.d N).map_zero,
                  (prev.H N hn').map_zero, freeAb_add_zero]
              map_add := fun a b => by
                rw [HNext.map_add, (D.d (N + 1)).map_add, (C.d N).map_add, (prev.H N hn').map_add]
                apply freeAb_ext; intro c
                change ((D.d (N + 1)).toFun (HNext.toFun a)).1 c +
                  ((D.d (N + 1)).toFun (HNext.toFun b)).1 c +
                  (((prev.H N hn').toFun ((C.d N).toFun a)).1 c +
                   ((prev.H N hn').toFun ((C.d N).toFun b)).1 c) =
                  (((D.d (N + 1)).toFun (HNext.toFun a)).1 c +
                   ((prev.H N hn').toFun ((C.d N).toFun a)).1 c) +
                  (((D.d (N + 1)).toFun (HNext.toFun b)).1 c +
                   ((prev.H N hn').toFun ((C.d N).toFun b)).1 c)
                omega }
          let L2 : LinMap (B₁ (N + 1)) (B₂ (N + 1)) :=
            { toFun := fun y => FreeAb.sub ((ψ.f (N + 1)).toFun y) ((φ.f (N + 1)).toFun y)
              map_zero := by
                rw [(ψ.f (N + 1)).map_zero, (φ.f (N + 1)).map_zero]
                apply freeAb_ext; intro _; rfl
              map_add := fun a b => by
                rw [(ψ.f (N + 1)).map_add, (φ.f (N + 1)).map_add]
                apply freeAb_ext; intro c
                change ((ψ.f (N + 1)).toFun a).1 c + ((ψ.f (N + 1)).toFun b).1 c +
                  -(((φ.f (N + 1)).toFun a).1 c + ((φ.f (N + 1)).toFun b).1 c) =
                  (((ψ.f (N + 1)).toFun a).1 c + -((φ.f (N + 1)).toFun a).1 c) +
                  (((ψ.f (N + 1)).toFun b).1 c + -((φ.f (N + 1)).toFun b).1 c)
                omega }
          change L1.toFun x = L2.toFun x
          apply linMap_ext_single
          intro b
          change FreeAb.add ((D.d (N + 1)).toFun (HNext.toFun (FreeAb.single b)))
              ((prev.H N hn').toFun ((C.d N).toFun (FreeAb.single b))) =
            FreeAb.sub ((ψ.f (N + 1)).toFun (FreeAb.single b))
              ((φ.f (N + 1)).toFun (FreeAb.single b))
          rw [freeAbLift_single, (Classical.choose_spec (hfill b)).2, freeAb_sub_add_cancel] }

private noncomputable def buildPartialHomotopy {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (K : AcyclicCarrier C D) (φ ψ : ChainMap C D)
    (hφ_aug : φ.PreservesAug) (hψ_aug : ψ.PreservesAug)
    (hφ_car : φ.CarriedBy K) (hψ_car : ψ.CarriedBy K) :
    (N : Nat) → PartialHomotopy K φ ψ N
  | 0 => basePartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car
  | N + 1 => extendPartialHomotopy K φ ψ hφ_car hψ_car N
      (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car N)

private theorem buildPartialHomotopy_agree {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (K : AcyclicCarrier C D) (φ ψ : ChainMap C D)
    (hφ_aug : φ.PreservesAug) (hψ_aug : ψ.PreservesAug)
    (hφ_car : φ.CarriedBy K) (hψ_car : ψ.CarriedBy K)
    (N n : Nat) (hn : n ≤ N) :
    (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car (N + 1)).H n (Nat.le_succ_of_le hn) =
    (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car N).H n hn := by
  simp only [buildPartialHomotopy, extendPartialHomotopy, hn, ↓reduceDIte]

private theorem acyclic_carrier_unique {B₁ B₂ : Nat → Type}
    (C : AugChainComplex B₁) (D : AugChainComplex B₂) (K : AcyclicCarrier C D)
    (φ ψ : ChainMap C D)
    (hφ_aug : φ.PreservesAug) (hψ_aug : ψ.PreservesAug)
    (hφ_car : φ.CarriedBy K) (hψ_car : ψ.CarriedBy K) :
    ∃ ht : ChainHomotopy φ ψ, ht.CarriedBy K := by
  let ht : ChainHomotopy φ ψ :=
    { H := fun n => (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car n).H n (Nat.le_refl n)
      homotopy_zero := fun x =>
        (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car 0).hom_zero x
      homotopy_succ := fun n x => by
        have h1 := (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car (n + 1)).hom_succ
          n (Nat.le_refl (n + 1)) x
        rw [buildPartialHomotopy_agree K φ ψ hφ_aug hψ_aug hφ_car hψ_car n n (Nat.le_refl n)] at h1
        exact h1 }
  refine ⟨ht, ?_⟩
  intro n b
  exact (buildPartialHomotopy K φ ψ hφ_aug hψ_aug hφ_car hψ_car n).carried n (Nat.le_refl n) b

private def cycleMap {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (φ : ChainMap C D) (n : Nat) (z : Cycle C n) : Cycle D n :=
  ⟨(φ.f n).toFun z.1, by
    cases n with
    | zero => trivial
    | succ m =>
      change (D.d m).toFun ((φ.f (m + 1)).toFun z.1) = FreeAb.zero
      rw [φ.comm, z.2, (φ.f m).map_zero]⟩

private def homologyMap {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (φ : ChainMap C D) (n : Nat) : Homology C n → Homology D n :=
  Quot.lift (fun z => Quot.mk (Homologous D n) (cycleMap φ n z)) (by
    intro z₁ z₂ h
    apply Quot.sound
    rcases h with ⟨w, hw⟩
    refine ⟨(φ.f (n + 1)).toFun w, ?_⟩
    rw [φ.comm, hw, linMap_sub]
    rfl)

private theorem homotopy_equiv_induced_iso {B₁ B₂ : Nat → Type}
    {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (φ : ChainMap C D) (ψ : ChainMap D C)
    (ht1 : ChainHomotopy (ChainMap.id C) (ChainMap.comp ψ φ))
    (ht2 : ChainHomotopy (ChainMap.id D) (ChainMap.comp φ ψ))
    (n : Nat) : InducedHomologyIso φ n := by
  refine ⟨homologyMap φ n, homologyMap ψ n, ?_, ?_, ?_, ?_⟩
  · intro z; rfl
  · intro z₁ z₂
    change Quot.mk (Homologous D n) (cycleMap φ n (Cycle.add z₁ z₂)) =
      Quot.mk (Homologous D n) (Cycle.add (cycleMap φ n z₁) (cycleMap φ n z₂))
    congr 1
    apply Subtype.ext
    exact (φ.f n).map_add z₁.1 z₂.1
  · intro h
    induction h using Quot.ind with
    | _ z =>
      change Quot.mk (Homologous C n) (cycleMap ψ n (cycleMap φ n z)) =
        Quot.mk (Homologous C n) z
      apply Quot.sound
      refine ⟨(ht1.H n).toFun z.1, ?_⟩
      cases n with
      | zero => exact ht1.homotopy_zero z.1
      | succ m =>
        have h1 := ht1.homotopy_succ m z.1
        rw [z.2, (ht1.H m).map_zero, freeAb_add_zero] at h1
        exact h1
  · intro h
    induction h using Quot.ind with
    | _ z =>
      change Quot.mk (Homologous D n) (cycleMap φ n (cycleMap ψ n z)) =
        Quot.mk (Homologous D n) z
      apply Quot.sound
      refine ⟨(ht2.H n).toFun z.1, ?_⟩
      cases n with
      | zero => exact ht2.homotopy_zero z.1
      | succ m =>
        have h1 := ht2.homotopy_succ m z.1
        rw [z.2, (ht2.H m).map_zero, freeAb_add_zero] at h1
        exact h1

private theorem classFaceLe_refl (P : Polycomplex) (c : Σ n : Nat, CellClass P n) :
    ClassFaceLe P c c :=
  ⟨cellRep P c.1 c.2, cellRep P c.1 c.2, cellRep_mk P c.1 c.2, cellRep_mk P c.1 c.2,
    P.face_refl _⟩

private theorem classFaceLe_trans (P : Polycomplex)
    {a b c : Σ n : Nat, CellClass P n}
    (hab : ClassFaceLe P a b) (hbc : ClassFaceLe P b c) :
    ClassFaceLe P a c := by
  rcases hab with ⟨xa, yb, hxa, hyb, hfab⟩
  rcases hbc with ⟨xb, yc, hxb, hyc, hfbc⟩
  have hiso : P.Iso yb xb := poly_iso_of_quot_eq (hyb.trans hxb.symm)
  have hfab' : P.FaceLe ⟨a.1, xa⟩ ⟨b.1, xb⟩ :=
    P.face_iso (P.iso_refl xa) hiso hfab
  exact ⟨xa, yc, hxa, hyc, P.face_trans hfab' hfbc⟩

private theorem prove_subdivision_invariance
    (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
    (S : Subdivision P P' CP CP') :
    ∃ φ : ChainMap CP'.chain CP.chain,
      φ.PreservesAug ∧
      Nonempty (ChainHomotopy (ChainMap.id CP.chain) (ChainMap.comp φ S.sd)) ∧
      Nonempty (ChainHomotopy (ChainMap.id CP'.chain) (ChainMap.comp S.sd φ)) ∧
      ∀ n : Nat, InducedHomologyIso S.sd n := by
  -- 1. Reverse acyclic carrier L : CP'.chain → CP.chain
  let L : AcyclicCarrier CP'.chain CP.chain :=
    { carrier := fun n b' k c => ClassFaceLe P ⟨k, c⟩ (S.carr n b')
      acyclic := fun n b' => S.closedCellAcyclic (S.carr n b').1 (S.carr n b').2
      monotone := fun n b' d' hd' k c hc =>
        classFaceLe_trans P hc (S.carr_monotone n b' d' (CP'.d_face n b' d' hd')) }
  rcases acyclic_carrier_exists CP'.chain CP.chain L with ⟨φ, hφ_aug, hφ_car⟩
  -- 2. Acyclic carrier KP : CP.chain → CP.chain for id ≃ φ ∘ sd
  let KP : AcyclicCarrier CP.chain CP.chain :=
    { carrier := fun n c k c' => ClassFaceLe P ⟨k, c'⟩ ⟨n, c⟩
      acyclic := fun n c => S.closedCellAcyclic n c
      monotone := fun n c d hd k c' hc' =>
        classFaceLe_trans P hc' (CP.d_face n c d hd) }
  have hidP_aug : (ChainMap.id CP.chain).PreservesAug := fun _ => rfl
  have hcompP_aug : (ChainMap.comp φ S.sd).PreservesAug := fun x => by
    change CP.chain.aug.toFun ((φ.f 0).toFun ((S.sd.f 0).toFun x)) = CP.chain.aug.toFun x
    rw [hφ_aug, S.sd_aug]
  have hidP_car : (ChainMap.id CP.chain).CarriedBy KP := fun n c =>
    inSub_single (classFaceLe_refl P ⟨n, c⟩)
  have hcompP_car : (ChainMap.comp φ S.sd).CarriedBy KP := fun n c => by
    change InSub (fun c' => ClassFaceLe P ⟨n, c'⟩ ⟨n, c⟩)
      ((φ.f n).toFun ((S.sd.f n).toFun (FreeAb.single c)))
    exact linMap_inSub (T := fun c' => ClassFaceLe P ⟨n, c'⟩ ⟨n, c⟩)
      (S := fun b' => ClassFaceLe P (S.carr n b') ⟨n, c⟩) (φ.f n)
      (fun b' hb' => inSub_mono (fun c' hc' => classFaceLe_trans P hc' hb') (hφ_car n b'))
      (S.sd_carried n c)
  rcases acyclic_carrier_unique CP.chain CP.chain KP (ChainMap.id CP.chain)
      (ChainMap.comp φ S.sd) hidP_aug hcompP_aug hidP_car hcompP_car with ⟨ht1, _⟩
  -- 3. Acyclic carrier KP' : CP'.chain → CP'.chain for id ≃ sd ∘ φ
  let KP' : AcyclicCarrier CP'.chain CP'.chain :=
    { carrier := fun n b' k d' => ClassFaceLe P (S.carr k d') (S.carr n b')
      acyclic := fun n b' => S.subdivCellAcyclic (S.carr n b').1 (S.carr n b').2
      monotone := fun n b' d' hd' k e' he' =>
        classFaceLe_trans P he' (S.carr_monotone n b' d' (CP'.d_face n b' d' hd')) }
  have hidP'_aug : (ChainMap.id CP'.chain).PreservesAug := fun _ => rfl
  have hcompP'_aug : (ChainMap.comp S.sd φ).PreservesAug := fun x => by
    change CP'.chain.aug.toFun ((S.sd.f 0).toFun ((φ.f 0).toFun x)) = CP'.chain.aug.toFun x
    rw [S.sd_aug, hφ_aug]
  have hidP'_car : (ChainMap.id CP'.chain).CarriedBy KP' := fun n b' =>
    inSub_single (classFaceLe_refl P (S.carr n b'))
  have hcompP'_car : (ChainMap.comp S.sd φ).CarriedBy KP' := fun n b' => by
    change InSub (fun d' => ClassFaceLe P (S.carr n d') (S.carr n b'))
      ((S.sd.f n).toFun ((φ.f n).toFun (FreeAb.single b')))
    exact linMap_inSub (T := fun d' => ClassFaceLe P (S.carr n d') (S.carr n b'))
      (S := fun c => ClassFaceLe P ⟨n, c⟩ (S.carr n b')) (S.sd.f n)
      (fun c hc => inSub_mono (fun d' hd' => classFaceLe_trans P hd' hc) (S.sd_carried n c))
      (hφ_car n b')
  rcases acyclic_carrier_unique CP'.chain CP'.chain KP' (ChainMap.id CP'.chain)
      (ChainMap.comp S.sd φ) hidP'_aug hcompP'_aug hidP'_car hcompP'_car with ⟨ht2, _⟩
  exact ⟨φ, hφ_aug, ⟨ht1⟩, ⟨ht2⟩, fun n => homotopy_equiv_induced_iso S.sd φ ht1 ht2 n⟩

/-! ## Section 4: Concrete Non-Degenerate Witness (Glued 2-Edge S¹ & 4-Edge Subdivision) -/

private abbrev wCell : Nat → Type
  | 0 => Fin 4
  | 1 => Fin 2
  | _ + 2 => Empty

private def wIso : {n : Nat} → wCell n → wCell n → Prop
  | 0, x, y => x.val % 2 = y.val % 2
  | 1, x, y => x = y
  | _ + 2, x, _ => Empty.elim x

private def wFaceLe : (Σ n : Nat, wCell n) → (Σ m : Nat, wCell m) → Prop
  | ⟨0, x⟩, ⟨0, y⟩ => x.val % 2 = y.val % 2
  | ⟨0, _⟩, ⟨1, _⟩ => True
  | ⟨1, x⟩, ⟨1, y⟩ => x = y
  | ⟨_ + 2, x⟩, _ => Empty.elim x
  | ⟨_, _⟩, ⟨_ + 2, y⟩ => Empty.elim y
  | ⟨1, _⟩, ⟨0, _⟩ => False

private noncomputable def wBdry : (n : Nat) → wCell (n + 1) → FreeAb (wCell n × Bool)
  | 0, e =>
    if e.val = 0 then
      FreeAb.add (FreeAb.single ((1 : Fin 4), false)) (FreeAb.single ((0 : Fin 4), true))
    else
      FreeAb.add (FreeAb.single ((2 : Fin 4), false)) (FreeAb.single ((3 : Fin 4), true))
  | _ + 1, x => Empty.elim x

private noncomputable def witnessP : Polycomplex where
  Cell := wCell
  Iso := wIso
  iso_refl := fun {n} x => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => exact Empty.elim x
  iso_symm := fun {n} {x y} h => by
    cases n with
    | zero => exact h.symm
    | succ m =>
      cases m with
      | zero => exact h.symm
      | succ _ => exact Empty.elim x
  iso_trans := fun {n} {x y z} h1 h2 => by
    cases n with
    | zero => exact h1.trans h2
    | succ m =>
      cases m with
      | zero => exact h1.trans h2
      | succ _ => exact Empty.elim x
  isoSign := fun _ _ _ => false
  isoSign_zero := fun _ _ _ => rfl
  isoSign_refl := fun _ => rfl
  isoSign_trans := fun _ _ => rfl
  FaceLe := wFaceLe
  face_refl := fun c => by
    rcases c with ⟨n, x⟩
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => exact Empty.elim x
  face_trans := fun {a b c} hab hbc => by
    rcases a with ⟨na, xa⟩; rcases b with ⟨nb, xb⟩; rcases c with ⟨nc, xc⟩
    cases na with
    | zero =>
      cases nb with
      | zero =>
        cases nc with
        | zero => exact hab.trans hbc
        | succ m => cases m with | zero => trivial | succ _ => exact Empty.elim xc
      | succ mb =>
        cases mb with
        | zero =>
          cases nc with
          | zero => exact False.elim hbc
          | succ mc => cases mc with | zero => trivial | succ _ => exact Empty.elim xc
        | succ _ => exact Empty.elim xb
    | succ ma =>
      cases ma with
      | zero =>
        cases nb with
        | zero => exact False.elim hab
        | succ mb =>
          cases mb with
          | zero =>
            cases nc with
            | zero => exact False.elim hbc
            | succ mc => cases mc with | zero => exact hab.trans hbc | succ _ => exact Empty.elim xc
          | succ _ => exact Empty.elim xb
      | succ _ => exact Empty.elim xa
  face_iso := fun {n m} {x x'} {y y'} hx hy hxy => by
    cases n with
    | zero =>
      cases m with
      | zero => exact hx.symm.trans (hxy.trans hy)
      | succ mm => cases mm with | zero => trivial | succ _ => exact Empty.elim y
    | succ mn =>
      cases mn with
      | zero =>
        cases m with
        | zero => exact False.elim hxy
        | succ mm => cases mm with | zero => exact hx.symm.trans (hxy.trans hy) | succ _ => exact Empty.elim y
      | succ _ => exact Empty.elim x
  bdry := wBdry
  bdry_face := fun n x y b _ => by
    cases n with
    | zero => trivial
    | succ _ => exact Empty.elim x
  bdry_iso := fun n x y h f _ _ s _ _ _ => by
    cases n with
    | zero =>
      have hxy : x = y := h
      subst hxy
      simp [Int.one_mul]
    | succ _ => exact Empty.elim x
  bdry_sq := fun _ x => Empty.elim x
  bdry_aug := fun x s hs hnd => by
    rw [foldl_zero_eq_listSumInt]
    have h01 : ((1 : Fin 4), false) ≠ ((0 : Fin 4), true) := by decide
    have h23 : ((2 : Fin 4), false) ≠ ((3 : Fin 4), true) := by decide
    by_cases hx : x.val = 0
    · have hEq : listSumInt s (fun p => (wBdry 0 x).1 p * (if p.2 then -1 else 1)) =
          listSumInt [((1 : Fin 4), false), ((0 : Fin 4), true)]
            (fun p => (wBdry 0 x).1 p * (if p.2 then -1 else 1)) := by
        apply listSumInt_nodup_eq s [((1 : Fin 4), false), ((0 : Fin 4), true)] _ hnd
          (List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h01 h,
            List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
        · intro p hp
          apply hs p
          intro h0; apply hp; simp [h0]
        · intro p hp
          have hnz : (wBdry 0 x).1 p ≠ 0 := fun h0 => hp (by simp [h0])
          simp only [wBdry, hx, ↓reduceIte] at hnz
          by_cases hp1 : p = ((1 : Fin 4), false)
          · subst hp1; exact List.mem_cons_self
          · by_cases hp2 : p = ((0 : Fin 4), true)
            · subst hp2; exact List.mem_cons_of_mem _ List.mem_cons_self
            · exfalso; apply hnz
              change (FreeAb.single ((1 : Fin 4), false)).1 p + (FreeAb.single ((0 : Fin 4), true)).1 p = 0
              rw [freeAb_single_ne hp1, freeAb_single_ne hp2]; rfl
      rw [hEq]
      simp only [listSumInt, wBdry, hx, ↓reduceIte]
      change ((FreeAb.single ((1 : Fin 4), false)).1 ((1 : Fin 4), false) +
          (FreeAb.single ((0 : Fin 4), true)).1 ((1 : Fin 4), false)) * 1 +
        (((FreeAb.single ((1 : Fin 4), false)).1 ((0 : Fin 4), true) +
          (FreeAb.single ((0 : Fin 4), true)).1 ((0 : Fin 4), true)) * (-1) + 0) = 0
      rw [freeAb_single_self, freeAb_single_self, freeAb_single_ne h01, freeAb_single_ne h01.symm]
      omega
    · have hEq : listSumInt s (fun p => (wBdry 0 x).1 p * (if p.2 then -1 else 1)) =
          listSumInt [((2 : Fin 4), false), ((3 : Fin 4), true)]
            (fun p => (wBdry 0 x).1 p * (if p.2 then -1 else 1)) := by
        apply listSumInt_nodup_eq s [((2 : Fin 4), false), ((3 : Fin 4), true)] _ hnd
          (List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h23 h,
            List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
        · intro p hp
          apply hs p
          intro h0; apply hp; simp [h0]
        · intro p hp
          have hnz : (wBdry 0 x).1 p ≠ 0 := fun h0 => hp (by simp [h0])
          simp only [wBdry, hx, ↓reduceIte] at hnz
          by_cases hp1 : p = ((2 : Fin 4), false)
          · subst hp1; exact List.mem_cons_self
          · by_cases hp2 : p = ((3 : Fin 4), true)
            · subst hp2; exact List.mem_cons_of_mem _ List.mem_cons_self
            · exfalso; apply hnz
              change (FreeAb.single ((2 : Fin 4), false)).1 p + (FreeAb.single ((3 : Fin 4), true)).1 p = 0
              rw [freeAb_single_ne hp1, freeAb_single_ne hp2]; rfl
      rw [hEq]
      simp only [listSumInt, wBdry, hx, ↓reduceIte]
      change ((FreeAb.single ((2 : Fin 4), false)).1 ((2 : Fin 4), false) +
          (FreeAb.single ((3 : Fin 4), true)).1 ((2 : Fin 4), false)) * 1 +
        (((FreeAb.single ((2 : Fin 4), false)).1 ((3 : Fin 4), true) +
          (FreeAb.single ((3 : Fin 4), true)).1 ((3 : Fin 4), true)) * (-1) + 0) = 0
      rw [freeAb_single_self, freeAb_single_self, freeAb_single_ne h23, freeAb_single_ne h23.symm]
      omega

-- Subdivided 4-edge circle P'
private abbrev wCell' : Nat → Type
  | 0 => Fin 4
  | 1 => Fin 4
  | _ + 2 => Empty

private def wIso' : {n : Nat} → wCell' n → wCell' n → Prop
  | 0, x, y => x = y
  | 1, x, y => x = y
  | _ + 2, x, _ => Empty.elim x

private def wFaceLe' : (Σ n : Nat, wCell' n) → (Σ m : Nat, wCell' m) → Prop
  | ⟨0, x⟩, ⟨0, y⟩ => x = y
  | ⟨0, v⟩, ⟨1, e⟩ =>
    (e.val = 0 ∧ (v.val = 0 ∨ v.val = 2)) ∨
    (e.val = 1 ∧ (v.val = 2 ∨ v.val = 1)) ∨
    (e.val = 2 ∧ (v.val = 1 ∨ v.val = 3)) ∨
    (e.val = 3 ∧ (v.val = 3 ∨ v.val = 0))
  | ⟨1, x⟩, ⟨1, y⟩ => x = y
  | ⟨_ + 2, x⟩, _ => Empty.elim x
  | ⟨_, _⟩, ⟨_ + 2, y⟩ => Empty.elim y
  | ⟨1, _⟩, ⟨0, _⟩ => False

private def edgeEndpoints' (e : Fin 4) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (2, 0)
  | 1 => (1, 2)
  | 2 => (3, 1)
  | _ => (0, 3)

private noncomputable def wBdry' : (n : Nat) → wCell' (n + 1) → FreeAb (wCell' n × Bool)
  | 0, e =>
    let ep := edgeEndpoints' e
    FreeAb.add (FreeAb.single (ep.1, false)) (FreeAb.single (ep.2, true))
  | _ + 1, x => Empty.elim x

private noncomputable def witnessP' : Polycomplex where
  Cell := wCell'
  Iso := wIso'
  iso_refl := fun {n} x => by
    cases n with
    | zero => rfl
    | succ m => cases m with | zero => rfl | succ _ => exact Empty.elim x
  iso_symm := fun {n} {x y} h => by
    cases n with
    | zero => exact h.symm
    | succ m => cases m with | zero => exact h.symm | succ _ => exact Empty.elim x
  iso_trans := fun {n} {x y z} h1 h2 => by
    cases n with
    | zero => exact h1.trans h2
    | succ m => cases m with | zero => exact h1.trans h2 | succ _ => exact Empty.elim x
  isoSign := fun _ _ _ => false
  isoSign_zero := fun _ _ _ => rfl
  isoSign_refl := fun _ => rfl
  isoSign_trans := fun _ _ => rfl
  FaceLe := wFaceLe'
  face_refl := fun c => by
    rcases c with ⟨n, x⟩
    cases n with
    | zero => rfl
    | succ m => cases m with | zero => rfl | succ _ => exact Empty.elim x
  face_trans := fun {a b c} hab hbc => by
    rcases a with ⟨na, xa⟩; rcases b with ⟨nb, xb⟩; rcases c with ⟨nc, xc⟩
    cases na with
    | zero =>
      cases nb with
      | zero =>
        have h1 : xa = xb := hab; subst h1; exact hbc
      | succ mb =>
        cases mb with
        | zero =>
          cases nc with
          | zero => exact False.elim hbc
          | succ mc =>
            cases mc with
            | zero => have h2 : xb = xc := hbc; subst h2; exact hab
            | succ _ => exact Empty.elim xc
        | succ _ => exact Empty.elim xb
    | succ ma =>
      cases ma with
      | zero =>
        cases nb with
        | zero => exact False.elim hab
        | succ mb =>
          cases mb with
          | zero =>
            cases nc with
            | zero => exact False.elim hbc
            | succ mc => cases mc with | zero => exact hab.trans hbc | succ _ => exact Empty.elim xc
          | succ _ => exact Empty.elim xb
      | succ _ => exact Empty.elim xa
  face_iso := fun {n m} {x x'} {y y'} hx hy hxy => by
    cases n with
    | zero =>
      cases m with
      | zero => exact hx.symm.trans (hxy.trans hy)
      | succ mm =>
        cases mm with
        | zero =>
          have h1 : x = x' := hx; have h2 : y = y' := hy
          subst h1; subst h2; exact hxy
        | succ _ => exact Empty.elim y
    | succ mn =>
      cases mn with
      | zero =>
        cases m with
        | zero => exact False.elim hxy
        | succ mm => cases mm with | zero => exact hx.symm.trans (hxy.trans hy) | succ _ => exact Empty.elim y
      | succ _ => exact Empty.elim x
  bdry := wBdry'
  bdry_face := fun n e v b hne => by
    cases n with
    | zero =>
      have hcase : (v, b) = ((edgeEndpoints' e).1, false) ∨ (v, b) = ((edgeEndpoints' e).2, true) := by
        by_contra hnot
        have h1 : (v, b) ≠ ((edgeEndpoints' e).1, false) := fun h => hnot (Or.inl h)
        have h2 : (v, b) ≠ ((edgeEndpoints' e).2, true) := fun h => hnot (Or.inr h)
        apply hne
        change (FreeAb.single ((edgeEndpoints' e).1, false)).1 (v, b) +
          (FreeAb.single ((edgeEndpoints' e).2, true)).1 (v, b) = 0
        rw [freeAb_single_ne h1, freeAb_single_ne h2]; rfl
      rcases e with ⟨ev, hev⟩
      match ev, hev with
      | 0, _ =>
        rcases hcase with h1 | h1 <;>
          (have hv := congrArg Prod.fst h1; simp [edgeEndpoints'] at hv; subst hv; simp [wFaceLe'])
      | 1, _ =>
        rcases hcase with h1 | h1 <;>
          (have hv := congrArg Prod.fst h1; simp [edgeEndpoints'] at hv; subst hv; simp [wFaceLe'])
      | 2, _ =>
        rcases hcase with h1 | h1 <;>
          (have hv := congrArg Prod.fst h1; simp [edgeEndpoints'] at hv; subst hv; simp [wFaceLe']; try decide)
      | 3, _ =>
        rcases hcase with h1 | h1 <;>
          (have hv := congrArg Prod.fst h1; simp [edgeEndpoints'] at hv; subst hv; simp [wFaceLe']; try decide)
    | succ _ => exact Empty.elim e
  bdry_iso := fun n x y h f _ _ s _ _ _ => by
    cases n with
    | zero =>
      have hxy : x = y := h
      subst hxy
      simp [Int.one_mul]
    | succ _ => exact Empty.elim x
  bdry_sq := fun _ x => Empty.elim x
  bdry_aug := fun e s hs hnd => by
    rw [foldl_zero_eq_listSumInt]
    let p1 : Fin 4 × Bool := ((edgeEndpoints' e).1, false)
    let p2 : Fin 4 × Bool := ((edgeEndpoints' e).2, true)
    have hne12 : p1 ≠ p2 := fun h => Bool.noConfusion (congrArg Prod.snd h)
    have hEq : listSumInt s (fun p => (wBdry' 0 e).1 p * (if p.2 then -1 else 1)) =
        listSumInt [p1, p2] (fun p => (wBdry' 0 e).1 p * (if p.2 then -1 else 1)) := by
      apply listSumInt_nodup_eq s [p1, p2] _ hnd
        (List.nodup_cons.mpr ⟨by simp [hne12], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
      · intro p hp; apply hs p; intro h0; apply hp; simp [h0]
      · intro p hp
        have hnz : (wBdry' 0 e).1 p ≠ 0 := fun h0 => hp (by simp [h0])
        by_cases hp1 : p = p1
        · subst hp1; exact List.mem_cons_self
        · by_cases hp2 : p = p2
          · subst hp2; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exfalso; apply hnz
            change (FreeAb.single p1).1 p + (FreeAb.single p2).1 p = 0
            rw [freeAb_single_ne hp1, freeAb_single_ne hp2]; rfl
    rw [hEq]
    simp only [listSumInt]
    change ((FreeAb.single p1).1 p1 + (FreeAb.single p2).1 p1) * 1 +
      (((FreeAb.single p1).1 p2 + (FreeAb.single p2).1 p2) * (-1) + 0) = 0
    rw [freeAb_single_self, freeAb_single_self, freeAb_single_ne hne12, freeAb_single_ne hne12.symm]
    omega

-- Helper to classify CellClass witnessP 0 and CellClass witnessP 1
private def wV0 : CellClass witnessP 0 := Quot.mk _ (0 : Fin 4)
private def wV1 : CellClass witnessP 0 := Quot.mk _ (1 : Fin 4)
private def wEa : CellClass witnessP 1 := Quot.mk _ (0 : Fin 2)
private def wEb : CellClass witnessP 1 := Quot.mk _ (1 : Fin 2)

private theorem wV0_ne_wV1 : wV0 ≠ wV1 := by
  intro h
  have hiso := poly_iso_of_quot_eq (P := witnessP) h
  change (0 : Fin 4).val % 2 = (1 : Fin 4).val % 2 at hiso
  omega

private theorem wEa_ne_wEb : wEa ≠ wEb := by
  intro h
  have hiso := poly_iso_of_quot_eq (P := witnessP) h
  change (0 : Fin 2) = (1 : Fin 2) at hiso
  exact absurd hiso (by decide)

private theorem wCellClass0_cases (c : CellClass witnessP 0) : c = wV0 ∨ c = wV1 := by
  induction c using Quot.ind with
  | _ x =>
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | 2, _ => exact Or.inl (Quot.sound (rfl : (2 : Fin 4).val % 2 = (0 : Fin 4).val % 2))
    | 3, _ => exact Or.inr (Quot.sound (rfl : (3 : Fin 4).val % 2 = (1 : Fin 4).val % 2))

private theorem wCellClass1_cases (c : CellClass witnessP 1) : c = wEa ∨ c = wEb := by
  induction c using Quot.ind with
  | _ x =>
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl

private theorem wCellClass_ge2_empty (n : Nat) (c : CellClass witnessP (n + 2)) : False := by
  induction c using Quot.ind with
  | _ x => exact Empty.elim x

private theorem wCellClass'_ge2_empty (n : Nat) (c : CellClass witnessP' (n + 2)) : False := by
  induction c using Quot.ind with
  | _ x => exact Empty.elim x

private def wV' (i : Fin 4) : CellClass witnessP' 0 := Quot.mk _ i
private def wE' (i : Fin 4) : CellClass witnessP' 1 := Quot.mk _ i

private theorem wV'_inj {i j : Fin 4} (h : wV' i = wV' j) : i = j :=
  poly_iso_of_quot_eq (P := witnessP') h

private theorem wE'_inj {i j : Fin 4} (h : wE' i = wE' j) : i = j :=
  poly_iso_of_quot_eq (P := witnessP') h

private theorem wCellClass'0_cases (c : CellClass witnessP' 0) :
    c = wV' 0 ∨ c = wV' 1 ∨ c = wV' 2 ∨ c = wV' 3 := by
  induction c using Quot.ind with
  | _ x =>
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem wCellClass'1_cases (c : CellClass witnessP' 1) :
    c = wE' 0 ∨ c = wE' 1 ∨ c = wE' 2 ∨ c = wE' 3 := by
  induction c using Quot.ind with
  | _ x =>
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem witnessP_d_wEa :
    ((buildPolyChainComplex witnessP).chain.d 0).toFun (FreeAb.single wEa) =
    FreeAb.sub (FreeAb.single wV1) (FreeAb.single wV0) := by
  have hcompat := (buildPolyChainComplex witnessP).d_compat 0 (0 : Fin 2)
  have hL : (buildPolyChainComplex witnessP).quotToChain 1
      (Quot.mk _ (FreeAb.single ((0 : Fin 2), false))) = FreeAb.single wEa := by
    change (rawToChain witnessP 1).toFun (FreeAb.single ((0 : Fin 2), false)) = FreeAb.single wEa
    unfold rawToChain
    rw [freeAbLift_single]
    unfold orientToChain signToRep
    change freeAbSmul 1 (FreeAb.single wEa) = FreeAb.single wEa
    exact freeAb_one_smul _
  rw [hL] at hcompat
  rw [hcompat]
  change (rawToChain witnessP 0).toFun
    (FreeAb.add (FreeAb.single ((1 : Fin 4), false)) (FreeAb.single ((0 : Fin 4), true))) =
    FreeAb.sub (FreeAb.single wV1) (FreeAb.single wV0)
  rw [(rawToChain witnessP 0).map_add]
  unfold rawToChain
  rw [freeAbLift_single, freeAbLift_single]
  unfold orientToChain signToRep
  change FreeAb.add (freeAbSmul 1 (FreeAb.single wV1)) (freeAbSmul (-1) (FreeAb.single wV0)) =
    FreeAb.sub (FreeAb.single wV1) (FreeAb.single wV0)
  rw [freeAb_one_smul, freeAb_neg_one_smul]; rfl

private theorem witnessP_d_wEb :
    ((buildPolyChainComplex witnessP).chain.d 0).toFun (FreeAb.single wEb) =
    FreeAb.sub (FreeAb.single wV0) (FreeAb.single wV1) := by
  have hcompat := (buildPolyChainComplex witnessP).d_compat 0 (1 : Fin 2)
  have hL : (buildPolyChainComplex witnessP).quotToChain 1
      (Quot.mk _ (FreeAb.single ((1 : Fin 2), false))) = FreeAb.single wEb := by
    change (rawToChain witnessP 1).toFun (FreeAb.single ((1 : Fin 2), false)) = FreeAb.single wEb
    unfold rawToChain
    rw [freeAbLift_single]
    unfold orientToChain signToRep
    change freeAbSmul 1 (FreeAb.single wEb) = FreeAb.single wEb
    exact freeAb_one_smul _
  rw [hL] at hcompat
  rw [hcompat]
  change (rawToChain witnessP 0).toFun
    (FreeAb.add (FreeAb.single ((2 : Fin 4), false)) (FreeAb.single ((3 : Fin 4), true))) =
    FreeAb.sub (FreeAb.single wV0) (FreeAb.single wV1)
  rw [(rawToChain witnessP 0).map_add]
  unfold rawToChain
  rw [freeAbLift_single, freeAbLift_single]
  unfold orientToChain signToRep
  have h20 : Quot.mk (@Polycomplex.Iso witnessP 0) ((2 : Fin 4) : witnessP.Cell 0) = wV0 :=
    Quot.sound (rfl : (2 : Fin 4).val % 2 = (0 : Fin 4).val % 2)
  have h31 : Quot.mk (@Polycomplex.Iso witnessP 0) ((3 : Fin 4) : witnessP.Cell 0) = wV1 :=
    Quot.sound (rfl : (3 : Fin 4).val % 2 = (1 : Fin 4).val % 2)
  change FreeAb.add (freeAbSmul 1 (FreeAb.single (Quot.mk (@Polycomplex.Iso witnessP 0) ((2 : Fin 4) : witnessP.Cell 0))))
      (freeAbSmul (-1) (FreeAb.single (Quot.mk (@Polycomplex.Iso witnessP 0) ((3 : Fin 4) : witnessP.Cell 0)))) =
    FreeAb.sub (FreeAb.single wV0) (FreeAb.single wV1)
  rw [h20, h31, freeAb_one_smul, freeAb_neg_one_smul]; rfl

private theorem witnessP'_d_wE' (e : Fin 4) :
    ((buildPolyChainComplex witnessP').chain.d 0).toFun (FreeAb.single (wE' e)) =
    FreeAb.sub (FreeAb.single (wV' (edgeEndpoints' e).1))
      (FreeAb.single (wV' (edgeEndpoints' e).2)) := by
  have hcompat := (buildPolyChainComplex witnessP').d_compat 0 e
  have hL : (buildPolyChainComplex witnessP').quotToChain 1
      (Quot.mk _ (FreeAb.single (e, false))) = FreeAb.single (wE' e) := by
    change (rawToChain witnessP' 1).toFun (FreeAb.single (e, false)) = FreeAb.single (wE' e)
    unfold rawToChain
    rw [freeAbLift_single]
    unfold orientToChain signToRep
    change freeAbSmul 1 (FreeAb.single (wE' e)) = FreeAb.single (wE' e)
    exact freeAb_one_smul _
  rw [hL] at hcompat
  rw [hcompat]
  change (rawToChain witnessP' 0).toFun
    (FreeAb.add (FreeAb.single ((edgeEndpoints' e).1, false))
      (FreeAb.single ((edgeEndpoints' e).2, true))) = _
  rw [(rawToChain witnessP' 0).map_add]
  unfold rawToChain
  rw [freeAbLift_single, freeAbLift_single]
  unfold orientToChain signToRep
  change FreeAb.add (freeAbSmul 1 (FreeAb.single (wV' (edgeEndpoints' e).1)))
      (freeAbSmul (-1) (FreeAb.single (wV' (edgeEndpoints' e).2))) = _
  rw [freeAb_one_smul, freeAb_neg_one_smul]; rfl

private def wCarr : (n : Nat) → CellClass witnessP' n → Σ m : Nat, CellClass witnessP m
  | 0, c =>
    Quot.lift (fun v : Fin 4 =>
      match v.val with
      | 0 => ⟨0, wV0⟩
      | 1 => ⟨0, wV1⟩
      | 2 => ⟨1, wEa⟩
      | _ => ⟨1, wEb⟩) (fun _ _ h => by subst h; rfl) c
  | 1, c =>
    Quot.lift (fun e : Fin 4 =>
      if e.val < 2 then ⟨1, wEa⟩ else ⟨1, wEb⟩) (fun _ _ h => by subst h; rfl) c
  | _ + 2, c => False.elim (wCellClass'_ge2_empty _ c)

private noncomputable def wSdMap :
    ChainMap (buildPolyChainComplex witnessP).chain (buildPolyChainComplex witnessP').chain where
  f n :=
    match n with
    | 0 => freeAbLift (fun c =>
        @ite _ (c = wV0) (Classical.propDecidable _) (FreeAb.single (wV' 0)) (FreeAb.single (wV' 1)))
    | 1 => freeAbLift (fun c =>
        @ite _ (c = wEa) (Classical.propDecidable _)
          (FreeAb.add (FreeAb.single (wE' 0)) (FreeAb.single (wE' 1)))
          (FreeAb.add (FreeAb.single (wE' 2)) (FreeAb.single (wE' 3))))
    | _ + 2 => freeAbLift (fun c => False.elim (wCellClass_ge2_empty _ c))
  comm n x := by
    cases n with
    | zero =>
      dsimp only
      let f0 : LinMap (CellClass witnessP 0) (CellClass witnessP' 0) :=
        freeAbLift (fun c =>
          @ite _ (c = wV0) (Classical.propDecidable _) (FreeAb.single (wV' 0)) (FreeAb.single (wV' 1)))
      let f1 : LinMap (CellClass witnessP 1) (CellClass witnessP' 1) :=
        freeAbLift (fun c =>
          @ite _ (c = wEa) (Classical.propDecidable _)
            (FreeAb.add (FreeAb.single (wE' 0)) (FreeAb.single (wE' 1)))
            (FreeAb.add (FreeAb.single (wE' 2)) (FreeAb.single (wE' 3))))
      change (LinMap.comp ((buildPolyChainComplex witnessP').chain.d 0) f1).toFun x =
        (LinMap.comp f0 ((buildPolyChainComplex witnessP).chain.d 0)).toFun x
      apply linMap_ext_single
      intro c
      rcases wCellClass1_cases c with rfl | rfl
      · change ((buildPolyChainComplex witnessP').chain.d 0).toFun
            ((freeAbLift _).toFun (FreeAb.single wEa)) =
          (freeAbLift _).toFun (((buildPolyChainComplex witnessP).chain.d 0).toFun (FreeAb.single wEa))
        rw [freeAbLift_single, witnessP_d_wEa, linMap_sub, freeAbLift_single, freeAbLift_single]
        simp only [↓reduceIte, wV0_ne_wV1.symm]
        rw [((buildPolyChainComplex witnessP').chain.d 0).map_add, witnessP'_d_wE' 0, witnessP'_d_wE' 1]
        apply freeAb_ext; intro v
        change ((FreeAb.single (wV' 2)).1 v + -(FreeAb.single (wV' 0)).1 v) +
          ((FreeAb.single (wV' 1)).1 v + -(FreeAb.single (wV' 2)).1 v) =
          (FreeAb.single (wV' 1)).1 v + -(FreeAb.single (wV' 0)).1 v
        omega
      · change ((buildPolyChainComplex witnessP').chain.d 0).toFun
            ((freeAbLift _).toFun (FreeAb.single wEb)) =
          (freeAbLift _).toFun (((buildPolyChainComplex witnessP).chain.d 0).toFun (FreeAb.single wEb))
        rw [freeAbLift_single, witnessP_d_wEb, linMap_sub, freeAbLift_single, freeAbLift_single]
        simp only [wEa_ne_wEb.symm, ↓reduceIte, wV0_ne_wV1.symm]
        rw [((buildPolyChainComplex witnessP').chain.d 0).map_add, witnessP'_d_wE' 2, witnessP'_d_wE' 3]
        apply freeAb_ext; intro v
        change ((FreeAb.single (wV' 3)).1 v + -(FreeAb.single (wV' 1)).1 v) +
          ((FreeAb.single (wV' 0)).1 v + -(FreeAb.single (wV' 3)).1 v) =
          (FreeAb.single (wV' 0)).1 v + -(FreeAb.single (wV' 1)).1 v
        omega
    | succ m =>
      have hx0 : x = FreeAb.zero := freeAb_ext fun c => False.elim (wCellClass_ge2_empty m c)
      subst hx0
      rw [LinMap.map_zero, LinMap.map_zero, LinMap.map_zero, LinMap.map_zero]

private theorem witnessP_aug_eval (z : FreeAb (CellClass witnessP 0)) :
    (buildPolyChainComplex witnessP).chain.aug.toFun z = z.1 wV0 + z.1 wV1 := by
  change (freeAbLiftInt (fun _ => 1)).toFun z = z.1 wV0 + z.1 wV1
  rw [freeAbLiftInt_eq_sum _ z [wV0, wV1]
    (List.nodup_cons.mpr ⟨by simp [wV0_ne_wV1], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
    (fun c _ => by rcases wCellClass0_cases c with rfl | rfl <;> simp)]
  simp only [listSumInt, Int.mul_one, Int.add_zero]

private theorem witnessP'_aug_eval (z : FreeAb (CellClass witnessP' 0)) :
    (buildPolyChainComplex witnessP').chain.aug.toFun z =
    z.1 (wV' 0) + z.1 (wV' 1) + z.1 (wV' 2) + z.1 (wV' 3) := by
  change (freeAbLiftInt (fun _ => 1)).toFun z = _
  have hnd : ([wV' 0, wV' 1, wV' 2, wV' 3] : List (CellClass witnessP' 0)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact absurd (wV'_inj h) (by decide)
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact absurd (wV'_inj h) (by decide)
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact absurd (wV'_inj h) (by decide)
  rw [freeAbLiftInt_eq_sum _ z [wV' 0, wV' 1, wV' 2, wV' 3] hnd
    (fun c _ => by rcases wCellClass'0_cases c with rfl | rfl | rfl | rfl <;> simp)]
  simp only [listSumInt, Int.mul_one, Int.add_zero]
  omega

private noncomputable def witnessSubdivision :
    Subdivision witnessP witnessP'
      (buildPolyChainComplex witnessP) (buildPolyChainComplex witnessP') where
  carr := wCarr
  carr_monotone := fun n c' d' hle => by
    cases n with
    | zero =>
      rcases hle with ⟨v, e, hv, he, hfe⟩
      dsimp only at hv he hfe
      rw [← hv, ← he]
      rcases e with ⟨ev, hev⟩; rcases v with ⟨vv, hvv⟩
      match ev, hev, vv, hvv with
      | 0, _, 0, _ => exact ⟨(0 : Fin 4), (0 : Fin 2), rfl, rfl, trivial⟩
      | 0, _, 2, _ => exact ⟨(0 : Fin 2), (0 : Fin 2), rfl, rfl, rfl⟩
      | 1, _, 2, _ => exact ⟨(0 : Fin 2), (0 : Fin 2), rfl, rfl, rfl⟩
      | 1, _, 1, _ => exact ⟨(1 : Fin 4), (0 : Fin 2), rfl, rfl, trivial⟩
      | 2, _, 1, _ => exact ⟨(1 : Fin 4), (1 : Fin 2), rfl, rfl, trivial⟩
      | 2, _, 3, _ => exact ⟨(1 : Fin 2), (1 : Fin 2), rfl, rfl, rfl⟩
      | 3, _, 3, _ => exact ⟨(1 : Fin 2), (1 : Fin 2), rfl, rfl, rfl⟩
      | 3, _, 0, _ => exact ⟨(0 : Fin 4), (1 : Fin 2), rfl, rfl, trivial⟩
      | 0, _, 1, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 2, _ | 3, _, 1, _ | 3, _, 2, _ =>
        simp [witnessP', wFaceLe'] at hfe; try omega
    | succ m => exact False.elim (wCellClass'_ge2_empty m c')
  closedCellAcyclic := fun m c => by
    cases m with
    | zero =>
      refine ⟨⟨FreeAb.single c, inSub_single (classFaceLe_refl witnessP ⟨0, c⟩),
          (buildPolyChainComplex witnessP).chain.aug_single c⟩, ?_, ?_⟩
      · intro z hz haug
        refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
        rw [((buildPolyChainComplex witnessP).chain.d 0).map_zero]
        rw [witnessP_aug_eval] at haug
        apply freeAb_ext; intro v
        rcases wCellClass0_cases c with rfl | rfl
        · have hv1 : z.1 wV1 = 0 := by
            by_contra hne
            rcases hz wV1 hne with ⟨x, y, hx, hy, hxy⟩
            have h1 := poly_iso_of_quot_eq (P := witnessP) hx
            have h2 := poly_iso_of_quot_eq (P := witnessP) hy
            change x.val % 2 = (1 : Fin 4).val % 2 at h1
            change y.val % 2 = (0 : Fin 4).val % 2 at h2
            change x.val % 2 = y.val % 2 at hxy
            omega
          rcases wCellClass0_cases v with rfl | rfl <;> (change 0 = z.1 _; omega)
        · have hv0 : z.1 wV0 = 0 := by
            by_contra hne
            rcases hz wV0 hne with ⟨x, y, hx, hy, hxy⟩
            have h1 := poly_iso_of_quot_eq (P := witnessP) hx
            have h2 := poly_iso_of_quot_eq (P := witnessP) hy
            change x.val % 2 = (0 : Fin 4).val % 2 at h1
            change y.val % 2 = (1 : Fin 4).val % 2 at h2
            change x.val % 2 = y.val % 2 at hxy
            omega
          rcases wCellClass0_cases v with rfl | rfl <;> (change 0 = z.1 _; omega)
      · intro n z hz _
        cases n with
        | zero =>
          refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
          rw [((buildPolyChainComplex witnessP).chain.d 1).map_zero]
          apply freeAb_ext; intro e
          by_contra hne
          rcases hz e (fun h0 => hne h0.symm) with ⟨_, _, _, _, hfe⟩
          exact False.elim hfe
        | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass_ge2_empty k d)⟩
    | succ m' =>
      cases m' with
      | zero =>
        refine ⟨⟨FreeAb.single wV0, inSub_single ⟨(0 : Fin 4), cellRep witnessP 1 c, rfl, cellRep_mk _ _ _, trivial⟩,
            (buildPolyChainComplex witnessP).chain.aug_single wV0⟩, ?_, ?_⟩
        · intro z _ haug
          rw [witnessP_aug_eval] at haug
          rcases wCellClass1_cases c with rfl | rfl
          · refine ⟨freeAbSmul (z.1 wV1) (FreeAb.single wEa),
              inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEa⟩)), ?_⟩
            rw [linMap_smul, witnessP_d_wEa]
            apply freeAb_ext; intro v
            rcases wCellClass0_cases v with rfl | rfl
            · change z.1 wV1 * ((FreeAb.single wV1).1 wV0 + -(FreeAb.single wV0).1 wV0) = z.1 wV0
              rw [freeAb_single_self, freeAb_single_ne wV0_ne_wV1]; omega
            · change z.1 wV1 * ((FreeAb.single wV1).1 wV1 + -(FreeAb.single wV0).1 wV1) = z.1 wV1
              rw [freeAb_single_self, freeAb_single_ne wV0_ne_wV1.symm]; omega
          · refine ⟨freeAbSmul (z.1 wV0) (FreeAb.single wEb),
              inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEb⟩)), ?_⟩
            rw [linMap_smul, witnessP_d_wEb]
            apply freeAb_ext; intro v
            rcases wCellClass0_cases v with rfl | rfl
            · change z.1 wV0 * ((FreeAb.single wV0).1 wV0 + -(FreeAb.single wV1).1 wV0) = z.1 wV0
              rw [freeAb_single_self, freeAb_single_ne wV0_ne_wV1]; omega
            · change z.1 wV0 * ((FreeAb.single wV0).1 wV1 + -(FreeAb.single wV1).1 wV1) = z.1 wV1
              rw [freeAb_single_self, freeAb_single_ne wV0_ne_wV1.symm]; omega
        · intro n z hz hdz
          cases n with
          | zero =>
            refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
            rw [((buildPolyChainComplex witnessP).chain.d 1).map_zero]
            have hzeq : z = FreeAb.add (freeAbSmul (z.1 wEa) (FreeAb.single wEa))
                (freeAbSmul (z.1 wEb) (FreeAb.single wEb)) := by
              apply freeAb_ext; intro e
              rcases wCellClass1_cases e with rfl | rfl
              · change z.1 wEa = z.1 wEa * (FreeAb.single wEa).1 wEa + z.1 wEb * (FreeAb.single wEb).1 wEa
                rw [freeAb_single_self, freeAb_single_ne wEa_ne_wEb]; omega
              · change z.1 wEb = z.1 wEa * (FreeAb.single wEa).1 wEb + z.1 wEb * (FreeAb.single wEb).1 wEb
                rw [freeAb_single_self, freeAb_single_ne wEa_ne_wEb.symm]; omega
            rw [hzeq, ((buildPolyChainComplex witnessP).chain.d 0).map_add,
              linMap_smul, linMap_smul, witnessP_d_wEa, witnessP_d_wEb] at hdz
            have hval := congrArg (fun f => f.1 wV1) hdz
            change z.1 wEa * ((FreeAb.single wV1).1 wV1 + -(FreeAb.single wV0).1 wV1) +
              z.1 wEb * ((FreeAb.single wV0).1 wV1 + -(FreeAb.single wV1).1 wV1) = 0 at hval
            rw [freeAb_single_self, freeAb_single_ne wV0_ne_wV1.symm] at hval
            rcases wCellClass1_cases c with rfl | rfl
            · have heb : z.1 wEb = 0 := by
                by_contra hne
                rcases hz wEb hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (1 : Fin 2) at h1; change y = (0 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              apply freeAb_ext; intro e
              rcases wCellClass1_cases e with rfl | rfl <;> (change 0 = z.1 _; omega)
            · have hea : z.1 wEa = 0 := by
                by_contra hne
                rcases hz wEa hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (0 : Fin 2) at h1; change y = (1 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              apply freeAb_ext; intro e
              rcases wCellClass1_cases e with rfl | rfl <;> (change 0 = z.1 _; omega)
          | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass_ge2_empty k d)⟩
      | succ k => exact False.elim (wCellClass_ge2_empty k c)
  subdivCellAcyclic := fun m c => by
    cases m with
    | zero =>
      rcases wCellClass0_cases c with rfl | rfl
      · refine ⟨⟨FreeAb.single (wV' 0), inSub_single (classFaceLe_refl witnessP ⟨0, wV0⟩),
            (buildPolyChainComplex witnessP').chain.aug_single (wV' 0)⟩, ?_, ?_⟩
        · intro z hz haug
          refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
          rw [((buildPolyChainComplex witnessP').chain.d 0).map_zero]
          rw [witnessP'_aug_eval] at haug
          have h1 : z.1 (wV' 1) = 0 := by
            by_contra hne
            rcases hz (wV' 1) hne with ⟨x, y, hx, hy, hxy⟩
            have h1 := poly_iso_of_quot_eq (P := witnessP) hx
            have h2 := poly_iso_of_quot_eq (P := witnessP) hy
            change x.val % 2 = (1 : Fin 4).val % 2 at h1
            change y.val % 2 = (0 : Fin 4).val % 2 at h2
            change x.val % 2 = y.val % 2 at hxy; omega
          have h2 : z.1 (wV' 2) = 0 := by
            by_contra hne; rcases hz (wV' 2) hne with ⟨_, _, _, _, hfe⟩; exact False.elim hfe
          have h3 : z.1 (wV' 3) = 0 := by
            by_contra hne; rcases hz (wV' 3) hne with ⟨_, _, _, _, hfe⟩; exact False.elim hfe
          apply freeAb_ext; intro v
          rcases wCellClass'0_cases v with rfl | rfl | rfl | rfl <;> (change 0 = z.1 _; omega)
        · intro n z hz _
          cases n with
          | zero =>
            refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
            rw [((buildPolyChainComplex witnessP').chain.d 1).map_zero]
            apply freeAb_ext; intro e
            by_contra hne
            rcases hz e (fun h0 => hne h0.symm) with ⟨_, _, _, _, hfe⟩
            rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl <;> exact False.elim hfe
          | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass'_ge2_empty k d)⟩
      · refine ⟨⟨FreeAb.single (wV' 1), inSub_single (classFaceLe_refl witnessP ⟨0, wV1⟩),
            (buildPolyChainComplex witnessP').chain.aug_single (wV' 1)⟩, ?_, ?_⟩
        · intro z hz haug
          refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
          rw [((buildPolyChainComplex witnessP').chain.d 0).map_zero]
          rw [witnessP'_aug_eval] at haug
          have h0 : z.1 (wV' 0) = 0 := by
            by_contra hne
            rcases hz (wV' 0) hne with ⟨x, y, hx, hy, hxy⟩
            have h1 := poly_iso_of_quot_eq (P := witnessP) hx
            have h2 := poly_iso_of_quot_eq (P := witnessP) hy
            change x.val % 2 = (0 : Fin 4).val % 2 at h1
            change y.val % 2 = (1 : Fin 4).val % 2 at h2
            change x.val % 2 = y.val % 2 at hxy; omega
          have h2 : z.1 (wV' 2) = 0 := by
            by_contra hne; rcases hz (wV' 2) hne with ⟨_, _, _, _, hfe⟩; exact False.elim hfe
          have h3 : z.1 (wV' 3) = 0 := by
            by_contra hne; rcases hz (wV' 3) hne with ⟨_, _, _, _, hfe⟩; exact False.elim hfe
          apply freeAb_ext; intro v
          rcases wCellClass'0_cases v with rfl | rfl | rfl | rfl <;> (change 0 = z.1 _; omega)
        · intro n z hz _
          cases n with
          | zero =>
            refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
            rw [((buildPolyChainComplex witnessP').chain.d 1).map_zero]
            apply freeAb_ext; intro e
            by_contra hne
            rcases hz e (fun h0 => hne h0.symm) with ⟨_, _, _, _, hfe⟩
            rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl <;> exact False.elim hfe
          | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass'_ge2_empty k d)⟩
    | succ m' =>
      cases m' with
      | zero =>
        rcases wCellClass1_cases c with rfl | rfl
        · refine ⟨⟨FreeAb.single (wV' 0), inSub_single ⟨(0 : Fin 4), (0 : Fin 2), rfl, rfl, trivial⟩,
              (buildPolyChainComplex witnessP').chain.aug_single (wV' 0)⟩, ?_, ?_⟩
          · intro z hz haug
            rw [witnessP'_aug_eval] at haug
            have hv3 : z.1 (wV' 3) = 0 := by
              by_contra hne
              rcases hz (wV' 3) hne with ⟨x, y, hx, hy, hxy⟩
              have h1 := poly_iso_of_quot_eq (P := witnessP) hx
              have h2 := poly_iso_of_quot_eq (P := witnessP) hy
              change x = (1 : Fin 2) at h1; change y = (0 : Fin 2) at h2; change x = y at hxy
              subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
            let y := FreeAb.add (freeAbSmul (-z.1 (wV' 0)) (FreeAb.single (wE' 0)))
              (freeAbSmul (z.1 (wV' 1)) (FreeAb.single (wE' 1)))
            refine ⟨y, inSub_add (inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEa⟩)))
                (inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEa⟩))), ?_⟩
            dsimp only [y]
            rw [((buildPolyChainComplex witnessP').chain.d 0).map_add,
              linMap_smul, linMap_smul, witnessP'_d_wE' 0, witnessP'_d_wE' 1]
            apply freeAb_ext; intro v
            have hne01 : wV' 0 ≠ wV' 1 := fun h => absurd (wV'_inj h) (by decide)
            have hne02 : wV' 0 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
            have hne03 : wV' 0 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            have hne12 : wV' 1 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
            have hne13 : wV' 1 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            have hne23 : wV' 2 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            rcases wCellClass'0_cases v with rfl | rfl | rfl | rfl
            · change (-z.1 (wV' 0)) * ((FreeAb.single (wV' 2)).1 (wV' 0) + -(FreeAb.single (wV' 0)).1 (wV' 0)) +
                z.1 (wV' 1) * ((FreeAb.single (wV' 1)).1 (wV' 0) + -(FreeAb.single (wV' 2)).1 (wV' 0)) = z.1 (wV' 0)
              rw [freeAb_single_self, freeAb_single_ne hne02, freeAb_single_ne hne01]; omega
            · change (-z.1 (wV' 0)) * ((FreeAb.single (wV' 2)).1 (wV' 1) + -(FreeAb.single (wV' 0)).1 (wV' 1)) +
                z.1 (wV' 1) * ((FreeAb.single (wV' 1)).1 (wV' 1) + -(FreeAb.single (wV' 2)).1 (wV' 1)) = z.1 (wV' 1)
              rw [freeAb_single_self, freeAb_single_ne hne12, freeAb_single_ne hne01.symm]; omega
            · change (-z.1 (wV' 0)) * ((FreeAb.single (wV' 2)).1 (wV' 2) + -(FreeAb.single (wV' 0)).1 (wV' 2)) +
                z.1 (wV' 1) * ((FreeAb.single (wV' 1)).1 (wV' 2) + -(FreeAb.single (wV' 2)).1 (wV' 2)) = z.1 (wV' 2)
              rw [freeAb_single_self, freeAb_single_ne hne02.symm, freeAb_single_ne hne12.symm]; omega
            · change (-z.1 (wV' 0)) * ((FreeAb.single (wV' 2)).1 (wV' 3) + -(FreeAb.single (wV' 0)).1 (wV' 3)) +
                z.1 (wV' 1) * ((FreeAb.single (wV' 1)).1 (wV' 3) + -(FreeAb.single (wV' 2)).1 (wV' 3)) = z.1 (wV' 3)
              rw [freeAb_single_ne hne23.symm, freeAb_single_ne hne03.symm, freeAb_single_ne hne13.symm]; omega
          · intro n z hz hdz
            cases n with
            | zero =>
              refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
              rw [((buildPolyChainComplex witnessP').chain.d 1).map_zero]
              have he2 : z.1 (wE' 2) = 0 := by
                by_contra hne
                rcases hz (wE' 2) hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (1 : Fin 2) at h1; change y = (0 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              have he3 : z.1 (wE' 3) = 0 := by
                by_contra hne
                rcases hz (wE' 3) hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (1 : Fin 2) at h1; change y = (0 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              have hzeq : z = FreeAb.add (freeAbSmul (z.1 (wE' 0)) (FreeAb.single (wE' 0)))
                  (freeAbSmul (z.1 (wE' 1)) (FreeAb.single (wE' 1))) := by
                apply freeAb_ext; intro e
                have hne01 : wE' 0 ≠ wE' 1 := fun h => absurd (wE'_inj h) (by decide)
                have hne02 : wE' 0 ≠ wE' 2 := fun h => absurd (wE'_inj h) (by decide)
                have hne03 : wE' 0 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
                have hne12 : wE' 1 ≠ wE' 2 := fun h => absurd (wE'_inj h) (by decide)
                have hne13 : wE' 1 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
                rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl
                · change z.1 (wE' 0) = z.1 (wE' 0) * (FreeAb.single (wE' 0)).1 (wE' 0) +
                    z.1 (wE' 1) * (FreeAb.single (wE' 1)).1 (wE' 0)
                  rw [freeAb_single_self, freeAb_single_ne hne01]; omega
                · change z.1 (wE' 1) = z.1 (wE' 0) * (FreeAb.single (wE' 0)).1 (wE' 1) +
                    z.1 (wE' 1) * (FreeAb.single (wE' 1)).1 (wE' 1)
                  rw [freeAb_single_self, freeAb_single_ne hne01.symm]; omega
                · change z.1 (wE' 2) = z.1 (wE' 0) * (FreeAb.single (wE' 0)).1 (wE' 2) +
                    z.1 (wE' 1) * (FreeAb.single (wE' 1)).1 (wE' 2)
                  rw [freeAb_single_ne hne02.symm, freeAb_single_ne hne12.symm]; omega
                · change z.1 (wE' 3) = z.1 (wE' 0) * (FreeAb.single (wE' 0)).1 (wE' 3) +
                    z.1 (wE' 1) * (FreeAb.single (wE' 1)).1 (wE' 3)
                  rw [freeAb_single_ne hne03.symm, freeAb_single_ne hne13.symm]; omega
              rw [hzeq, ((buildPolyChainComplex witnessP').chain.d 0).map_add,
                linMap_smul, linMap_smul, witnessP'_d_wE' 0, witnessP'_d_wE' 1] at hdz
              have hne01 : wV' 0 ≠ wV' 1 := fun h => absurd (wV'_inj h) (by decide)
              have hne02 : wV' 0 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
              have hne12 : wV' 1 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
              have hv0 := congrArg (fun f => f.1 (wV' 0)) hdz
              change z.1 (wE' 0) * ((FreeAb.single (wV' 2)).1 (wV' 0) + -(FreeAb.single (wV' 0)).1 (wV' 0)) +
                z.1 (wE' 1) * ((FreeAb.single (wV' 1)).1 (wV' 0) + -(FreeAb.single (wV' 2)).1 (wV' 0)) = 0 at hv0
              rw [freeAb_single_self, freeAb_single_ne hne02, freeAb_single_ne hne01] at hv0
              have hv1 := congrArg (fun f => f.1 (wV' 1)) hdz
              change z.1 (wE' 0) * ((FreeAb.single (wV' 2)).1 (wV' 1) + -(FreeAb.single (wV' 0)).1 (wV' 1)) +
                z.1 (wE' 1) * ((FreeAb.single (wV' 1)).1 (wV' 1) + -(FreeAb.single (wV' 2)).1 (wV' 1)) = 0 at hv1
              rw [freeAb_single_self, freeAb_single_ne hne12, freeAb_single_ne hne01.symm] at hv1
              apply freeAb_ext; intro e
              rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl <;> (change 0 = z.1 _; omega)
            | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass'_ge2_empty k d)⟩
        · refine ⟨⟨FreeAb.single (wV' 1), inSub_single ⟨(1 : Fin 4), (1 : Fin 2), rfl, rfl, trivial⟩,
              (buildPolyChainComplex witnessP').chain.aug_single (wV' 1)⟩, ?_, ?_⟩
          · intro z hz haug
            rw [witnessP'_aug_eval] at haug
            have hv2 : z.1 (wV' 2) = 0 := by
              by_contra hne
              rcases hz (wV' 2) hne with ⟨x, y, hx, hy, hxy⟩
              have h1 := poly_iso_of_quot_eq (P := witnessP) hx
              have h2 := poly_iso_of_quot_eq (P := witnessP) hy
              change x = (0 : Fin 2) at h1; change y = (1 : Fin 2) at h2; change x = y at hxy
              subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
            let y := FreeAb.add (freeAbSmul (-z.1 (wV' 1)) (FreeAb.single (wE' 2)))
              (freeAbSmul (z.1 (wV' 0)) (FreeAb.single (wE' 3)))
            refine ⟨y, inSub_add (inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEb⟩)))
                (inSub_smul _ (inSub_single (classFaceLe_refl witnessP ⟨1, wEb⟩))), ?_⟩
            dsimp only [y]
            rw [((buildPolyChainComplex witnessP').chain.d 0).map_add,
              linMap_smul, linMap_smul, witnessP'_d_wE' 2, witnessP'_d_wE' 3]
            apply freeAb_ext; intro v
            have hne01 : wV' 0 ≠ wV' 1 := fun h => absurd (wV'_inj h) (by decide)
            have hne02 : wV' 0 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
            have hne03 : wV' 0 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            have hne12 : wV' 1 ≠ wV' 2 := fun h => absurd (wV'_inj h) (by decide)
            have hne13 : wV' 1 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            have hne23 : wV' 2 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
            rcases wCellClass'0_cases v with rfl | rfl | rfl | rfl
            · change (-z.1 (wV' 1)) * ((FreeAb.single (wV' 3)).1 (wV' 0) + -(FreeAb.single (wV' 1)).1 (wV' 0)) +
                z.1 (wV' 0) * ((FreeAb.single (wV' 0)).1 (wV' 0) + -(FreeAb.single (wV' 3)).1 (wV' 0)) = z.1 (wV' 0)
              rw [freeAb_single_self, freeAb_single_ne hne03, freeAb_single_ne hne01]; omega
            · change (-z.1 (wV' 1)) * ((FreeAb.single (wV' 3)).1 (wV' 1) + -(FreeAb.single (wV' 1)).1 (wV' 1)) +
                z.1 (wV' 0) * ((FreeAb.single (wV' 0)).1 (wV' 1) + -(FreeAb.single (wV' 3)).1 (wV' 1)) = z.1 (wV' 1)
              rw [freeAb_single_self, freeAb_single_ne hne13, freeAb_single_ne hne01.symm]; omega
            · change (-z.1 (wV' 1)) * ((FreeAb.single (wV' 3)).1 (wV' 2) + -(FreeAb.single (wV' 1)).1 (wV' 2)) +
                z.1 (wV' 0) * ((FreeAb.single (wV' 0)).1 (wV' 2) + -(FreeAb.single (wV' 3)).1 (wV' 2)) = z.1 (wV' 2)
              rw [freeAb_single_ne hne23, freeAb_single_ne hne12.symm, freeAb_single_ne hne02.symm]; omega
            · change (-z.1 (wV' 1)) * ((FreeAb.single (wV' 3)).1 (wV' 3) + -(FreeAb.single (wV' 1)).1 (wV' 3)) +
                z.1 (wV' 0) * ((FreeAb.single (wV' 0)).1 (wV' 3) + -(FreeAb.single (wV' 3)).1 (wV' 3)) = z.1 (wV' 3)
              rw [freeAb_single_self, freeAb_single_ne hne13.symm, freeAb_single_ne hne03.symm]; omega
          · intro n z hz hdz
            cases n with
            | zero =>
              refine ⟨FreeAb.zero, inSub_zero _, ?_⟩
              rw [((buildPolyChainComplex witnessP').chain.d 1).map_zero]
              have he0 : z.1 (wE' 0) = 0 := by
                by_contra hne
                rcases hz (wE' 0) hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (0 : Fin 2) at h1; change y = (1 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              have he1 : z.1 (wE' 1) = 0 := by
                by_contra hne
                rcases hz (wE' 1) hne with ⟨x, y, hx, hy, hxy⟩
                have h1 := poly_iso_of_quot_eq (P := witnessP) hx
                have h2 := poly_iso_of_quot_eq (P := witnessP) hy
                change x = (0 : Fin 2) at h1; change y = (1 : Fin 2) at h2; change x = y at hxy
                subst h1; subst h2; exact absurd (congrArg Fin.val hxy) (by decide)
              have hzeq : z = FreeAb.add (freeAbSmul (z.1 (wE' 2)) (FreeAb.single (wE' 2)))
                  (freeAbSmul (z.1 (wE' 3)) (FreeAb.single (wE' 3))) := by
                apply freeAb_ext; intro e
                have hne02 : wE' 0 ≠ wE' 2 := fun h => absurd (wE'_inj h) (by decide)
                have hne03 : wE' 0 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
                have hne12 : wE' 1 ≠ wE' 2 := fun h => absurd (wE'_inj h) (by decide)
                have hne13 : wE' 1 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
                have hne23 : wE' 2 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
                rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl
                · change z.1 (wE' 0) = z.1 (wE' 2) * (FreeAb.single (wE' 2)).1 (wE' 0) +
                    z.1 (wE' 3) * (FreeAb.single (wE' 3)).1 (wE' 0)
                  rw [freeAb_single_ne hne02, freeAb_single_ne hne03]; omega
                · change z.1 (wE' 1) = z.1 (wE' 2) * (FreeAb.single (wE' 2)).1 (wE' 1) +
                    z.1 (wE' 3) * (FreeAb.single (wE' 3)).1 (wE' 1)
                  rw [freeAb_single_ne hne12, freeAb_single_ne hne13]; omega
                · change z.1 (wE' 2) = z.1 (wE' 2) * (FreeAb.single (wE' 2)).1 (wE' 2) +
                    z.1 (wE' 3) * (FreeAb.single (wE' 3)).1 (wE' 2)
                  rw [freeAb_single_self, freeAb_single_ne hne23]; omega
                · change z.1 (wE' 3) = z.1 (wE' 2) * (FreeAb.single (wE' 2)).1 (wE' 3) +
                    z.1 (wE' 3) * (FreeAb.single (wE' 3)).1 (wE' 3)
                  rw [freeAb_single_self, freeAb_single_ne hne23.symm]; omega
              rw [hzeq, ((buildPolyChainComplex witnessP').chain.d 0).map_add,
                linMap_smul, linMap_smul, witnessP'_d_wE' 2, witnessP'_d_wE' 3] at hdz
              have hne01 : wV' 0 ≠ wV' 1 := fun h => absurd (wV'_inj h) (by decide)
              have hne03 : wV' 0 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
              have hne13 : wV' 1 ≠ wV' 3 := fun h => absurd (wV'_inj h) (by decide)
              have hv0 := congrArg (fun f => f.1 (wV' 0)) hdz
              change z.1 (wE' 2) * ((FreeAb.single (wV' 3)).1 (wV' 0) + -(FreeAb.single (wV' 1)).1 (wV' 0)) +
                z.1 (wE' 3) * ((FreeAb.single (wV' 0)).1 (wV' 0) + -(FreeAb.single (wV' 3)).1 (wV' 0)) = 0 at hv0
              rw [freeAb_single_self, freeAb_single_ne hne03, freeAb_single_ne hne01] at hv0
              have hv1 := congrArg (fun f => f.1 (wV' 1)) hdz
              change z.1 (wE' 2) * ((FreeAb.single (wV' 3)).1 (wV' 1) + -(FreeAb.single (wV' 1)).1 (wV' 1)) +
                z.1 (wE' 3) * ((FreeAb.single (wV' 0)).1 (wV' 1) + -(FreeAb.single (wV' 3)).1 (wV' 1)) = 0 at hv1
              rw [freeAb_single_self, freeAb_single_ne hne13, freeAb_single_ne hne01.symm] at hv1
              apply freeAb_ext; intro e
              rcases wCellClass'1_cases e with rfl | rfl | rfl | rfl <;> (change 0 = z.1 _; omega)
            | succ k => exact ⟨FreeAb.zero, inSub_zero _, freeAb_ext fun d => False.elim (wCellClass'_ge2_empty k d)⟩
      | succ k => exact False.elim (wCellClass_ge2_empty k c)
  sd := wSdMap
  sd_aug := fun x => by
    let L1 : IntLinMap (CellClass witnessP 0) :=
      { toFun := fun y => (buildPolyChainComplex witnessP').chain.aug.toFun ((wSdMap.f 0).toFun y)
        map_zero := by rw [(wSdMap.f 0).map_zero, (buildPolyChainComplex witnessP').chain.aug.map_zero]
        map_add := fun a b => by rw [(wSdMap.f 0).map_add, (buildPolyChainComplex witnessP').chain.aug.map_add] }
    change L1.toFun x = (buildPolyChainComplex witnessP).chain.aug.toFun x
    apply intLinMap_ext_single
    intro c
    change (buildPolyChainComplex witnessP').chain.aug.toFun ((freeAbLift _).toFun (FreeAb.single c)) =
      (buildPolyChainComplex witnessP).chain.aug.toFun (FreeAb.single c)
    rw [freeAbLift_single, (buildPolyChainComplex witnessP).chain.aug_single]
    rcases wCellClass0_cases c with rfl | rfl
    · simp only [↓reduceIte]
      exact (buildPolyChainComplex witnessP').chain.aug_single (wV' 0)
    · simp only [wV0_ne_wV1.symm, ↓reduceIte]
      exact (buildPolyChainComplex witnessP').chain.aug_single (wV' 1)
  sd_carried := fun m c => by
    cases m with
    | zero =>
      change InSub _ ((freeAbLift _).toFun (FreeAb.single c))
      rw [freeAbLift_single]
      rcases wCellClass0_cases c with rfl | rfl
      · simp only [↓reduceIte]; exact inSub_single (classFaceLe_refl witnessP ⟨0, wV0⟩)
      · simp only [wV0_ne_wV1.symm, ↓reduceIte]; exact inSub_single (classFaceLe_refl witnessP ⟨0, wV1⟩)
    | succ m' =>
      cases m' with
      | zero =>
        change InSub _ ((freeAbLift _).toFun (FreeAb.single c))
        rw [freeAbLift_single]
        rcases wCellClass1_cases c with rfl | rfl
        · simp only [↓reduceIte]
          exact inSub_add (inSub_single (classFaceLe_refl witnessP ⟨1, wEa⟩))
            (inSub_single (classFaceLe_refl witnessP ⟨1, wEa⟩))
        · simp only [wEa_ne_wEb.symm, ↓reduceIte]
          exact inSub_add (inSub_single (classFaceLe_refl witnessP ⟨1, wEb⟩))
            (inSub_single (classFaceLe_refl witnessP ⟨1, wEb⟩))
      | succ k => exact False.elim (wCellClass_ge2_empty k c)

private theorem homology_zero_iff {B : Nat → Type} (C : AugChainComplex B) (n : Nat)
    (z : Cycle C n) :
    Quot.mk (Homologous C n) z = Homology.zero C n → IsBoundary C n z.1 := by
  intro h
  let P : Homology C n → Prop :=
    Quot.lift (fun c => IsBoundary C n c.1) (fun c₁ c₂ hrel => by
      rcases hrel with ⟨w, hw⟩
      apply propext; constructor
      · rintro ⟨w₁, hw₁⟩
        refine ⟨FreeAb.sub w₁ w, ?_⟩
        rw [linMap_sub, hw₁, hw]
        apply freeAb_ext; intro a
        change c₁.1.1 a + -(c₁.1.1 a + -c₂.1.1 a) = c₂.1.1 a; omega
      · rintro ⟨w₂, hw₂⟩
        refine ⟨FreeAb.add w w₂, ?_⟩
        rw [(C.d n).map_add, hw, hw₂, freeAb_sub_add_cancel])
  have h0 : P (Homology.zero C n) := ⟨FreeAb.zero, (C.d n).map_zero⟩
  rw [← h] at h0
  exact h0

private theorem prove_witness :
    ∃ (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
      (S : Subdivision P P' CP CP'),
      (∃ x y : P.Cell 0, x ≠ y ∧ P.Iso x y) ∧
      (∃ z0 : Cycle CP.chain 0,
        Quot.mk (Homologous CP.chain 0) z0 ≠ Homology.zero CP.chain 0 ∧
        Quot.mk (Homologous CP'.chain 0) ⟨(S.sd.f 0).toFun z0.1, trivial⟩ ≠
          Homology.zero CP'.chain 0) ∧
      (∃ z1 : Cycle CP.chain 1,
        Quot.mk (Homologous CP.chain 1) z1 ≠ Homology.zero CP.chain 1 ∧
        Quot.mk (Homologous CP'.chain 1)
          ⟨(S.sd.f 1).toFun z1.1, by
            change (CP'.chain.d 0).toFun ((S.sd.f 1).toFun z1.1) = FreeAb.zero
            rw [S.sd.comm, z1.2, (S.sd.f 0).map_zero]⟩ ≠
          Homology.zero CP'.chain 1) ∧
      ∀ n : Nat, InducedHomologyIso S.sd n := by
  let CP := buildPolyChainComplex witnessP
  let CP' := buildPolyChainComplex witnessP'
  let S := witnessSubdivision
  refine ⟨witnessP, witnessP', CP, CP', S, ?_, ?_, ?_, ?_⟩
  · exact ⟨(0 : Fin 4), (2 : Fin 4), fun h => absurd (congrArg Fin.val h) (by decide), rfl⟩
  · refine ⟨⟨FreeAb.single wV0, trivial⟩, ?_, ?_⟩
    · intro h
      rcases homology_zero_iff CP.chain 0 _ h with ⟨w, hw⟩
      have h1 := congrArg CP.chain.aug.toFun hw
      rw [CP.chain.aug_comp_d, CP.chain.aug_single] at h1
      omega
    · intro h
      rcases homology_zero_iff CP'.chain 0 _ h with ⟨w, hw⟩
      have h1 := congrArg CP'.chain.aug.toFun hw
      rw [CP'.chain.aug_comp_d, S.sd_aug, CP.chain.aug_single] at h1
      omega
  · let z1 : Cycle CP.chain 1 :=
      ⟨FreeAb.add (FreeAb.single wEa) (FreeAb.single wEb), by
        change (CP.chain.d 0).toFun (FreeAb.add (FreeAb.single wEa) (FreeAb.single wEb)) = FreeAb.zero
        rw [(CP.chain.d 0).map_add, witnessP_d_wEa, witnessP_d_wEb]
        apply freeAb_ext; intro v
        change ((FreeAb.single wV1).1 v + -(FreeAb.single wV0).1 v) +
          ((FreeAb.single wV0).1 v + -(FreeAb.single wV1).1 v) = 0
        omega⟩
    refine ⟨z1, ?_, ?_⟩
    · intro h
      rcases homology_zero_iff CP.chain 1 z1 h with ⟨w, hw⟩
      have hw0 : w = FreeAb.zero := freeAb_ext fun c => False.elim (wCellClass_ge2_empty 0 c)
      rw [hw0, (CP.chain.d 1).map_zero] at hw
      have hval := congrArg (fun f => f.1 wEa) hw
      change (0 : Int) = (FreeAb.single wEa).1 wEa + (FreeAb.single wEb).1 wEa at hval
      rw [freeAb_single_self, freeAb_single_ne wEa_ne_wEb] at hval
      omega
    · intro h
      rcases homology_zero_iff CP'.chain 1 _ h with ⟨w, hw⟩
      have hw0 : w = FreeAb.zero := freeAb_ext fun c => False.elim (wCellClass'_ge2_empty 0 c)
      rw [hw0, (CP'.chain.d 1).map_zero] at hw
      have hval := congrArg (fun f => f.1 (wE' 0)) hw
      have hsd : (S.sd.f 1).toFun z1.1 =
          FreeAb.add (FreeAb.add (FreeAb.single (wE' 0)) (FreeAb.single (wE' 1)))
            (FreeAb.add (FreeAb.single (wE' 2)) (FreeAb.single (wE' 3))) := by
        change (freeAbLift _).toFun (FreeAb.add (FreeAb.single wEa) (FreeAb.single wEb)) = _
        rw [(freeAbLift _).map_add, freeAbLift_single, freeAbLift_single]
        simp only [↓reduceIte, wEa_ne_wEb.symm]
      dsimp only at hval
      rw [hsd] at hval
      have hne01 : wE' 0 ≠ wE' 1 := fun h => absurd (wE'_inj h) (by decide)
      have hne02 : wE' 0 ≠ wE' 2 := fun h => absurd (wE'_inj h) (by decide)
      have hne03 : wE' 0 ≠ wE' 3 := fun h => absurd (wE'_inj h) (by decide)
      change (0 : Int) = ((FreeAb.single (wE' 0)).1 (wE' 0) + (FreeAb.single (wE' 1)).1 (wE' 0)) +
        ((FreeAb.single (wE' 2)).1 (wE' 0) + (FreeAb.single (wE' 3)).1 (wE' 0)) at hval
      rw [freeAb_single_self, freeAb_single_ne hne01, freeAb_single_ne hne02, freeAb_single_ne hne03] at hval
      omega
  · rcases prove_subdivision_invariance witnessP witnessP' CP CP' S with ⟨_, _, _, _, hiso⟩
    exact hiso

end OMA.P_mo_414412

theorem OMA.solution : type_of% @OMA.S_mo_414412.main :=
  ⟨fun P => ⟨OMA.P_mo_414412.buildPolyChainComplex P⟩,
   fun C D K =>
     ⟨OMA.P_mo_414412.acyclic_carrier_exists C D K,
      OMA.P_mo_414412.acyclic_carrier_unique C D K⟩,
   OMA.P_mo_414412.prove_subdivision_invariance,
   OMA.P_mo_414412.prove_witness⟩
