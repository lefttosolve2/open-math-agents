import OMAStatements.S_mo_508003

-- Problem: Two continuum-sized structures that agree below the continuum
-- Upstream: statements/mo-508003.lean (declaration OMA.S_mo_508003.main)
-- Credit: @oddscope11


open FirstOrder

namespace OMA.K508003

inductive Rel : ℕ → Type
  | E (k : ℕ) : Rel 2

def Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

abbrev B : Type := ℕ → Bool

def Ek (k : ℕ) (x y : B) : Prop := ∀ i < k, x i = y i

def relB {M : Type} (e : ℕ → M → M → Prop) : ∀ {n : ℕ}, Rel n → (Fin n → M) → Prop
  | _, Rel.E k, v => e k (v 0) (v 1)

abbrev N : Type := {x : B // x ≠ fun _ => false}

instance sM : Lang.Structure B where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => relB Ek r v

instance sN : Lang.Structure N where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => relB (fun k x y => Ek k x.1 y.1) r v

/-- the isometry moving `p` to `q` -/
def tr (p q x : B) : B := fun i =>
  if (∀ j < i, x j = p j) then (if x i = p i then q i else !(q i)) else x i

theorem tr_agree (p q x : B) (i : ℕ) (h : ∀ j < i, x j = p j) : ∀ j < i, tr p q x j = q j := by
  intro j hj
  unfold tr
  rw [if_pos (fun l hl => h l (hl.trans hj)), if_pos (h j hj)]

theorem tr_agree_iff (p q x : B) (i : ℕ) :
    (∀ j < i, tr p q x j = q j) ↔ (∀ j < i, x j = p j) := by
  refine ⟨fun h => ?_, tr_agree p q x i⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hl : ∀ l < j, x l = p l := fun l hl => ih l hl (hl.trans hj)
    have h1 := h j hj
    unfold tr at h1
    rw [if_pos hl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    cases hq : q j <;> simp [hq] at h1

theorem tr_inv (p q x : B) : tr q p (tr p q x) = x := by
  funext i
  by_cases h : ∀ j < i, x j = p j
  · have h' := (tr_agree_iff p q x i).2 h
    have e1 : tr q p (tr p q x) i = if tr p q x i = q i then p i else !(p i) := by
      show (if (∀ j < i, tr p q x j = q j) then _ else _) = _
      rw [if_pos h']
    have e2 : tr p q x i = if x i = p i then q i else !(q i) := by
      show (if (∀ j < i, x j = p j) then _ else _) = _
      rw [if_pos h]
    rw [e1, e2]
    cases hx : x i <;> cases hp : p i <;> cases hq : q i <;> simp
  · have h' : ¬ ∀ j < i, tr p q x j = q j := fun hh => h ((tr_agree_iff p q x i).1 hh)
    have e1 : tr q p (tr p q x) i = tr p q x i := by
      show (if (∀ j < i, tr p q x j = q j) then _ else _) = _
      rw [if_neg h']
    rw [e1]
    show (if (∀ j < i, x j = p j) then _ else _) = _
    rw [if_neg h]

theorem tr_Ek (p q : B) (k : ℕ) (x y : B) (h : Ek k x y) : Ek k (tr p q x) (tr p q y) := by
  intro i hi
  have hiff : (∀ j < i, x j = p j) ↔ (∀ j < i, y j = p j) := by
    constructor
    · intro hh j hj; rw [← h j (hj.trans hi)]; exact hh j hj
    · intro hh j hj; rw [h j (hj.trans hi)]; exact hh j hj
  unfold tr
  by_cases hx : ∀ j < i, x j = p j
  · rw [if_pos hx, if_pos (hiff.1 hx), h i hi]
  · rw [if_neg hx, if_neg (fun hh => hx (hiff.2 hh)), h i hi]

theorem tr_Ek_iff (p q : B) (k : ℕ) (x y : B) : Ek k (tr p q x) (tr p q y) ↔ Ek k x y := by
  refine ⟨fun h => ?_, tr_Ek p q k x y⟩
  have := tr_Ek q p k _ _ h
  rwa [tr_inv, tr_inv] at this

theorem tr_self (p q : B) : tr p q p = q := by
  funext i
  unfold tr
  rw [if_pos (fun _ _ => rfl), if_pos rfl]

theorem tr_ne (p q x : B) (h : x ≠ p) : tr p q x ≠ q := by
  intro hh
  apply h
  rw [← tr_inv p q x, hh, tr_self]

theorem tr_fix (p q x : B) (k : ℕ) (hpq : Ek k p q) (hx : ¬ Ek k x p) : tr p q x = x := by
  funext i
  unfold tr
  by_cases h : ∀ j < i, x j = p j
  · rw [if_pos h]
    have hik : i < k := by
      by_contra hki
      exact hx fun j hj => h j (by omega)
    have hpi := hpq i hik
    split_ifs with h1
    · rw [← hpi, h1]
    · rw [← hpi]
      cases hp : p i <;> cases hxi : x i <;> simp_all
  · rw [if_neg h]

/-- `tr` changes only finitely many bits of `x ≠ p`. -/
theorem tr_tail (p q x : B) (h : x ≠ p) : ∃ n, ∀ i ≥ n, tr p q x i = x i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨j + 1, fun i hi => ?_⟩
  unfold tr
  rw [if_neg]
  intro hh
  exact hj (hh j (by omega))

def tails (x : B) : Set B := {y | ∃ n, ∀ i ≥ n, y i = x i}

theorem tails_countable (x : B) : (tails x).Countable := by
  refine (Set.countable_range (fun l : List Bool => fun i : ℕ => (l[i]?).getD (x i))).mono ?_
  rintro y ⟨n, hn⟩
  refine ⟨(List.range n).map y, ?_⟩
  funext i
  by_cases hi : i < n
  · simp [hi]
  · have : ((List.range n).map y)[i]? = none := by simp; omega
    show (((List.range n).map y)[i]?).getD (x i) = y i
    rw [this, Option.getD_none, hn i (by omega)]

/-- the automorphism of `M` -/
def autM (p q : B) : Lang.Equiv B B where
  toFun := tr p q
  invFun := tr q p
  left_inv := tr_inv p q
  right_inv := tr_inv q p
  map_fun' := fun f => Empty.elim f
  map_rel' := by
    intro n r v
    cases r with
    | E k => exact tr_Ek_iff p q k (v 0) (v 1)

def subS (z : B) : Lang.Substructure B where
  carrier := {x | x ≠ z}
  fun_mem := fun f => Empty.elim f

theorem subS_elem (z : B) (n : ℕ) (φ : Lang.BoundedFormula Empty (n + 1)) (x : Fin n → subS z) (a : B)
    (v : Empty → B) (h : φ.Realize v (Fin.snoc ((↑) ∘ x) a : _ → B)) :
    ∃ b : subS z, φ.Realize v (Fin.snoc ((↑) ∘ x) (b : B) : _ → B) := by
  by_cases ha : a = z
  · subst ha
    have hex : ∀ i : Fin n, ∃ j, (x i : B) j ≠ a j := fun i => Function.ne_iff.1 (x i).2
    choose j hj using hex
    set k : ℕ := (Finset.univ.sup j) + 1 with hk
    set z' : B := Function.update a k (!(a k)) with hz'
    have hE : Ek k a z' := by
      intro i hi
      rw [hz', Function.update_of_ne (by omega)]
    have hne : z' ≠ a := by
      intro hh
      have := congrFun hh k
      rw [hz', Function.update_self] at this
      cases ha : a k <;> simp [ha] at this
    have hfix : ∀ i, tr a z' (x i) = x i := by
      intro i
      refine tr_fix a z' _ k hE fun hh => hj i (hh (j i) ?_)
      have : j i ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ i)
      omega
    refine ⟨⟨z', hne⟩, ?_⟩
    have h1 := (Language.StrongHomClass.realize_boundedFormula (autM a z') φ
      (v := v) (xs := (Fin.snoc ((↑) ∘ x) a : Fin (n + 1) → B))).2 h
    have h2 : (autM a z') ∘ (Fin.snoc ((↑) ∘ x) a : Fin (n + 1) → B) =
        (Fin.snoc ((↑) ∘ x) z' : Fin (n + 1) → B) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
        exact tr_self a z'
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        exact hfix i
    rw [h2] at h1
    have h3 : (autM a z') ∘ v = v := Subsingleton.elim _ _
    rw [h3] at h1
    exact h1
  · exact ⟨⟨a, ha⟩, h⟩

def elS (z : B) : Lang.ElementarySubstructure B := 
  (subS z).toElementarySubstructure fun n φ x a h => subS_elem z n φ x a _ h

def zero : B := fun _ => false

def isoS (z : B) : Lang.Equiv (elS z) (⊤ : Lang.ElementarySubstructure N) where
  toFun := fun x => ⟨⟨tr z zero x.1, tr_ne z zero x.1 x.2⟩, Set.mem_univ _⟩
  invFun := fun y => ⟨tr zero z y.1.1, tr_ne zero z y.1.1 y.1.2⟩
  left_inv := fun x => Subtype.ext (tr_inv z zero x.1)
  right_inv := fun y => Subtype.ext (Subtype.ext (tr_inv zero z y.1.1))
  map_fun' := fun f => Empty.elim f
  map_rel' := by
    intro n r v
    cases r with
    | E k => exact tr_Ek_iff z zero k (v 0).1 (v 1).1

theorem cardN : Cardinal.mk N = Cardinal.mk (ℕ → Bool) := by
  apply le_antisymm
  · exact Cardinal.mk_subtype_le _
  · refine Cardinal.mk_le_of_injective (f := fun x : B =>
      (⟨fun i => Nat.casesOn i true x, fun h => by simpa using congrFun h 0⟩ : N)) ?_
    intro x y h
    have h1 := congrArg Subtype.val h
    funext i
    exact congrFun h1 (i + 1)

theorem not_iso (e : Lang.Equiv B N) : False := by
  have hE : ∀ k x y, Ek k (e x).1 (e y).1 ↔ Ek k x y := fun k x y => e.map_rel (Rel.E k) ![x, y]
  let y : ℕ → N := fun n => ⟨fun i => decide (i = n), fun h => by simpa using congrFun h n⟩
  have hy : ∀ n m, n ≤ m → Ek n (y n).1 (y m).1 := by
    intro n m hnm i hi
    have h1 : i ≠ n := by omega
    have h2 : i ≠ m := by omega
    simp [y, h1, h2]
  let x : ℕ → B := fun n => e.symm (y n)
  have hex : ∀ n, e (x n) = y n := fun n => e.apply_symm_apply (y n)
  have hx : ∀ n m, n ≤ m → Ek n (x n) (x m) := by
    intro n m hnm
    rw [← hE, hex, hex]
    exact hy n m hnm
  let w : B := fun i => x (i + 1) i
  have hw : ∀ n, Ek n w (x n) := by
    intro n i hi
    exact hx (i + 1) n hi i (Nat.lt_succ_self i)
  apply (e w).2
  funext i
  have h1 : Ek (i + 1) (e w).1 (e (x (i + 1))).1 := (hE (i + 1) w (x (i + 1))).2 (hw (i + 1))
  rw [hex] at h1
  have h2 := h1 i (Nat.lt_succ_self i)
  rw [h2]
  have : i ≠ i + 1 := by omega
  simp [y]

theorem final : type_of% @OMA.S_mo_508003.main := by
  refine ⟨Lang, B, N, sM, sN, ?_, ?_, rfl, cardN, ⟨fun m => {n : N | n.1 ∈ tails m}, fun n => tails n.1, ?_, ?_, ?_⟩, ?_⟩
  · show Countable (Σ _ : ℕ, Empty)
    infer_instance
  · show Countable (Σ n : ℕ, Rel n)
    refine Function.Surjective.countable (f := fun k : ℕ => (⟨2, Rel.E k⟩ : Σ n : ℕ, Rel n)) ?_
    rintro ⟨n, r⟩
    cases r with
    | E k => exact ⟨k, rfl⟩
  · intro m
    exact (tails_countable m).preimage Subtype.val_injective
  · intro n
    exact tails_countable n.1
  · intro A C hA _
    have hz : ∃ z, z ∉ A := by
      by_contra hcon
      push Not at hcon
      rw [Set.eq_univ_of_forall hcon, Cardinal.mk_univ] at hA
      exact lt_irrefl _ hA
    obtain ⟨z, hz⟩ := hz
    refine ⟨elS z, ⊤, ?_, ?_, isoS z, ?_, ?_⟩
    · intro x hx hxz
      exact hz (hxz ▸ hx)
    · exact fun x _ => Set.mem_univ x
    · intro m
      exact tr_tail z zero m.1 m.2
    · intro n
      exact tr_tail zero z n.1.1 n.1.2
  · rintro ⟨e⟩
    exact not_iso e

end OMA.K508003

theorem OMA.solution : type_of% @OMA.S_mo_508003.main := OMA.K508003.final
