import OMAStatements.S_mo_269408

namespace OMASol269408

open OMA.S_mo_269408 OMA.S_mo_269408.PG

theorem le_iff (x y : PG) :
    le x y ↔ (∀ i, ¬ le y (x.mL i)) ∧ (∀ j, ¬ le (y.mR j) x) := by
  rw [le, Sym2.GameAdd.recursion_eq]
  rfl

/-- Codes for the finite option index types that occur. -/
inductive Code
  | e | u | two
  | sum (a b : Code)

def El : Code → Type
  | .e => Empty
  | .u => Unit
  | .two => Fin 2
  | .sum a b => El a ⊕ El b

def allC : (c : Code) → (El c → Bool) → Bool
  | .e, _ => true
  | .u, p => p ()
  | .two, p => p (0 : Fin 2) && p (1 : Fin 2)
  | .sum a b, p => allC a (fun i => p (Sum.inl i)) && allC b (fun j => p (Sum.inr j))

theorem allC_iff : ∀ (c : Code) (p : El c → Bool), allC c p = true ↔ ∀ x, p x = true
  | .e, p => by simp only [allC, true_iff]; intro x; exact x.elim
  | .u, p => by simp only [allC]; exact ⟨fun h x => h, fun h => h ()⟩
  | .two, p => by
      simp only [allC, Bool.and_eq_true]
      show _ ↔ ∀ x : Fin 2, p x = true
      rw [Fin.forall_fin_two]
  | .sum a b, p => by
      simp only [allC, Bool.and_eq_true, allC_iff a, allC_iff b]
      constructor
      · rintro ⟨h0, h1⟩ (x | x)
        · exact h0 x
        · exact h1 x
      · intro h; exact ⟨fun x => h _, fun x => h _⟩

def supC : (c : Code) → (El c → ℕ) → ℕ
  | .e, _ => 0
  | .u, f => f ()
  | .two, f => max (f (0 : Fin 2)) (f (1 : Fin 2))
  | .sum a b, f => max (supC a (fun i => f (Sum.inl i))) (supC b (fun j => f (Sum.inr j)))

theorem le_supC : ∀ (c : Code) (f : El c → ℕ) (x : El c), f x ≤ supC c f
  | .e, _, x => x.elim
  | .u, f, () => le_refl _
  | .two, f, x => by
      simp only [supC]
      have : ∀ y : Fin 2, f y ≤ max (f (0 : Fin 2)) (f (1 : Fin 2)) := by
        rw [Fin.forall_fin_two]; exact ⟨le_max_left _ _, le_max_right _ _⟩
      exact this x
  | .sum a b, f, .inl x => (le_supC a (fun i => f (Sum.inl i)) x).trans (le_max_left _ _)
  | .sum a b, f, .inr x => (le_supC b (fun j => f (Sum.inr j)) x).trans (le_max_right _ _)

inductive FG
  | mk (a b : Code) (L : El a → FG) (R : El b → FG)

def FG.a : FG → Code
  | mk a _ _ _ => a
def FG.b : FG → Code
  | mk _ b _ _ => b
def FG.L : (x : FG) → El x.a → FG
  | mk _ _ L _ => L
def FG.R : (x : FG) → El x.b → FG
  | mk _ _ _ R => R

def toPG : FG → PG
  | .mk a b L R => PG.mk (El a) (El b) (fun i => toPG (L i)) (fun j => toPG (R j))

def ht : FG → ℕ
  | .mk a b L R => max (supC a (fun i => ht (L i))) (supC b (fun j => ht (R j))) + 1

def leF : ℕ → FG → FG → Bool
  | 0, _, _ => false
  | n + 1, x, y => allC x.a (fun i => !leF n y (x.L i)) && allC y.b (fun j => !leF n (y.R j) x)

theorem leF_iff : ∀ (n : ℕ) (x y : FG), ht x + ht y ≤ n →
    (leF n x y = true ↔ le (toPG x) (toPG y))
  | 0, .mk a b L R, _, h => by simp [ht] at h
  | n + 1, .mk a b L R, .mk c d L' R', h => by
      rw [le_iff]
      simp only [leF, FG.a, FG.b, FG.L, FG.R, Bool.and_eq_true, allC_iff, Bool.not_eq_true']
      have hx : ∀ i, ht (L i) < ht (.mk a b L R) := fun i => by
        simp only [ht]; have := le_supC a (fun i => ht (L i)) i; omega
      have hy : ∀ j, ht (R' j) < ht (.mk c d L' R') := fun j => by
        simp only [ht]; have := le_supC d (fun j => ht (R' j)) j; omega
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · have := (leF_iff n _ _ (by have := hx i; omega)).2 hi
          rw [h1 i] at this; exact absurd this (by simp)
        · have := (leF_iff n _ _ (by have := hy j; omega)).2 hj
          rw [h2 j] at this; exact absurd this (by simp)
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, fun j => ?_⟩
        · cases hb : leF n (.mk c d L' R') (L i)
          · rfl
          · exact absurd ((leF_iff n _ _ (by have := hx i; omega)).1 hb) (h1 i)
        · cases hb : leF n (R' j) (.mk a b L R)
          · rfl
          · exact absurd ((leF_iff n _ _ (by have := hy j; omega)).1 hb) (h2 j)

theorem mk_congr {α β : Type} {L L' : α → PG} {R R' : β → PG} (hL : ∀ i, L i = L' i)
    (hR : ∀ j, R j = R' j) : PG.mk α β L R = PG.mk α β L' R' := by
  rw [funext hL, funext hR]

noncomputable def negF : FG → FG
  | .mk a b L R => .mk b a (fun j => negF (R j)) (fun i => negF (L i))

noncomputable def addF : FG → FG → FG := fun x =>
  FG.rec (motive := fun _ => FG → FG)
    (fun a b _ _ IHL IHR y =>
      FG.rec (motive := fun _ => FG)
        (fun c d L' R' IHL' IHR' =>
          .mk (.sum a c) (.sum b d)
            (Sum.elim (fun i => IHL i (.mk c d L' R')) IHL')
            (Sum.elim (fun i => IHR i (.mk c d L' R')) IHR')) y) x

theorem toPG_neg : ∀ x : FG, toPG (negF x) = neg (toPG x)
  | .mk a b L R => by
      simp only [negF, toPG, neg]
      exact mk_congr (fun j => toPG_neg (R j)) (fun i => toPG_neg (L i))

theorem toPG_add (x : FG) : ∀ y : FG, toPG (addF x y) = add (toPG x) (toPG y) := by
  induction x with
  | mk a b L R ihL ihR =>
    intro y
    induction y with
    | mk c d L' R' ihL' ihR' =>
      refine mk_congr ?_ ?_
      · rintro (i | j)
        · exact ihL i _
        · exact ihL' j
      · rintro (i | j)
        · exact ihR i _
        · exact ihR' j

noncomputable def zeroF : FG := .mk .e .e Empty.elim Empty.elim
noncomputable def natF : ℕ → FG
  | 0 => zeroF
  | n + 1 => .mk .u .e (fun _ => natF n) Empty.elim
noncomputable def starF : FG := .mk .u .u (fun _ => zeroF) (fun _ => zeroF)
noncomputable def upF : FG := .mk .u .u (fun _ => zeroF) (fun _ => starF)
noncomputable def AF : FG := .mk .u .u (fun _ => addF (natF 4) starF) (fun _ => negF (natF 4))
noncomputable def BF : FG := .mk .u .u (fun _ => natF 4) (fun _ => negF (natF 4))
noncomputable def GF : FG := addF AF (negF BF)
noncomputable def CF : FG :=
  .mk .two .two
    ![.mk .u .u (fun _ => addF (natF 8) starF) (fun _ => starF),
      .mk .u .u (fun _ => addF (natF 8) starF) (fun _ => zeroF)]
    ![.mk .u .u (fun _ => zeroF) (fun _ => negF (natF 8)),
      .mk .u .u (fun _ => starF) (fun _ => negF (natF 8))]

theorem toPG_zero : toPG zeroF = zero :=
  mk_congr (fun i => i.elim) (fun j => j.elim)

theorem toPG_nat : ∀ n, toPG (natF n) = nat n
  | 0 => toPG_zero
  | n + 1 => mk_congr (fun _ => toPG_nat n) (fun j => j.elim)

theorem toPG_star : toPG starF = star := mk_congr (fun _ => toPG_zero) (fun _ => toPG_zero)

theorem toPG_up : toPG upF = up := mk_congr (fun _ => toPG_zero) (fun _ => toPG_star)

theorem toPG_G : toPG GF = G := by
  rw [GF, toPG_add, toPG_neg]
  show add (toPG AF) (neg (toPG BF)) = add A (neg B)
  congr 2
  · refine mk_congr (fun _ => ?_) (fun _ => ?_)
    · rw [toPG_add, toPG_nat, toPG_star]; rfl
    · rw [toPG_neg, toPG_nat]
  · refine mk_congr (fun _ => ?_) (fun _ => ?_)
    · rw [toPG_nat]
    · rw [toPG_neg, toPG_nat]

theorem toPG_C : toPG CF = C := by
  have h8 : toPG (addF (natF 8) starF) = eight_star := by
    rw [toPG_add, toPG_nat, toPG_star]; rfl
  have hn8 : toPG (negF (natF 8)) = neg (nat 8) := by rw [toPG_neg, toPG_nat]
  refine mk_congr ?_ ?_
  · show ∀ i : Fin 2, _
    rw [Fin.forall_fin_two]
    exact ⟨mk_congr (fun _ => h8) (fun _ => toPG_star), mk_congr (fun _ => h8) (fun _ => toPG_zero)⟩
  · show ∀ i : Fin 2, _
    rw [Fin.forall_fin_two]
    exact ⟨mk_congr (fun _ => toPG_zero) (fun _ => hn8), mk_congr (fun _ => toPG_star) (fun _ => hn8)⟩

theorem uu : toPG (addF upF upF) = add up up := by rw [toPG_add, toPG_up]

theorem key (x y : FG) (h : ht x + ht y ≤ 200) : le (toPG x) (toPG y) ↔ leF 200 x y = true :=
  (leF_iff 200 x y h).symm

set_option maxHeartbeats 400000 in
theorem f1 : leF 200 GF CF = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f2 : leF 200 CF GF = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f3 : leF 200 GF zeroF = false := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f4 : leF 200 zeroF GF = false := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f5 : leF 200 GF starF = false := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f6 : leF 200 starF GF = false := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f7 : leF 200 GF (addF upF upF) = true := by decide +kernel
set_option maxHeartbeats 400000 in
theorem f8 : leF 200 (addF upF upF) GF = false := by decide +kernel

theorem hG : ht GF ≤ 100 := by decide +kernel
theorem hC : ht CF ≤ 100 := by decide +kernel
theorem h0 : ht zeroF ≤ 100 := by decide +kernel
theorem hs : ht starF ≤ 100 := by decide +kernel
theorem hu : ht (addF upF upF) ≤ 100 := by decide +kernel

end OMASol269408

open OMASol269408 in
/-- Mirror the games by a finite inductive with coded index types; a fuelled Boolean
evaluation of `≤` agrees with `le` once fuel exceeds the heights, and the kernel evaluates it. -/
theorem OMA.solution : type_of% @OMA.S_mo_269408.main := by
  rw [← toPG_G, ← toPG_C, ← toPG_zero, ← toPG_star, ← uu]
  refine ⟨⟨(key _ _ (by have := hG; have := hC; omega)).2 f1,
    (key _ _ (by have := hG; have := hC; omega)).2 f2⟩, ?_, ?_, ?_, ?_,
    (key _ _ (by have := hG; have := hu; omega)).2 f7, ?_⟩
  · rw [key _ _ (by have := hG; have := h0; omega), f3]; exact Bool.false_ne_true
  · rw [key _ _ (by have := hG; have := h0; omega), f4]; exact Bool.false_ne_true
  · rw [key _ _ (by have := hG; have := hs; omega), f5]; exact Bool.false_ne_true
  · rw [key _ _ (by have := hG; have := hs; omega), f6]; exact Bool.false_ne_true
  · rw [key _ _ (by have := hG; have := hu; omega), f8]; exact Bool.false_ne_true
