import OMAStatements.S_mo_464037
import Mathlib

namespace OMA.B464037

open OMA.S_mo_464037

universe u

def L0 : Vocab where
  Func n := match n with
    | 0 => ℕ
    | _ + 1 => Empty
  Rel _ := Empty

def cst {Γ : List Kind} (m : ℕ) : Term L0 Γ := Term.sym (n := 0) (show L0.Func 0 from m) Fin.elim0

def DIST (m n : ℕ) : Formula L0 [] :=
  .all .obj (.all .obj (.ex (.fn 1) (.conj
    (.eqv (.app .here (fun _ => cst m)) (.var (.there (.there .here))))
    (.eqv (.app .here (fun _ => cst n)) (.var (.there .here))))))

def ONE : Formula L0 [] := .all .obj (.all .obj (.eqv (.var (.there .here)) (.var .here)))

def FIN : Formula L0 [] :=
  .all (.fn 1) (.disj
    (.ex .obj (.ex .obj (.conj
      (.eqv (.app (.there (.there .here)) (fun _ => .var (.there .here)))
        (.app (.there (.there .here)) (fun _ => .var .here)))
      (.all .obj (.all .obj (.ex (.fn 1) (.conj
        (.eqv (.app .here (fun _ => .var (.there (.there (.there (.there .here))))))
          (.var (.there (.there .here))))
        (.eqv (.app .here (fun _ => .var (.there (.there (.there .here))))) (.var (.there .here))))))))))
    (.all .obj (.ex .obj (.eqv (.app (.there (.there .here)) (fun _ => .var .here))
      (.var (.there .here))))))

def TT : Set (Formula L0 []) := {q | q = FIN ∨ ∃ m n, m < n ∧ q = DIST m n}

def Cv {D : Type u} (M : Interp L0 D) (m : ℕ) : D := Term.eval M (emptyEnv D) (cst m)

theorem eval_cst {D : Type u} (M : Interp L0 D) {Γ : List Kind} (e : Env D Γ) (m : ℕ) :
    Term.eval M e (cst m) = Cv M m := by
  unfold Cv cst
  simp only [Term.eval]
  congr 1
  funext i
  exact i.elim0

theorem one_iff {D : Type u} (M : Interp L0 D) : TrueIn M ONE ↔ ∀ x y : D, x = y := by
  unfold TrueIn ONE
  simp only [Formula.holds, Term.eval, extend]
  rfl

theorem dist_iff {D : Type u} (M : Interp L0 D) (m n : ℕ) : TrueIn M (DIST m n) ↔
    ∀ x y : D, ∃ g : (Fin 1 → D) → D, g (fun _ => Cv M m) = x ∧ g (fun _ => Cv M n) = y := by
  unfold TrueIn DIST
  simp only [Formula.holds, Term.eval, extend, eval_cst]
  rfl

theorem fin_iff {D : Type u} (M : Interp L0 D) : TrueIn M FIN ↔
    ∀ f : (Fin 1 → D) → D,
      (∃ x y : D, f (fun _ => x) = f (fun _ => y) ∧
        ∀ x' y' : D, ∃ g : (Fin 1 → D) → D, g (fun _ => x) = x' ∧ g (fun _ => y) = y') ∨
      ∀ y : D, ∃ x : D, f (fun _ => x) = y := by
  unfold TrueIn FIN
  simp only [Formula.holds, Term.eval, extend]
  rfl

theorem psi_of_ne {D : Type u} (a b : D) (h : a ≠ b) :
    ∀ x y : D, ∃ g : (Fin 1 → D) → D, g (fun _ => a) = x ∧ g (fun _ => b) = y := by
  classical
  intro x y
  exact ⟨fun w => if w 0 = a then x else y, by simp, by simp [Ne.symm h]⟩

theorem ent : Entails.{u} TT ONE := by
  intro D _ M hM
  rw [one_iff]
  by_contra hne
  push_neg at hne
  obtain ⟨a, b, hab⟩ := hne
  have psi_ne : ∀ p q : D, (∀ x y : D, ∃ g : (Fin 1 → D) → D,
      g (fun _ => p) = x ∧ g (fun _ => q) = y) → p ≠ q := by
    intro p q h hpq
    obtain ⟨g, h1, h2⟩ := h a b
    rw [hpq] at h1
    exact hab (h1.symm.trans h2)
  have hinj : Function.Injective (Cv M) := by
    intro m n hmn
    by_contra hne2
    rcases Nat.lt_or_gt_of_ne hne2 with h | h
    · exact psi_ne _ _ ((dist_iff M m n).mp (hM _ (Or.inr ⟨m, n, h, rfl⟩))) hmn
    · exact psi_ne _ _ ((dist_iff M n m).mp (hM _ (Or.inr ⟨n, m, h, rfl⟩))) hmn.symm
  have hfin := (fin_iff M).mp (hM _ (Or.inl rfl))
  classical
  let f : (Fin 1 → D) → D := fun w =>
    if h : ∃ k, Cv M k = w 0 then Cv M (h.choose + 1) else w 0
  have hf : ∀ x, f (fun _ => x) = if h : ∃ k, Cv M k = x then Cv M (h.choose + 1) else x :=
    fun x => rfl
  rcases hfin f with ⟨x, y, hxy, hps⟩ | hsurj
  · apply psi_ne x y hps
    rw [hf, hf] at hxy
    by_cases hx : ∃ k, Cv M k = x <;> by_cases hy : ∃ k, Cv M k = y
    · rw [dif_pos hx, dif_pos hy] at hxy
      have h1 := hinj hxy
      rw [← hx.choose_spec, ← hy.choose_spec]
      congr 1
      omega
    · rw [dif_pos hx, dif_neg hy] at hxy
      exact absurd ⟨_, hxy⟩ hy
    · rw [dif_neg hx, dif_pos hy] at hxy
      exact absurd ⟨_, hxy.symm⟩ hx
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact hxy
  · obtain ⟨x, hx⟩ := hsurj (Cv M 0)
    rw [hf] at hx
    split_ifs at hx with h
    · have := hinj hx
      omega
    · exact h ⟨0, hx.symm⟩

def MM (N : ℕ) : Interp L0 (ULift.{u} (Fin (N + 2))) where
  func := fun {n} => match n with
    | 0 => fun m _ => ULift.up ⟨(show ℕ from m) % (N + 2), Nat.mod_lt _ (by omega)⟩
    | _ + 1 => fun s _ => Empty.elim s
  rel := fun r _ => Empty.elim r

theorem Cv_MM (N m : ℕ) :
    Cv (MM.{u} N) m = ULift.up ⟨m % (N + 2), Nat.mod_lt _ (by omega)⟩ := rfl

theorem notent (S : Finset (Formula L0 [])) (hS : ↑S ⊆ TT) : ¬ Entails.{u} (↑S) ONE := by
  classical
  let bnd : Formula L0 [] → ℕ := fun q =>
    if h : ∃ m n, m < n ∧ q = DIST m n then h.choose_spec.choose else 0
  obtain ⟨N, hN⟩ : ∃ N, ∀ q ∈ S, bnd q ≤ N := ⟨S.sup bnd, fun q hq => Finset.le_sup hq⟩
  intro hE
  have hall := hE (ULift.{u} (Fin (N + 2))) ⟨ULift.up ⟨0, by omega⟩⟩ (MM N) ?_
  · rw [one_iff] at hall
    have h01 := hall (ULift.up ⟨0, by omega⟩) (ULift.up ⟨1, by omega⟩)
    simp at h01
  · intro q hq
    rcases hS hq with rfl | hd
    · rw [fin_iff]
      intro f
      by_cases hinj : Function.Injective (fun x : ULift.{u} (Fin (N + 2)) => f (fun _ => x))
      · right
        exact Finite.injective_iff_surjective.mp hinj
      · left
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨x, y, hxy, hne⟩ := hinj
        exact ⟨x, y, hxy, psi_of_ne x y hne⟩
    · have hb : bnd q = hd.choose_spec.choose := dif_pos hd
      have hle := hN q hq
      have hspec := hd.choose_spec.choose_spec
      rw [hspec.2, dist_iff]
      apply psi_of_ne
      rw [Cv_MM, Cv_MM]
      intro heq
      have h2 := congrArg (fun z : ULift.{u} (Fin (N + 2)) => (z.down : ℕ)) heq
      simp only at h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      omega

end OMA.B464037

open OMA.S_mo_464037 OMA.B464037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464037.main) := by
  intro h
  obtain ⟨S, hS, hE⟩ := h L0 TT ONE ent
  exact notent S hS hE
