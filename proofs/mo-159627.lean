import OMAStatements.S_mo_159627
import Mathlib

open OMA.S_mo_159627 SimpleGraph

private lemma perm_zpow_invariant {α β : Type*} (π : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (π x) = f x) : ∀ (k : ℤ) (x : α), f ((π ^ k) x) = f x := by
  have hinv : ∀ x, f (π⁻¹ x) = f x := fun x => by
    have h1 := hf (π⁻¹ x)
    have h2 : π (π⁻¹ x) = x := by simp
    rw [h2] at h1
    exact h1.symm
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hf]
  | pred n ih =>
    intro x
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih, hinv]

private lemma sameCycle_map_eq {α β : Type*} {π : Equiv.Perm α} (f : α → β)
    (hf : ∀ x, f (π x) = f x) {x y : α} (h : π.SameCycle x y) : f x = f y := by
  rcases h with ⟨k, rfl⟩
  exact (perm_zpow_invariant π f hf k x).symm

private lemma card_cycles_eq_of_table {α : Type*} (π : Equiv.Perm α) (m : ℕ)
    (fid : α → Fin m) (rep : Fin m → α) (step : α → ℕ)
    (hinv : ∀ x, fid (π x) = fid x)
    (hrep : ∀ i, fid (rep i) = i)
    (hstep : ∀ x, (π ^ step x) (rep (fid x)) = x) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) = m := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid π) ≃ Fin m :=
    { toFun := Quotient.lift fid (fun _ _ h => sameCycle_map_eq fid hinv h)
      invFun := fun i => ⟦rep i⟧
      left_inv := fun q => Quotient.inductionOn q fun x => by
        apply Quotient.sound
        exact ⟨(step x : ℤ), by rw [zpow_natCast]; exact hstep x⟩
      right_inv := fun i => hrep i }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma isRotation_of_table {V : Type*} (K : SimpleGraph V) (σ : Equiv.Perm K.Dart)
    (d0 : V → K.Dart) (pos : K.Dart → ℕ)
    (hfst : ∀ d, (σ d).fst = d.fst)
    (hpos : ∀ d, (σ ^ pos d) (d0 d.fst) = d) :
    IsRotation K σ := by
  intro d d'
  constructor
  · intro h
    exact sameCycle_map_eq (fun x : K.Dart => x.fst) hfst h
  · intro h
    have h1 : σ.SameCycle (d0 d.fst) d := ⟨(pos d : ℤ), by rw [zpow_natCast]; exact hpos d⟩
    have h2 : σ.SameCycle (d0 d.fst) d' :=
      ⟨(pos d' : ℤ), by rw [zpow_natCast, h]; exact hpos d'⟩
    exact h1.symm.trans h2

private lemma card_cycles_mul_le_card {α : Type*} [Finite α] (π : Equiv.Perm α) (k : ℕ)
    (hno : ∀ (x : α) (m : ℕ), 0 < m → m < k → (π ^ m) x ≠ x) :
    k * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) ≤ Nat.card α := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  let f : Fin k × Q → α := fun p => (π ^ (p.1 : ℕ)) (Quotient.out p.2)
  have hf_inj : Function.Injective f := by
    intro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ heq
    dsimp only [f] at heq
    have hsc : π.SameCycle (Quotient.out q₁) (Quotient.out q₂) := by
      have h1 : π.SameCycle (Quotient.out q₁) ((π ^ (j₁ : ℕ)) (Quotient.out q₁)) :=
        ⟨(j₁ : ℤ), by rw [zpow_natCast]⟩
      have h2 : π.SameCycle (Quotient.out q₂) ((π ^ (j₂ : ℕ)) (Quotient.out q₂)) :=
        ⟨(j₂ : ℤ), by rw [zpow_natCast]⟩
      rw [heq] at h1
      exact h1.trans h2.symm
    have hq : q₁ = q₂ := by
      have h' : (⟦Quotient.out q₁⟧ : Q) = ⟦Quotient.out q₂⟧ := Quotient.sound hsc
      simpa using h'
    subst hq
    have hj : j₁ = j₂ := by
      apply Fin.ext
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | he | hgt
      · exfalso
        have hdiff : (π ^ (j₂.1 - j₁.1)) (Quotient.out q₁) = Quotient.out q₁ := by
          have hadd : j₁.1 + (j₂.1 - j₁.1) = j₂.1 := by omega
          have h1 : (π ^ j₁.1) ((π ^ (j₂.1 - j₁.1)) (Quotient.out q₁)) =
              (π ^ j₁.1) (Quotient.out q₁) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]
            exact heq.symm
          exact (π ^ j₁.1).injective h1
        exact hno (Quotient.out q₁) (j₂.1 - j₁.1) (by omega) (by omega) hdiff
      · exact he
      · exfalso
        have hdiff : (π ^ (j₁.1 - j₂.1)) (Quotient.out q₁) = Quotient.out q₁ := by
          have hadd : j₂.1 + (j₁.1 - j₂.1) = j₁.1 := by omega
          have h1 : (π ^ j₂.1) ((π ^ (j₁.1 - j₂.1)) (Quotient.out q₁)) =
              (π ^ j₂.1) (Quotient.out q₁) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]
            exact heq
          exact (π ^ j₂.1).injective h1
        exact hno (Quotient.out q₁) (j₁.1 - j₂.1) (by omega) (by omega) hdiff
    exact Prod.ext hj rfl
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_prod, Nat.card_fin] at hle
  exact hle

private lemma facePerm_ne_self {V : Type*} (K : SimpleGraph V) (σ : Equiv.Perm K.Dart)
    (hrot : IsRotation K σ) (d : K.Dart) : facePerm K σ d ≠ d := by
  intro h
  have hsc : σ.SameCycle d.symm d := ⟨1, by simpa [facePerm] using h⟩
  have hfst := (hrot d.symm d).mp hsc
  exact K.ne_of_adj d.adj hfst.symm

private lemma facePerm_sq_ne_self {V : Type*} (K : SimpleGraph V) (σ : Equiv.Perm K.Dart)
    (hrot : IsRotation K σ) (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ K.Adj v w₁ ∧ K.Adj v w₂)
    (d : K.Dart) : (facePerm K σ ^ 2) d ≠ d := by
  intro h
  let e : K.Dart := facePerm K σ d
  have he_fst : e.fst = d.snd := by
    have hsc : σ.SameCycle d.symm e := ⟨1, rfl⟩
    exact ((hrot d.symm e).mp hsc).symm
  have hd_eq : σ e.symm = d := by
    simpa [pow_two, e, facePerm] using h
  have hd_fst : d.fst = e.snd := by
    have hsc : σ.SameCycle e.symm d := ⟨1, by simpa using hd_eq⟩
    exact ((hrot e.symm d).mp hsc).symm
  have he_eq : e = d.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext he_fst hd_fst.symm
  have hfix : σ d.symm = d.symm := he_eq
  have hfix_inv : σ.symm d.symm = d.symm := σ.symm_apply_eq.mpr hfix.symm
  obtain ⟨w₁, w₂, hne, h1, h2⟩ := hdeg d.snd
  have hsc1 : σ.SameCycle d.symm ⟨(d.snd, w₁), h1⟩ := (hrot _ _).mpr rfl
  have hsc2 : σ.SameCycle d.symm ⟨(d.snd, w₂), h2⟩ := (hrot _ _).mpr rfl
  have hfix_all : ∀ x : K.Dart, σ.SameCycle d.symm x → x = d.symm := by
    rintro x ⟨k, rfl⟩
    have hprop := perm_zpow_invariant σ (fun y => y = d.symm)
      (fun y => propext ⟨fun hy => by rw [← hfix_inv, ← hy, Equiv.symm_apply_apply],
        fun hy => by rw [hy, hfix]⟩) k d.symm
    exact hprop.mpr rfl
  have hx1 := hfix_all ⟨(d.snd, w₁), h1⟩ hsc1
  have hx2 := hfix_all ⟨(d.snd, w₂), h2⟩ hsc2
  have heq12 : (⟨(d.snd, w₁), h1⟩ : K.Dart) = ⟨(d.snd, w₂), h2⟩ := hx1.trans hx2.symm
  exact hne (congrArg (fun x : K.Dart => x.snd) heq12)

private lemma facePerm_cube_ne_self_of_triangleFree {V : Type*} (K : SimpleGraph V)
    (σ : Equiv.Perm K.Dart) (hrot : IsRotation K σ)
    (htf : ∀ a b c : V, K.Adj a b → K.Adj b c → ¬ K.Adj c a)
    (d : K.Dart) : (facePerm K σ ^ 3) d ≠ d := by
  intro h
  let d₂ : K.Dart := facePerm K σ d
  let d₃ : K.Dart := facePerm K σ d₂
  have h12 : d₂.fst = d.snd := by
    have hsc : σ.SameCycle d.symm d₂ := ⟨1, rfl⟩
    exact ((hrot d.symm d₂).mp hsc).symm
  have h23 : d₃.fst = d₂.snd := by
    have hsc : σ.SameCycle d₂.symm d₃ := ⟨1, rfl⟩
    exact ((hrot d₂.symm d₃).mp hsc).symm
  have h31 : d.fst = d₃.snd := by
    have hstep : facePerm K σ d₃ = d := by
      simpa [pow_succ, pow_zero, d₂, d₃] using h
    have hsc : σ.SameCycle d₃.symm d := ⟨1, by simpa [facePerm] using hstep⟩
    exact ((hrot d₃.symm d).mp hsc).symm
  have ha1 : K.Adj d.fst d.snd := d.adj
  have ha2 : K.Adj d.snd d₂.snd := h12 ▸ d₂.adj
  have ha3 : K.Adj d₂.snd d.fst := by
    rw [h31, ← h23]
    exact d₃.adj
  exact htf d.fst d.snd d₂.snd ha1 ha2 ha3

private def iterStep {α : Type*} (step : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => step (iterStep step n x)

private lemma perm_pow_map {α β : Type*} (π : Equiv.Perm α) (proj : α → β) (step : β → β)
    (h : ∀ x, proj (π x) = step (proj x)) :
    ∀ (n : ℕ) (x : α), proj ((π ^ n) x) = iterStep step n (proj x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    rfl

/-! ### Explicit 9-vertex counterexample `G = K_5 ∪ K_{3,3}` -/

private def adjK5 (u v : Fin 9) : Prop :=
  u ≠ v ∧ u.val < 5 ∧ v.val < 5

private def adjK33 (u v : Fin 9) : Prop :=
  ((u.val = 0 ∨ u.val = 2 ∨ u.val = 5) ∧ 6 ≤ v.val) ∨
  ((v.val = 0 ∨ v.val = 2 ∨ v.val = 5) ∧ 6 ≤ u.val)

private instance : DecidableRel adjK5 := fun u v => by unfold adjK5; infer_instance
private instance : DecidableRel adjK33 := fun u v => by unfold adjK33; infer_instance

private def G9 : SimpleGraph (Fin 9) where
  Adj u v := adjK5 u v ∨ adjK33 u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hu, hv⟩ | (h | h)
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, _, _⟩ | (⟨hu, hu6⟩ | ⟨hu, hu6⟩)
    · exact hne rfl
    · omega
    · omega⟩

private instance : DecidableRel G9.Adj := fun u v => by
  change Decidable (adjK5 u v ∨ adjK33 u v); infer_instance

private def H1Sub : G9.Subgraph where
  verts := {v : Fin 9 | v.val < 5}
  Adj := adjK5
  adj_sub h := Or.inl h
  edge_vert h := h.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private def H2Sub : G9.Subgraph where
  verts := {v : Fin 9 | v.val = 0 ∨ v.val = 2 ∨ 5 ≤ v.val}
  Adj := adjK33
  adj_sub h := Or.inr h
  edge_vert h := by
    rcases h with ⟨hu, _⟩ | ⟨_, hu6⟩
    · rcases hu with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩

private instance : DecidablePred (· ∈ H1Sub.verts) := fun v => by
  change Decidable (v.val < 5); infer_instance

private instance : DecidablePred (· ∈ H2Sub.verts) := fun v => by
  change Decidable (v.val = 0 ∨ v.val = 2 ∨ 5 ≤ v.val); infer_instance

private instance : DecidableRel H1Sub.coe.Adj := fun u v => by
  change Decidable (adjK5 u.1 v.1); infer_instance

private instance : DecidableRel H2Sub.coe.Adj := fun u v => by
  change Decidable (adjK33 u.1 v.1); infer_instance

private lemma H1_H2_disjoint : Disjoint H1Sub.edgeSet H2Sub.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ u v =>
    have h1 : adjK5 u v := he1
    have h2 : adjK33 u v := he2
    rcases h1 with ⟨_, hu5, hv5⟩
    rcases h2 with ⟨_, hv6⟩ | ⟨_, hu6⟩ <;> omega

private lemma H1_H2_verts_inter : (H1Sub.verts ∩ H2Sub.verts).ncard ≤ 2 := by
  have heq : H1Sub.verts ∩ H2Sub.verts = ({(0 : Fin 9), (2 : Fin 9)} : Set (Fin 9)) := by
    ext v
    fin_cases v <;> simp [H1Sub, H2Sub]
  rw [heq]
  exact le_trans (Set.ncard_insert_le _ _) (by simp)

/-! ### Upper bound `genus G9 ≤ 1` -/

private def rotG9Next : Fin 9 → Fin 9 → Fin 9
  | 0, 6 => 7 | 0, 7 => 1 | 0, 1 => 8 | 0, 8 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 6
  | 1, 0 => 2 | 1, 2 => 4 | 1, 4 => 3 | 1, 3 => 0
  | 2, 0 => 6 | 2, 6 => 4 | 2, 4 => 1 | 2, 1 => 7 | 2, 7 => 8 | 2, 8 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 4 | 3, 4 => 0
  | 4, 0 => 3 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 6 => 8 | 5, 8 => 7 | 5, 7 => 6
  | 6, 5 => 0 | 6, 0 => 2 | 6, 2 => 5
  | 7, 5 => 2 | 7, 2 => 0 | 7, 0 => 5
  | 8, 5 => 0 | 8, 0 => 2 | 8, 2 => 5
  | _, v => v

private def rotG9Prev : Fin 9 → Fin 9 → Fin 9
  | 0, 7 => 6 | 0, 1 => 7 | 0, 8 => 1 | 0, 2 => 8 | 0, 3 => 2 | 0, 4 => 3 | 0, 6 => 4
  | 1, 2 => 0 | 1, 4 => 2 | 1, 3 => 4 | 1, 0 => 3
  | 2, 6 => 0 | 2, 4 => 6 | 2, 1 => 4 | 2, 7 => 1 | 2, 8 => 7 | 2, 3 => 8 | 2, 0 => 3
  | 3, 2 => 0 | 3, 1 => 2 | 3, 4 => 1 | 3, 0 => 4
  | 4, 3 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, 0 => 2
  | 5, 8 => 6 | 5, 7 => 8 | 5, 6 => 7
  | 6, 0 => 5 | 6, 2 => 0 | 6, 5 => 2
  | 7, 2 => 5 | 7, 0 => 2 | 7, 5 => 0
  | 8, 0 => 5 | 8, 2 => 0 | 8, 5 => 2
  | _, v => v

private lemma rotG9Next_adj : ∀ u v : Fin 9, G9.Adj u v → G9.Adj u (rotG9Next u v) := by
  decide

private lemma rotG9Prev_adj : ∀ u v : Fin 9, G9.Adj u v → G9.Adj u (rotG9Prev u v) := by
  decide

private lemma rotG9Prev_next : ∀ u v : Fin 9, G9.Adj u v → rotG9Prev u (rotG9Next u v) = v := by
  decide

private lemma rotG9Next_prev : ∀ u v : Fin 9, G9.Adj u v → rotG9Next u (rotG9Prev u v) = v := by
  decide

private def σG9 : Equiv.Perm G9.Dart where
  toFun d := ⟨(d.fst, rotG9Next d.fst d.snd), rotG9Next_adj d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, rotG9Prev d.fst d.snd), rotG9Prev_adj d.fst d.snd d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (rotG9Prev_next d.fst d.snd d.adj))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (rotG9Next_prev d.fst d.snd d.adj))

private def firstNbrG9 : Fin 9 → Fin 9
  | 0 => 6 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 6 | 6 => 5 | 7 => 5 | 8 => 5

private def posG9 : Fin 9 → Fin 9 → ℕ
  | 0, 6 => 0 | 0, 7 => 1 | 0, 1 => 2 | 0, 8 => 3 | 0, 2 => 4 | 0, 3 => 5 | 0, 4 => 6
  | 1, 0 => 0 | 1, 2 => 1 | 1, 4 => 2 | 1, 3 => 3
  | 2, 0 => 0 | 2, 6 => 1 | 2, 4 => 2 | 2, 1 => 3 | 2, 7 => 4 | 2, 8 => 5 | 2, 3 => 6
  | 3, 0 => 0 | 3, 2 => 1 | 3, 1 => 2 | 3, 4 => 3
  | 4, 0 => 0 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 3
  | 5, 6 => 0 | 5, 8 => 1 | 5, 7 => 2
  | 6, 5 => 0 | 6, 0 => 1 | 6, 2 => 2
  | 7, 5 => 0 | 7, 2 => 1 | 7, 0 => 2
  | 8, 5 => 0 | 8, 0 => 1 | 8, 2 => 2
  | _, _ => 0

private lemma isRotation_σG9 : IsRotation G9 σG9 := by
  have hfirst : ∀ v : Fin 9, G9.Adj v (firstNbrG9 v) := by decide
  have hiter : ∀ u v : Fin 9, G9.Adj u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.1, rotG9Next p.1 p.2)) (posG9 u v) (u, firstNbrG9 u) = (u, v) := by
    decide
  refine isRotation_of_table G9 σG9
    (fun v => ⟨(v, firstNbrG9 v), hfirst v⟩)
    (fun d => posG9 d.fst d.snd)
    (fun _ => rfl)
    (fun d => ?_)
  apply SimpleGraph.Dart.ext
  rw [perm_pow_map σG9 (fun x : G9.Dart => x.toProd) (fun p => (p.1, rotG9Next p.1 p.2)) (fun _ => rfl)]
  exact hiter d.fst d.snd d.adj

private def faceIdG9 : Fin 9 → Fin 9 → Fin 10
  | 0, 6 => 0 | 6, 2 => 0 | 2, 4 => 0 | 4, 0 => 0
  | 0, 7 => 1 | 7, 5 => 1 | 5, 6 => 1 | 6, 0 => 1
  | 0, 1 => 2 | 1, 2 => 2 | 2, 7 => 2 | 7, 0 => 2
  | 0, 8 => 3 | 8, 2 => 3 | 2, 3 => 3 | 3, 1 => 3 | 1, 0 => 3
  | 0, 2 => 4 | 2, 6 => 4 | 6, 5 => 4 | 5, 8 => 4 | 8, 0 => 4
  | 0, 3 => 5 | 3, 2 => 5 | 2, 0 => 5
  | 0, 4 => 6 | 4, 3 => 6 | 3, 0 => 6
  | 1, 4 => 7 | 4, 2 => 7 | 2, 1 => 7
  | 1, 3 => 8 | 3, 4 => 8 | 4, 1 => 8
  | 2, 8 => 9 | 8, 5 => 9 | 5, 7 => 9 | 7, 2 => 9
  | _, _ => 0

private def faceStepG9 : Fin 9 → Fin 9 → ℕ
  | 0, 6 => 0 | 6, 2 => 1 | 2, 4 => 2 | 4, 0 => 3
  | 0, 7 => 0 | 7, 5 => 1 | 5, 6 => 2 | 6, 0 => 3
  | 0, 1 => 0 | 1, 2 => 1 | 2, 7 => 2 | 7, 0 => 3
  | 0, 8 => 0 | 8, 2 => 1 | 2, 3 => 2 | 3, 1 => 3 | 1, 0 => 4
  | 0, 2 => 0 | 2, 6 => 1 | 6, 5 => 2 | 5, 8 => 3 | 8, 0 => 4
  | 0, 3 => 0 | 3, 2 => 1 | 2, 0 => 2
  | 0, 4 => 0 | 4, 3 => 1 | 3, 0 => 2
  | 1, 4 => 0 | 4, 2 => 1 | 2, 1 => 2
  | 1, 3 => 0 | 3, 4 => 1 | 4, 1 => 2
  | 2, 8 => 0 | 8, 5 => 1 | 5, 7 => 2 | 7, 2 => 3
  | _, _ => 0

private def faceRepPairG9 : Fin 10 → Fin 9 × Fin 9
  | 0 => (0, 6) | 1 => (0, 7) | 2 => (0, 1) | 3 => (0, 8) | 4 => (0, 2)
  | 5 => (0, 3) | 6 => (0, 4) | 7 => (1, 4) | 8 => (1, 3) | 9 => (2, 8)

private lemma numFaces_G9 : numFaces G9 σG9 = 10 := by
  have hfirst : ∀ v : Fin 9, G9.Adj v (firstNbrG9 v) := by decide
  have hrep_adj : ∀ i : Fin 10, G9.Adj (faceRepPairG9 i).1 (faceRepPairG9 i).2 := by decide
  have hinv_tab : ∀ u v : Fin 9, G9.Adj u v → faceIdG9 v (rotG9Next v u) = faceIdG9 u v := by decide
  have hrep_tab : ∀ i : Fin 10, faceIdG9 (faceRepPairG9 i).1 (faceRepPairG9 i).2 = i := by decide
  have hstep_tab : ∀ u v : Fin 9, G9.Adj u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.2, rotG9Next p.2 p.1)) (faceStepG9 u v)
        (faceRepPairG9 (faceIdG9 u v)) = (u, v) := by decide
  unfold numFaces
  have hiso : ({v : Fin 9 | ∀ w : Fin 9, ¬ G9.Adj v w} : Set (Fin 9)) = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact ⟨firstNbrG9 v, hfirst v⟩
  rw [hiso, Set.ncard_empty, add_zero]
  refine card_cycles_eq_of_table (facePerm G9 σG9) 10
    (fun d => faceIdG9 d.fst d.snd)
    (fun i => ⟨faceRepPairG9 i, hrep_adj i⟩)
    (fun d => faceStepG9 d.fst d.snd)
    (fun d => hinv_tab d.fst d.snd d.adj)
    hrep_tab
    (fun d => ?_)
  apply SimpleGraph.Dart.ext
  rw [perm_pow_map (facePerm G9 σG9) (fun x : G9.Dart => x.toProd)
    (fun p => (p.2, rotG9Next p.2 p.1)) (fun _ => rfl)]
  exact hstep_tab d.fst d.snd d.adj

private lemma G9_connected : G9.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : Fin 9, G9.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (6 : Fin 9)) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

private def edgesG9 : Finset (Sym2 (Fin 9)) :=
  {s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4),
   s(0,6), s(0,7), s(0,8), s(2,6), s(2,7), s(2,8), s(5,6), s(5,7), s(5,8)}

private lemma G9_edgeSet_ncard : G9.edgeSet.ncard = 19 := by
  have heq : G9.edgeSet = (edgesG9 : Set (Sym2 (Fin 9))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      change G9.Adj u v ↔ s(u, v) ∈ edgesG9
      revert u v; decide
  rw [heq, Set.ncard_coe_finset]
  decide

private lemma card_connectedComponent_of_connected {V : Type*} {K : SimpleGraph V}
    (hconn : K.Connected) (v₀ : V) : Nat.card K.ConnectedComponent = 1 := by
  let e : K.ConnectedComponent ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => K.connectedComponentMk v₀
      left_inv := fun c => c.ind fun v =>
        ConnectedComponent.eq.mpr (hconn.preconnected v₀ v)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

private lemma genus_G9_le_one : genus G9 ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨σG9, isRotation_σG9, ?_⟩
  have hcomp : Nat.card G9.ConnectedComponent = 1 :=
    card_connectedComponent_of_connected G9_connected 0
  rw [Nat.card_fin, G9_edgeSet_ncard, numFaces_G9, hcomp]
  norm_num

/-! ### Lower bound `1 ≤ genus H1Sub.coe` (`K_5`) -/

private def rotK5Next : Fin 9 → Fin 9 → Fin 9
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 1
  | 1, 0 => 2 | 1, 2 => 4 | 1, 4 => 3 | 1, 3 => 0
  | 2, 0 => 4 | 2, 4 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 4 | 3, 4 => 0
  | 4, 0 => 3 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 0
  | _, v => v

private def rotK5Prev : Fin 9 → Fin 9 → Fin 9
  | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 1 => 4
  | 1, 2 => 0 | 1, 4 => 2 | 1, 3 => 4 | 1, 0 => 3
  | 2, 4 => 0 | 2, 1 => 4 | 2, 3 => 1 | 2, 0 => 3
  | 3, 2 => 0 | 3, 1 => 2 | 3, 4 => 1 | 3, 0 => 4
  | 4, 3 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, 0 => 2
  | _, v => v

private lemma rotK5Next_adj : ∀ u v : Fin 9, adjK5 u v → adjK5 u (rotK5Next u v) := by decide
private lemma rotK5Prev_adj : ∀ u v : Fin 9, adjK5 u v → adjK5 u (rotK5Prev u v) := by decide
private lemma rotK5Prev_next : ∀ u v : Fin 9, adjK5 u v → rotK5Prev u (rotK5Next u v) = v := by decide
private lemma rotK5Next_prev : ∀ u v : Fin 9, adjK5 u v → rotK5Next u (rotK5Prev u v) = v := by decide

private def σK5 : Equiv.Perm H1Sub.coe.Dart where
  toFun d := ⟨(d.fst, ⟨rotK5Next d.fst.1 d.snd.1, (rotK5Next_adj d.fst.1 d.snd.1 d.adj).2.2⟩),
    rotK5Next_adj d.fst.1 d.snd.1 d.adj⟩
  invFun d := ⟨(d.fst, ⟨rotK5Prev d.fst.1 d.snd.1, (rotK5Prev_adj d.fst.1 d.snd.1 d.adj).2.2⟩),
    rotK5Prev_adj d.fst.1 d.snd.1 d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Subtype.ext (rotK5Prev_next d.fst.1 d.snd.1 d.adj)))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Subtype.ext (rotK5Next_prev d.fst.1 d.snd.1 d.adj)))

private def firstNbrK5 : Fin 9 → Fin 9
  | 0 => 1 | _ => 0

private def posK5 : Fin 9 → Fin 9 → ℕ
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 0 | 1, 2 => 1 | 1, 4 => 2 | 1, 3 => 3
  | 2, 0 => 0 | 2, 4 => 1 | 2, 1 => 2 | 2, 3 => 3
  | 3, 0 => 0 | 3, 2 => 1 | 3, 1 => 2 | 3, 4 => 3
  | 4, 0 => 0 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 3
  | _, _ => 0

private lemma isRotation_σK5 : IsRotation H1Sub.coe σK5 := by
  have hfirst : ∀ u : Fin 9, u ∈ H1Sub.verts → adjK5 u (firstNbrK5 u) := by decide
  have hiter : ∀ u v : Fin 9, adjK5 u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.1, rotK5Next p.1 p.2)) (posK5 u v) (u, firstNbrK5 u) = (u, v) := by
    decide
  refine isRotation_of_table H1Sub.coe σK5
    (fun v => ⟨(v, ⟨firstNbrK5 v.1, (hfirst v.1 v.2).2.2⟩), hfirst v.1 v.2⟩)
    (fun d => posK5 d.fst.1 d.snd.1)
    (fun _ => rfl)
    (fun d => ?_)
  have hval := perm_pow_map σK5 (fun x : H1Sub.coe.Dart => (x.fst.1, x.snd.1))
    (fun p => (p.1, rotK5Next p.1 p.2)) (fun _ => rfl) (posK5 d.fst.1 d.snd.1)
    ⟨(d.fst, ⟨firstNbrK5 d.fst.1, (hfirst d.fst.1 d.fst.2).2.2⟩), hfirst d.fst.1 d.fst.2⟩
  have hpair := hval.trans (hiter d.fst.1 d.snd.1 d.adj)
  apply SimpleGraph.Dart.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))

private def faceIdK5 : Fin 9 → Fin 9 → Fin 5
  | 0, 1 => 0 | 1, 2 => 0 | 2, 3 => 0 | 3, 1 => 0 | 1, 0 => 0 | 0, 2 => 0 | 2, 4 => 0 | 4, 0 => 0
  | 0, 3 => 1 | 3, 2 => 1 | 2, 0 => 1
  | 0, 4 => 2 | 4, 3 => 2 | 3, 0 => 2
  | 1, 4 => 3 | 4, 2 => 3 | 2, 1 => 3
  | 1, 3 => 4 | 3, 4 => 4 | 4, 1 => 4
  | _, _ => 0

private def faceStepK5 : Fin 9 → Fin 9 → ℕ
  | 0, 1 => 0 | 1, 2 => 1 | 2, 3 => 2 | 3, 1 => 3 | 1, 0 => 4 | 0, 2 => 5 | 2, 4 => 6 | 4, 0 => 7
  | 0, 3 => 0 | 3, 2 => 1 | 2, 0 => 2
  | 0, 4 => 0 | 4, 3 => 1 | 3, 0 => 2
  | 1, 4 => 0 | 4, 2 => 1 | 2, 1 => 2
  | 1, 3 => 0 | 3, 4 => 1 | 4, 1 => 2
  | _, _ => 0

private def faceRepPairK5 : Fin 5 → Fin 9 × Fin 9
  | 0 => (0, 1) | 1 => (0, 3) | 2 => (0, 4) | 3 => (1, 4) | 4 => (1, 3)

private lemma H1_iso_empty : ({v : H1Sub.verts | ∀ w : H1Sub.verts, ¬ H1Sub.coe.Adj v w} : Set _) = ∅ := by
  have hfirst : ∀ u : Fin 9, u ∈ H1Sub.verts → adjK5 u (firstNbrK5 u) := by decide
  ext ⟨u, hu⟩
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨⟨firstNbrK5 u, (hfirst u hu).2.2⟩, hfirst u hu⟩

private lemma numFaces_K5 : numFaces H1Sub.coe σK5 = 5 := by
  have hrep_adj : ∀ i : Fin 5, adjK5 (faceRepPairK5 i).1 (faceRepPairK5 i).2 := by decide
  have hinv_tab : ∀ u v : Fin 9, adjK5 u v → faceIdK5 v (rotK5Next v u) = faceIdK5 u v := by decide
  have hrep_tab : ∀ i : Fin 5, faceIdK5 (faceRepPairK5 i).1 (faceRepPairK5 i).2 = i := by decide
  have hstep_tab : ∀ u v : Fin 9, adjK5 u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.2, rotK5Next p.2 p.1)) (faceStepK5 u v)
        (faceRepPairK5 (faceIdK5 u v)) = (u, v) := by decide
  unfold numFaces
  rw [H1_iso_empty, Set.ncard_empty, add_zero]
  refine card_cycles_eq_of_table (facePerm H1Sub.coe σK5) 5
    (fun d => faceIdK5 d.fst.1 d.snd.1)
    (fun i => ⟨(⟨(faceRepPairK5 i).1, (hrep_adj i).2.1⟩,
      ⟨(faceRepPairK5 i).2, (hrep_adj i).2.2⟩), hrep_adj i⟩)
    (fun d => faceStepK5 d.fst.1 d.snd.1)
    (fun d => hinv_tab d.fst.1 d.snd.1 d.adj)
    hrep_tab
    (fun d => ?_)
  have hval := perm_pow_map (facePerm H1Sub.coe σK5) (fun x : H1Sub.coe.Dart => (x.fst.1, x.snd.1))
    (fun p => (p.2, rotK5Next p.2 p.1)) (fun _ => rfl) (faceStepK5 d.fst.1 d.snd.1)
    ⟨(⟨(faceRepPairK5 (faceIdK5 d.fst.1 d.snd.1)).1, (hrep_adj _).2.1⟩,
      ⟨(faceRepPairK5 (faceIdK5 d.fst.1 d.snd.1)).2, (hrep_adj _).2.2⟩), hrep_adj _⟩
  have hpair := hval.trans (hstep_tab d.fst.1 d.snd.1 d.adj)
  apply SimpleGraph.Dart.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))

private lemma H1_card_verts : Nat.card H1Sub.verts = 5 := by
  let e : H1Sub.verts ≃ Fin 5 :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun i => ⟨⟨i.1, by omega⟩, i.2⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma H1_card_darts : Nat.card H1Sub.coe.Dart = 20 := by
  let S : Finset (Fin 9 × Fin 9) := Finset.univ.filter fun p => adjK5 p.1 p.2
  let e : H1Sub.coe.Dart ≃ S :=
    { toFun := fun d => ⟨(d.fst.1, d.snd.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩⟩
      invFun := fun p =>
        have h : adjK5 p.1.1 p.1.2 := (Finset.mem_filter.mp p.2).2
        ⟨(⟨p.1.1, h.2.1⟩, ⟨p.1.2, h.2.2⟩), h⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

private def edgesK5 : Finset (Sym2 (Fin 9)) :=
  {s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4)}

private lemma H1_card_edges : H1Sub.coe.edgeSet.ncard = 10 := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : H1Sub.verts → Fin 9)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective H1Sub.coe.edgeSet hinj]
  have himg : Sym2.map (Subtype.val : H1Sub.verts → Fin 9) '' H1Sub.coe.edgeSet =
      (edgesK5 : Set (Sym2 (Fin 9))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : adjK5 a.1 b.1 := he'
          have hpair : s(a.1, b.1) = s(u, v) := by simpa using heq
          have huv : adjK5 u v := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact ⟨hab.1.symm, hab.2.2, hab.2.1⟩
          have hdec : ∀ x y : Fin 9, adjK5 x y → s(x, y) ∈ edgesK5 := by decide
          exact hdec u v huv
      · intro hmem
        have huv : adjK5 u v := by
          have h : s(u, v) ∈ edgesK5 := hmem
          revert u v h; decide
        exact ⟨s(⟨u, huv.2.1⟩, ⟨v, huv.2.2⟩), huv, rfl⟩
  rw [himg, Set.ncard_coe_finset]
  decide

private lemma H1_connected : H1Sub.coe.Connected := by
  haveI : Nonempty H1Sub.verts := ⟨⟨0, by decide⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact Adj.reachable ⟨huv, hu, hv⟩

private lemma one_le_genus_H1 : 1 ≤ genus H1Sub.coe := by
  have hcomp : Nat.card H1Sub.coe.ConnectedComponent = 1 :=
    card_connectedComponent_of_connected H1_connected ⟨0, by decide⟩
  have hne : ({g : ℕ | ∃ σ : Equiv.Perm H1Sub.coe.Dart, IsRotation H1Sub.coe σ ∧
      (Nat.card H1Sub.verts : ℤ) - (H1Sub.coe.edgeSet.ncard : ℤ) + (numFaces H1Sub.coe σ : ℤ) =
        2 * (Nat.card H1Sub.coe.ConnectedComponent : ℤ) - 2 * (g : ℤ)} : Set ℕ).Nonempty := by
    refine ⟨1, σK5, isRotation_σK5, ?_⟩
    rw [H1_card_verts, H1_card_edges, numFaces_K5, hcomp]
    norm_num
  refine le_csInf hne ?_
  rintro g ⟨σ, hrot, heuler⟩
  have hdeg : ∀ v : H1Sub.verts, ∃ w₁ w₂ : H1Sub.verts,
      w₁ ≠ w₂ ∧ H1Sub.coe.Adj v w₁ ∧ H1Sub.coe.Adj v w₂ := by
    rintro ⟨u, hu⟩
    fin_cases u
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by change adjK5 0 1; decide, by change adjK5 0 2; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by change adjK5 1 0; decide, by change adjK5 1 2; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by change adjK5 2 0; decide, by change adjK5 2 1; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by change adjK5 3 0; decide, by change adjK5 3 1; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by change adjK5 4 0; decide, by change adjK5 4 1; decide⟩
    all_goals (exfalso; revert hu; decide)
  have hle3 : 3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm H1Sub.coe σ))) ≤ 20 := by
    rw [← H1_card_darts]
    refine card_cycles_mul_le_card (facePerm H1Sub.coe σ) 3 fun d m hm1 hm3 => ?_
    interval_cases m
    · simpa using facePerm_ne_self H1Sub.coe σ hrot d
    · exact facePerm_sq_ne_self H1Sub.coe σ hrot hdeg d
  have hF : numFaces H1Sub.coe σ ≤ 6 := by
    unfold numFaces
    rw [H1_iso_empty, Set.ncard_empty, add_zero]
    omega
  rw [H1_card_verts, H1_card_edges, hcomp] at heuler
  omega

/-! ### Lower bound `1 ≤ genus H2Sub.coe` (`K_{3,3}`) -/

private def rotK33Next : Fin 9 → Fin 9 → Fin 9
  | 0, 6 => 7 | 0, 7 => 8 | 0, 8 => 6
  | 2, 6 => 8 | 2, 8 => 7 | 2, 7 => 6
  | 5, 6 => 7 | 5, 7 => 8 | 5, 8 => 6
  | 6, 0 => 2 | 6, 2 => 5 | 6, 5 => 0
  | 7, 0 => 5 | 7, 5 => 2 | 7, 2 => 0
  | 8, 0 => 2 | 8, 2 => 5 | 8, 5 => 0
  | _, v => v

private def rotK33Prev : Fin 9 → Fin 9 → Fin 9
  | 0, 7 => 6 | 0, 8 => 7 | 0, 6 => 8
  | 2, 8 => 6 | 2, 7 => 8 | 2, 6 => 7
  | 5, 7 => 6 | 5, 8 => 7 | 5, 6 => 8
  | 6, 2 => 0 | 6, 5 => 2 | 6, 0 => 5
  | 7, 5 => 0 | 7, 2 => 5 | 7, 0 => 2
  | 8, 2 => 0 | 8, 5 => 2 | 8, 0 => 5
  | _, v => v

private lemma rotK33Next_adj : ∀ u v : Fin 9, adjK33 u v → adjK33 u (rotK33Next u v) := by decide
private lemma rotK33Prev_adj : ∀ u v : Fin 9, adjK33 u v → adjK33 u (rotK33Prev u v) := by decide
private lemma rotK33Prev_next : ∀ u v : Fin 9, adjK33 u v → rotK33Prev u (rotK33Next u v) = v := by decide
private lemma rotK33Next_prev : ∀ u v : Fin 9, adjK33 u v → rotK33Next u (rotK33Prev u v) = v := by decide
private lemma adjK33_mem_left : ∀ u v : Fin 9, adjK33 u v → u ∈ H2Sub.verts := by decide
private lemma adjK33_mem_right : ∀ u v : Fin 9, adjK33 u v → v ∈ H2Sub.verts := by decide

private def σK33 : Equiv.Perm H2Sub.coe.Dart where
  toFun d := ⟨(d.fst, ⟨rotK33Next d.fst.1 d.snd.1, adjK33_mem_right _ _ (rotK33Next_adj _ _ d.adj)⟩),
    rotK33Next_adj d.fst.1 d.snd.1 d.adj⟩
  invFun d := ⟨(d.fst, ⟨rotK33Prev d.fst.1 d.snd.1, adjK33_mem_right _ _ (rotK33Prev_adj _ _ d.adj)⟩),
    rotK33Prev_adj d.fst.1 d.snd.1 d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Subtype.ext (rotK33Prev_next d.fst.1 d.snd.1 d.adj)))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Subtype.ext (rotK33Next_prev d.fst.1 d.snd.1 d.adj)))

private def firstNbrK33 : Fin 9 → Fin 9
  | 0 => 6 | 2 => 6 | 5 => 6 | _ => 0

private def posK33 : Fin 9 → Fin 9 → ℕ
  | 0, 6 => 0 | 0, 7 => 1 | 0, 8 => 2
  | 2, 6 => 0 | 2, 8 => 1 | 2, 7 => 2
  | 5, 6 => 0 | 5, 7 => 1 | 5, 8 => 2
  | 6, 0 => 0 | 6, 2 => 1 | 6, 5 => 2
  | 7, 0 => 0 | 7, 5 => 1 | 7, 2 => 2
  | 8, 0 => 0 | 8, 2 => 1 | 8, 5 => 2
  | _, _ => 0

private lemma isRotation_σK33 : IsRotation H2Sub.coe σK33 := by
  have hfirst : ∀ u : Fin 9, u ∈ H2Sub.verts → adjK33 u (firstNbrK33 u) := by decide
  have hiter : ∀ u v : Fin 9, adjK33 u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.1, rotK33Next p.1 p.2)) (posK33 u v) (u, firstNbrK33 u) = (u, v) := by
    decide
  refine isRotation_of_table H2Sub.coe σK33
    (fun v => ⟨(v, ⟨firstNbrK33 v.1, adjK33_mem_right _ _ (hfirst v.1 v.2)⟩), hfirst v.1 v.2⟩)
    (fun d => posK33 d.fst.1 d.snd.1)
    (fun _ => rfl)
    (fun d => ?_)
  have hval := perm_pow_map σK33 (fun x : H2Sub.coe.Dart => (x.fst.1, x.snd.1))
    (fun p => (p.1, rotK33Next p.1 p.2)) (fun _ => rfl) (posK33 d.fst.1 d.snd.1)
    ⟨(d.fst, ⟨firstNbrK33 d.fst.1, adjK33_mem_right _ _ (hfirst d.fst.1 d.fst.2)⟩), hfirst d.fst.1 d.fst.2⟩
  have hpair := hval.trans (hiter d.fst.1 d.snd.1 d.adj)
  apply SimpleGraph.Dart.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))

private def faceIdK33 : Fin 9 → Fin 9 → Fin 3
  | 0, 6 => 0 | 6, 2 => 0 | 2, 8 => 0 | 8, 5 => 0 | 5, 6 => 0
  | 6, 0 => 0 | 0, 7 => 0 | 7, 5 => 0 | 5, 8 => 0 | 8, 0 => 0
  | 0, 8 => 1 | 8, 2 => 1 | 2, 7 => 1 | 7, 0 => 1
  | 2, 6 => 2 | 6, 5 => 2 | 5, 7 => 2 | 7, 2 => 2
  | _, _ => 0

private def faceStepK33 : Fin 9 → Fin 9 → ℕ
  | 0, 6 => 0 | 6, 2 => 1 | 2, 8 => 2 | 8, 5 => 3 | 5, 6 => 4
  | 6, 0 => 5 | 0, 7 => 6 | 7, 5 => 7 | 5, 8 => 8 | 8, 0 => 9
  | 0, 8 => 0 | 8, 2 => 1 | 2, 7 => 2 | 7, 0 => 3
  | 2, 6 => 0 | 6, 5 => 1 | 5, 7 => 2 | 7, 2 => 3
  | _, _ => 0

private def faceRepPairK33 : Fin 3 → Fin 9 × Fin 9
  | 0 => (0, 6) | 1 => (0, 8) | 2 => (2, 6)

private lemma H2_iso_empty : ({v : H2Sub.verts | ∀ w : H2Sub.verts, ¬ H2Sub.coe.Adj v w} : Set _) = ∅ := by
  have hfirst : ∀ u : Fin 9, u ∈ H2Sub.verts → adjK33 u (firstNbrK33 u) := by decide
  ext ⟨u, hu⟩
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨⟨firstNbrK33 u, adjK33_mem_right _ _ (hfirst u hu)⟩, hfirst u hu⟩

private lemma numFaces_K33 : numFaces H2Sub.coe σK33 = 3 := by
  have hrep_adj : ∀ i : Fin 3, adjK33 (faceRepPairK33 i).1 (faceRepPairK33 i).2 := by decide
  have hinv_tab : ∀ u v : Fin 9, adjK33 u v → faceIdK33 v (rotK33Next v u) = faceIdK33 u v := by decide
  have hrep_tab : ∀ i : Fin 3, faceIdK33 (faceRepPairK33 i).1 (faceRepPairK33 i).2 = i := by decide
  have hstep_tab : ∀ u v : Fin 9, adjK33 u v →
      iterStep (fun p : Fin 9 × Fin 9 => (p.2, rotK33Next p.2 p.1)) (faceStepK33 u v)
        (faceRepPairK33 (faceIdK33 u v)) = (u, v) := by decide
  unfold numFaces
  rw [H2_iso_empty, Set.ncard_empty, add_zero]
  refine card_cycles_eq_of_table (facePerm H2Sub.coe σK33) 3
    (fun d => faceIdK33 d.fst.1 d.snd.1)
    (fun i => ⟨(⟨(faceRepPairK33 i).1, adjK33_mem_left _ _ (hrep_adj i)⟩,
      ⟨(faceRepPairK33 i).2, adjK33_mem_right _ _ (hrep_adj i)⟩), hrep_adj i⟩)
    (fun d => faceStepK33 d.fst.1 d.snd.1)
    (fun d => hinv_tab d.fst.1 d.snd.1 d.adj)
    hrep_tab
    (fun d => ?_)
  have hval := perm_pow_map (facePerm H2Sub.coe σK33) (fun x : H2Sub.coe.Dart => (x.fst.1, x.snd.1))
    (fun p => (p.2, rotK33Next p.2 p.1)) (fun _ => rfl) (faceStepK33 d.fst.1 d.snd.1)
    ⟨(⟨(faceRepPairK33 (faceIdK33 d.fst.1 d.snd.1)).1, adjK33_mem_left _ _ (hrep_adj _)⟩,
      ⟨(faceRepPairK33 (faceIdK33 d.fst.1 d.snd.1)).2, adjK33_mem_right _ _ (hrep_adj _)⟩), hrep_adj _⟩
  have hpair := hval.trans (hstep_tab d.fst.1 d.snd.1 d.adj)
  apply SimpleGraph.Dart.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))

private lemma H2_card_verts : Nat.card H2Sub.verts = 6 := by
  let S : Finset (Fin 9) := Finset.univ.filter (· ∈ H2Sub.verts)
  let e : H2Sub.verts ≃ S :=
    { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
      invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

private lemma H2_card_darts : Nat.card H2Sub.coe.Dart = 18 := by
  let S : Finset (Fin 9 × Fin 9) := Finset.univ.filter fun p => adjK33 p.1 p.2
  let e : H2Sub.coe.Dart ≃ S :=
    { toFun := fun d => ⟨(d.fst.1, d.snd.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩⟩
      invFun := fun p =>
        have h : adjK33 p.1.1 p.1.2 := (Finset.mem_filter.mp p.2).2
        ⟨(⟨p.1.1, adjK33_mem_left _ _ h⟩, ⟨p.1.2, adjK33_mem_right _ _ h⟩), h⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

private def edgesK33 : Finset (Sym2 (Fin 9)) :=
  {s(0,6), s(0,7), s(0,8), s(2,6), s(2,7), s(2,8), s(5,6), s(5,7), s(5,8)}

private lemma H2_card_edges : H2Sub.coe.edgeSet.ncard = 9 := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : H2Sub.verts → Fin 9)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective H2Sub.coe.edgeSet hinj]
  have himg : Sym2.map (Subtype.val : H2Sub.verts → Fin 9) '' H2Sub.coe.edgeSet =
      (edgesK33 : Set (Sym2 (Fin 9))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : adjK33 a.1 b.1 := he'
          have hpair : s(a.1, b.1) = s(u, v) := by simpa using heq
          have huv : adjK33 u v := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · rcases hab with h | h
              · exact Or.inr h
              · exact Or.inl h
          have hdec : ∀ x y : Fin 9, adjK33 x y → s(x, y) ∈ edgesK33 := by decide
          exact hdec u v huv
      · intro hmem
        have huv : adjK33 u v := by
          have h : s(u, v) ∈ edgesK33 := hmem
          revert u v h; decide
        exact ⟨s(⟨u, adjK33_mem_left _ _ huv⟩, ⟨v, adjK33_mem_right _ _ huv⟩), huv, rfl⟩
  rw [himg, Set.ncard_coe_finset]
  decide

private lemma H2_connected : H2Sub.coe.Connected := by
  haveI : Nonempty H2Sub.verts := ⟨⟨0, by decide⟩⟩
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : H2Sub.verts, H2Sub.coe.Reachable ⟨0, by decide⟩ x := by
    rintro ⟨x, hx⟩
    fin_cases x
    · exact Reachable.refl _
    · exfalso; revert hx; decide
    · exact (Adj.reachable (v := ⟨6, by decide⟩) (by change adjK33 0 6; decide)).trans
        (Adj.reachable (by change adjK33 6 2; decide))
    · exfalso; revert hx; decide
    · exfalso; revert hx; decide
    · exact (Adj.reachable (v := ⟨6, by decide⟩) (by change adjK33 0 6; decide)).trans
        (Adj.reachable (by change adjK33 6 5; decide))
    · exact Adj.reachable (by change adjK33 0 6; decide)
    · exact Adj.reachable (by change adjK33 0 7; decide)
    · exact Adj.reachable (by change adjK33 0 8; decide)
  exact (h0 u).symm.trans (h0 v)

private lemma one_le_genus_H2 : 1 ≤ genus H2Sub.coe := by
  have hcomp : Nat.card H2Sub.coe.ConnectedComponent = 1 :=
    card_connectedComponent_of_connected H2_connected ⟨0, by decide⟩
  have hne : ({g : ℕ | ∃ σ : Equiv.Perm H2Sub.coe.Dart, IsRotation H2Sub.coe σ ∧
      (Nat.card H2Sub.verts : ℤ) - (H2Sub.coe.edgeSet.ncard : ℤ) + (numFaces H2Sub.coe σ : ℤ) =
        2 * (Nat.card H2Sub.coe.ConnectedComponent : ℤ) - 2 * (g : ℤ)} : Set ℕ).Nonempty := by
    refine ⟨1, σK33, isRotation_σK33, ?_⟩
    rw [H2_card_verts, H2_card_edges, numFaces_K33, hcomp]
    norm_num
  refine le_csInf hne ?_
  rintro g ⟨σ, hrot, heuler⟩
  have hdeg : ∀ v : H2Sub.verts, ∃ w₁ w₂ : H2Sub.verts,
      w₁ ≠ w₂ ∧ H2Sub.coe.Adj v w₁ ∧ H2Sub.coe.Adj v w₂ := by
    rintro ⟨u, hu⟩
    fin_cases u
    · exact ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide, by change adjK33 0 6; decide, by change adjK33 0 7; decide⟩
    · exfalso; revert hu; decide
    · exact ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide, by change adjK33 2 6; decide, by change adjK33 2 7; decide⟩
    · exfalso; revert hu; decide
    · exfalso; revert hu; decide
    · exact ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide, by change adjK33 5 6; decide, by change adjK33 5 7; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by change adjK33 6 0; decide, by change adjK33 6 2; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by change adjK33 7 0; decide, by change adjK33 7 2; decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by change adjK33 8 0; decide, by change adjK33 8 2; decide⟩
  have htf : ∀ a b c : H2Sub.verts, H2Sub.coe.Adj a b → H2Sub.coe.Adj b c → ¬ H2Sub.coe.Adj c a := by
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ hab hbc hca
    rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
      rcases hbc with ⟨hb', hc⟩ | ⟨hc, hb'⟩ <;>
      rcases hca with ⟨hc', ha'⟩ | ⟨ha', hc'⟩ <;> omega
  have hle4 : 4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm H2Sub.coe σ))) ≤ 18 := by
    rw [← H2_card_darts]
    refine card_cycles_mul_le_card (facePerm H2Sub.coe σ) 4 fun d m hm1 hm4 => ?_
    interval_cases m
    · simpa using facePerm_ne_self H2Sub.coe σ hrot d
    · exact facePerm_sq_ne_self H2Sub.coe σ hrot hdeg d
    · exact facePerm_cube_ne_self_of_triangleFree H2Sub.coe σ hrot htf d
  have hF : numFaces H2Sub.coe σ ≤ 4 := by
    unfold numFaces
    rw [H2_iso_empty, Set.ncard_empty, add_zero]
    omega
  rw [H2_card_verts, H2_card_edges, hcomp] at heuler
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro hmain
  let H : Fin 2 → G9.Subgraph := ![H1Sub, H2Sub]
  have hcond : ∀ i j : Fin 2, i ≠ j →
      Disjoint (H i).edgeSet (H j).edgeSet ∧ ((H i).verts ∩ (H j).verts).ncard ≤ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨H1_H2_disjoint, H1_H2_verts_inter⟩
    · exact ⟨H1_H2_disjoint.symm, by rw [Set.inter_comm]; exact H1_H2_verts_inter⟩
    · exact absurd rfl hij
  have hle := hmain (Fin 9) G9 2 H hcond
  rw [Fin.sum_univ_two] at hle
  have hg1 : 1 ≤ genus (H 0).coe := one_le_genus_H1
  have hg2 : 1 ≤ genus (H 1).coe := one_le_genus_H2
  have hgG : genus G9 ≤ 1 := genus_G9_le_one
  omega
