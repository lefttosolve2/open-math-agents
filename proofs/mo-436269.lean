import OMAStatements.S_mo_436269
import Mathlib

open Module

private lemma fiberCount {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (l : Dual K V) (hl : l ≠ 0) : Nat.card V = Nat.card K * Nat.card {v // l v = 1} := by
  classical
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_ne_zero hl 1
  let e (a : K) : {v // l v = a} ≃ {v // l v = 1} :=
    { toFun := fun v => ⟨v + (1-a) • w, by simp [v.property, hw]⟩
      invFun := fun v => ⟨v + (a-1) • w, by simp [v.property, hw]⟩
      left_inv := fun v => Subtype.ext (by simp [add_assoc, ← add_smul])
      right_inv := fun v => Subtype.ext (by simp [add_assoc, ← add_smul]) }
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv l).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _)))

private lemma countRows {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop) (m n : ℕ)
    (ha : ∀ a, Nat.card {b // r a b} = m) (hb : ∀ b, Nat.card {a // r a b} = n) :
    Nat.card A * m = Nat.card B * n := by
  classical
  let e : (Σ a, {b // r a b}) ≃ (Σ b, {a // r a b}) := (Equiv.subtypeProdEquivSigmaSubtype r).symm.trans ((Equiv.subtypeEquiv (Equiv.prodComm A B) (fun _ => Iff.rfl)).trans (Equiv.subtypeProdEquivSigmaSubtype (fun b a => r a b)))
  have t := Nat.card_congr e
  simp only [Nat.card_sigma, ha, hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  by_contra h_c; push_neg at h_c
  simp_all

private lemma rowsAux {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop) (m n : ℕ)
    (ha : ∀ a, Nat.card {b // r a b} = m) (hb : ∀ b, Nat.card {a // r a b} = n) :
    Nat.card A * m = Nat.card B * n := by
  classical
  let e : (Σ a, {b // r a b}) ≃ (Σ b, {a // r a b}) := (Equiv.subtypeProdEquivSigmaSubtype r).symm.trans ((Equiv.subtypeEquiv (Equiv.prodComm A B) (fun _ => Iff.rfl)).trans (Equiv.subtypeProdEquivSigmaSubtype (fun b a => r a b)))
  have t := Nat.card_congr e
  simp only [Nat.card_sigma, ha, hb, Finset.sum_const, Finset.card_univ] at t
  simpa [Nat.card_eq_fintype_card] using t

private lemma fibersAux {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (l : Dual K V) (hl : l ≠ 0) : Nat.card V = Nat.card K * Nat.card {v // l v = 1} := by
  classical
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_ne_zero hl 1
  let e (a : K) : {v // l v = a} ≃ {v // l v = 1} :=
    { toFun := fun v => ⟨v + (1-a) • w, by simp [v.property, hw]⟩
      invFun := fun v => ⟨v + (a-1) • w, by simp [v.property, hw]⟩
      left_inv := fun v => Subtype.ext (by simp [add_assoc, ← add_smul])
      right_inv := fun v => Subtype.ext (by simp [add_assoc, ← add_smul]) }
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv l).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _)))

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  classical
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hs ht f h hf hh
  letI := Fintype.ofFinite V
  let act (g : G) (l : Dual K V) : Dual K V :=
    { toFun := fun v => σ g (l (ρ g⁻¹ v))
      map_add' := by intros; simp
      map_smul' := by intro a v; rw [hs]; simp }
  have one (l) : act 1 l = l := by apply LinearMap.ext; intro v; simp [act]; rfl
  have mul (g k : G) (l) : act (g*k) l = act g (act k l) := by apply LinearMap.ext; intro v; simp [act, AlgEquiv.mul_apply]; rfl
  have nz (g : G) : act g f ≠ 0 := by
    intro he
    apply hf
    rw [← one f, ← inv_mul_cancel g, mul, he]; ext; simp [act]
  letI : Finite (Dual K V) := Finite.of_injective (fun l : Dual K V => (l : V → K)) DFunLike.coe_injective
  letI := Fintype.ofFinite (Dual K V)
  let D := {l : Dual K V // l ≠ 0}
  let X := {v : V // v ≠ 0}
  let Y := {l : D // ∃ g, act g f = l.val}
  letI : Fintype X := inferInstanceAs (Fintype {v : V // v ≠ 0})
  letI : Fintype D := inferInstanceAs (Fintype {l : Dual K V // l ≠ 0})
  letI : Fintype Y := inferInstanceAs (Fintype {l : D // ∃ g, act g f = l.val})
  have cardX : Nat.card X + 1 = Nat.card V := by
    simp [X, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; have := Fintype.card_pos (α := V); omega
  have cardD : Nat.card D = Nat.card X := by
    let e := (Module.finBasis K V).toDualEquiv
    exact Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv (by intro a; simp [e]))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_ne_zero hf 1
  let x : X := ⟨w, by intro he; simp [he] at hw⟩
  let m := Nat.card {v // f v = 1}
  let r (l : Y) (v : X) := l.val.val v.val = 1
  let n := Nat.card {l // r l x}
  have row (l : Y) : Nat.card {v // r l v} = m := by
    let e : {v // r l v} ≃ {v // l.val.val v = 1} :=
      { toFun := fun v => ⟨v.val.val,v.property⟩
        invFun := fun v => ⟨⟨v.val, by intro he; have := v.property; simp [he] at this⟩,v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    exact (fibersAux l.val.val l.val.property).symm.trans (fibersAux f hf)
  have col (v : X) : Nat.card {l // r l v} = n := by
    obtain ⟨g,hg⟩ := ht v.val x.val v.property x.property
    have move (k : G) (l : Y) : ∃ z : Y, z.val.val = act k l.val.val := by
      obtain ⟨a,ha⟩ := l.property
      exact ⟨⟨⟨act (k*a) f,nz _⟩,k*a,rfl⟩,(mul k a f).trans (congrArg (act k) ha)⟩
    let E : Y ≃ Y :=
      { toFun := fun l => (move g l).choose
        invFun := fun l => (move g⁻¹ l).choose
        left_inv := fun l => Subtype.ext (Subtype.ext (by change (move _ _).choose.val.val = _; rw [(move _ _).choose_spec,(move _ _).choose_spec, ← mul, inv_mul_cancel, one]))
        right_inv := fun l => Subtype.ext (Subtype.ext (by change (move _ _).choose.val.val = _; rw [(move _ _).choose_spec,(move _ _).choose_spec, ← mul, mul_inv_cancel, one])) }
    apply Nat.card_congr (Equiv.subtypeEquiv E _)
    intro l
    change l.val.val v.val = 1 ↔ (move g l).choose.val.val x.val = 1
    rw [(move g l).choose_spec, ← hg]
    simp [act]
  have cnt := rowsAux r m n row col
  have dv : Nat.card X ∣ Nat.card Y * m := ⟨n,cnt⟩
  have cop : (Nat.card X).Coprime m := by
    apply Nat.Coprime.of_dvd_right (b₂ := Nat.card V)
    · exact ⟨Nat.card K, by simpa [m,mul_comm] using fibersAux f hf⟩
    · rw [← cardX, Nat.add_comm, Nat.coprime_add_self_right]; exact Nat.coprime_one_right _
  have d := cop.dvd_of_dvd_mul_right dv
  letI : Nonempty Y := ⟨⟨⟨f,hf⟩,1,one f⟩⟩
  have ge := Nat.le_of_dvd (Nat.card_pos (α := Y)) d
  by_contra hn
  have lt := Fintype.card_subtype_lt (p := fun l : D => ∃ g, act g f = l.val) (x := ⟨h,hh⟩) (by
    rintro ⟨g,hg⟩; apply hn; exact ⟨g, fun v => DFunLike.congr_fun hg v⟩)
  change Fintype.card Y < Fintype.card D at lt
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, cardD] at lt
  omega
