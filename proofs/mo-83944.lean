import OMAStatements.S_mo_83944

namespace OMA.P_mo_83944
open OMA.S_mo_83944

private lemma lip_comp {Q : CommQuantale} {lam mu : LaxMonEndo Q} {X Y Z : VSpace Q}
    {f : X.X → Y.X} {g : Y.X → Z.X}
    (hf : IsLip lam X Y f) (hg : IsLip mu Y Z g) :
    IsLip (compEndo lam mu) X Z (fun x => g (f x)) := fun x₁ x₂ =>
  Q.le_trans (hf x₁ x₂) (lam.mono (hg (f x₁) (f x₂)))

private lemma twisted_curry_equiv {Q : CommQuantale} {lam mu : LaxMonEndo Q}
    (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (X Y Z : VSpace Q) :
    Nonempty (
      {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f} ≃
      {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · intro ⟨f, hf⟩
    refine ⟨fun x => ⟨fun y => f (x, y), fun y₁ y₂ => ?_⟩, fun x₁ x₂ => ?_⟩
    · apply (hmu.iff_le _ _).1
      have h1 := hf (x, y₁) (x, y₂)
      have h2 := Q.le_trans hlam.adj.lax_unit (hlam.adj.mono (X.d_refl x))
      have h3 := Q.mul_mono h2 (Q.le_refl (hmu.adj.fn (Y.d y₁ y₂)))
      rw [Q.mul_unit_left] at h3
      exact Q.le_trans h3 h1
    · apply (hlam.iff_le _ _).1
      apply Q.le_sInf
      intro v ⟨y, hv⟩
      subst hv
      have h1 := hf (x₁, y) (x₂, y)
      have h2 := Q.le_trans hmu.adj.lax_unit (hmu.adj.mono (Y.d_refl y))
      have h3 := Q.mul_mono (Q.le_refl (hlam.adj.fn (X.d x₁ x₂))) h2
      rw [Q.mul_comm _ Q.unit, Q.mul_unit_left] at h3
      exact Q.le_trans h3 h1
  · intro ⟨g, hg⟩
    refine ⟨fun p => (g p.1).1 p.2, fun p q => ?_⟩
    have hx : Q.le (hlam.adj.fn (X.d p.1 q.1)) (Z.d ((g p.1).1 p.2) ((g q.1).1 p.2)) := by
      have h1 := (hlam.iff_le _ _).2 (hg p.1 q.1)
      exact Q.le_trans h1 (Q.sInf_le ⟨p.2, rfl⟩)
    have hy : Q.le (hmu.adj.fn (Y.d p.2 q.2)) (Z.d ((g q.1).1 p.2) ((g q.1).1 q.2)) :=
      (hmu.iff_le _ _).2 ((g q.1).2 p.2 q.2)
    exact Q.le_trans (Q.mul_mono hx hy) (Z.d_trans _ _ _)
  · intro ⟨_, _⟩; rfl
  · intro ⟨_, _⟩; rfl

private lemma twisted_assoc {Q : CommQuantale} {lam mu nu : LaxMonEndo Q}
    (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (hnu : LaxLeftAdj nu) (X Y Z : VSpace Q)
    (p q : (X.X × Y.X) × Z.X) :
    (twistedTensor (twistedTensor X Y hlam hmu) Z (idLaxLeftAdj Q) hnu).d p q =
    (twistedTensor X (twistedTensor Y Z hmu hnu) hlam (idLaxLeftAdj Q)).d
      (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2)) :=
  Q.mul_assoc _ _ _

private lemma exists_least_nat (P : Nat → Prop) :
    ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ m, P m ∧ ∀ j, P j → m ≤ j
  | 0, ⟨k, hk0, hPk⟩ => by
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    exact ⟨0, hPk, fun _ _ => Nat.zero_le _⟩
  | n + 1, ⟨k, hkn, hPk⟩ =>
    match Classical.em (∃ j, j ≤ n ∧ P j) with
    | Or.inl hPrev => exists_least_nat P n hPrev
    | Or.inr hNoPrev => by
      have hkeq : k = n + 1 := by
        cases Nat.lt_or_eq_of_le hkn with
        | inl hlt => exact absurd ⟨k, Nat.le_of_lt_succ hlt, hPk⟩ hNoPrev
        | inr heq => exact heq
      subst hkeq
      refine ⟨n + 1, hPk, fun j hPj => ?_⟩
      cases Nat.lt_or_ge j (n + 1) with
      | inl hlt => exact absurd ⟨j, Nat.le_of_lt_succ hlt, hPj⟩ hNoPrev
      | inr hge => exact hge

private lemma natInfLe_refl (a : Option Nat) : natInfLe a a := by
  cases a with
  | none => trivial
  | some n => exact Nat.le_refl n

private lemma natInfLe_trans {a b c : Option Nat}
    (h1 : natInfLe a b) (h2 : natInfLe b c) : natInfLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [natInfLe]
  omega

private lemma natInfLe_antisymm {a b : Option Nat}
    (h1 : natInfLe a b) (h2 : natInfLe b a) : a = b := by
  cases a <;> cases b <;> simp_all [natInfLe]
  omega

private noncomputable def natInfQ : CommQuantale where
  V := Option Nat
  le := natInfLe
  le_refl := natInfLe_refl
  le_trans := natInfLe_trans
  le_antisymm := natInfLe_antisymm
  mul := natInfMul
  unit := some 0
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [natInfMul, Nat.add_assoc]
  mul_comm a b := by
    cases a <;> cases b <;> simp [natInfMul, Nat.add_comm]
  mul_unit_left a := by
    cases a <;> simp [natInfMul]
  mul_mono {a b c d} h1 h2 := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [natInfLe, natInfMul]
    omega
  le_unit a := by
    cases a <;> simp [natInfLe]
  sInf := natInfSInf
  sInf_le {S a} hSa := by
    unfold natInfSInf
    split
    · rename_i hex
      exact (Classical.choose_spec hex).1 a hSa
    · trivial
  le_sInf {S b} hb := by
    cases b with
    | none => trivial
    | some n =>
      have hex : ∃ m : Nat, (∀ a, S a → natInfLe (some m) a) ∧
          (∀ k : Nat, (∀ a, S a → natInfLe (some k) a) → m ≤ k) :=
        exists_least_nat (fun m => ∀ a, S a → natInfLe (some m) a) n ⟨n, Nat.le_refl n, hb⟩
      unfold natInfSInf
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).2 n hb

private lemma ceilDiv_le_iff (k a b : Nat) (hk : 0 < k) :
    (b + k - 1) / k ≤ a ↔ b ≤ k * a := by
  constructor
  · intro h
    have h1 : b + k - 1 < (a + 1) * k := (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_of_le h)
    have h2 : (a + 1) * k = k * a + k := by rw [Nat.succ_mul, Nat.mul_comm]
    omega
  · intro h
    have h1 : b + k - 1 < (a + 1) * k := by
      have h2 : (a + 1) * k = k * a + k := by rw [Nat.succ_mul, Nat.mul_comm]
      omega
    have h2 : (b + k - 1) / k < a + 1 := (Nat.div_lt_iff_lt_mul hk).2 h1
    omega

private lemma ceilDiv_add_le (k a b : Nat) (hk : 0 < k) :
    (a + b + k - 1) / k ≤ (a + k - 1) / k + (b + k - 1) / k := by
  apply (ceilDiv_le_iff k _ (a + b) hk).2
  have ha : a ≤ k * ((a + k - 1) / k) := (ceilDiv_le_iff k _ a hk).1 (Nat.le_refl _)
  have hb : b ≤ k * ((b + k - 1) / k) := (ceilDiv_le_iff k _ b hk).1 (Nat.le_refl _)
  rw [Nat.mul_add]
  omega

private lemma natInf_witness :
    ∃ (Q : CommQuantale) (hV : Q.V = Option Nat),
      (∀ a b, Q.le a b ↔ natInfLe (cast hV a) (cast hV b)) ∧
      (∀ k : Nat, 0 < k →
        ∃ (lam : LaxMonEndo Q) (hlam : LaxLeftAdj lam),
          (∀ a, cast hV (lam.fn a) = ceilDivOpt k (cast hV a)) ∧
          (∀ a, cast hV (hlam.adj.fn a) = mulOpt k (cast hV a))) := by
  refine ⟨natInfQ, rfl, fun _ _ => Iff.rfl, fun k hk => ?_⟩
  let lam : LaxMonEndo natInfQ := {
    fn := ceilDivOpt k
    mono := fun {a b} h => by
      cases a <;> cases b <;> simp_all [natInfQ, natInfLe, ceilDivOpt]
      exact Nat.div_le_div_right (by omega)
    lax_unit := by
      simp [natInfQ, natInfLe, ceilDivOpt]
      exact Or.inr (by omega)
    lax_mul := fun a b => by
      cases a <;> cases b <;> simp [natInfQ, natInfLe, natInfMul, ceilDivOpt]
      exact ceilDiv_add_le k _ _ hk
  }
  let adj : LaxMonEndo natInfQ := {
    fn := mulOpt k
    mono := fun {a b} h => by
      cases a <;> cases b <;> simp_all [natInfQ, natInfLe, mulOpt]
      exact Nat.mul_le_mul_left k h
    lax_unit := by simp [natInfQ, natInfLe, mulOpt]
    lax_mul := fun a b => by
      cases a <;> cases b <;> simp [natInfQ, natInfLe, natInfMul, mulOpt, Nat.mul_add]
  }
  let hlam : LaxLeftAdj lam := {
    adj := adj
    iff_le := fun a b => by
      cases a <;> cases b <;> simp [natInfQ, natInfLe, lam, adj, ceilDivOpt, mulOpt]
      exact (ceilDiv_le_iff k _ _ hk).symm
  }
  exact ⟨lam, hlam, fun _ => rfl, fun _ => rfl⟩

lemma main_proof : type_of% @OMA.S_mo_83944.main :=
  ⟨lip_comp, twisted_curry_equiv, twisted_assoc, natInf_witness⟩

end OMA.P_mo_83944

open OMA.S_mo_83944 OMA.P_mo_83944 in
theorem OMA.solution : type_of% @OMA.S_mo_83944.main :=
  main_proof
