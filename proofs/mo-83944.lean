import OMAStatements.S_mo_83944
import Mathlib

open OMA.S_mo_83944

namespace OMA.P_mo_83944

lemma adj_refl {Q : CommQuantale} {lam : LaxMonEndo Q} (h : LaxLeftAdj lam)
    (X : VSpace Q) (x : X.X) : h.adj.fn (X.d x x) = Q.unit :=
  Q.le_antisymm (Q.le_unit _) (Q.le_trans h.adj.lax_unit (h.adj.mono (X.d_refl x)))

lemma curried {Q : CommQuantale} {lam mu : LaxMonEndo Q}
    (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (X Y Z : VSpace Q) :
    Nonempty (
      {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f} ≃
      {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g}) := by
  have hy (f : X.X × Y.X → Z.X)
      (hf : IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f) (x : X.X) :
      IsLip mu Y Z (fun y => f (x,y)) := by
    intro y y'
    apply (hmu.iff_le _ _).mp
    have h := hf (x,y) (x,y')
    change Q.le (Q.mul (hlam.adj.fn (X.d x x)) (hmu.adj.fn (Y.d y y'))) _ at h
    rw [adj_refl hlam X x, Q.mul_unit_left] at h
    exact h
  have hx (f : X.X × Y.X → Z.X)
      (hf : IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f) :
      IsLip lam X (lipSpace mu Y Z) (fun x => ⟨fun y => f (x,y), hy f hf x⟩) := by
    intro x x'
    apply (hlam.iff_le _ _).mp
    apply Q.le_sInf
    rintro a ⟨y,rfl⟩
    have h := hf (x,y) (x',y)
    change Q.le (Q.mul (hlam.adj.fn (X.d x x')) (hmu.adj.fn (Y.d y y))) _ at h
    rw [adj_refl hmu Y y, Q.mul_comm, Q.mul_unit_left] at h
    exact h
  have hu (g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h})
      (hg : IsLip lam X (lipSpace mu Y Z) g) :
      IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z (fun p => (g p.1).1 p.2) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩
    have h1 := (hlam.iff_le _ _).mpr (hg x x')
    have h2 : Q.le (hlam.adj.fn (X.d x x')) (Z.d ((g x).1 y) ((g x').1 y)) :=
      Q.le_trans h1 (Q.sInf_le ⟨y,rfl⟩)
    have h3 := (hmu.iff_le _ _).mpr ((g x').2 y y')
    exact Q.le_trans (Q.mul_mono h2 h3) (Z.d_trans _ _ _)
  exact ⟨{
    toFun := fun f => ⟨fun x => ⟨fun y => f.1 (x,y), hy f.1 f.2 x⟩, hx f.1 f.2⟩
    invFun := fun g => ⟨fun p => (g.1 p.1).1 p.2, hu g.1 g.2⟩
    left_inv := by intro f; apply Subtype.ext; funext p; cases p; rfl
    right_inv := by intro g; apply Subtype.ext; funext x; apply Subtype.ext; rfl }⟩

lemma has_min (S : Option Nat → Prop) (h : natInfBounded S) :
    ∃ m : Nat, (∀ a, S a → natInfLe (some m) a) ∧
      (∀ k : Nat, (∀ a, S a → natInfLe (some k) a) → m ≤ k) := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

lemma inf_le {S : Option Nat → Prop} {a} (ha : S a) : natInfLe (natInfSInf S) a := by
  classical
  unfold natInfSInf
  split
  next h => exact (Classical.choose_spec h).1 a ha
  next h => exact True.intro

lemma le_inf {S : Option Nat → Prop} {b} (hb : ∀ a, S a → natInfLe b a) :
    natInfLe b (natInfSInf S) := by
  classical
  cases b with
  | none => exact True.intro
  | some n =>
    unfold natInfSInf
    rw [dif_pos (has_min S ⟨n,hb⟩)]
    exact (Classical.choose_spec (has_min S ⟨n,hb⟩)).2 n hb

lemma ceil_iff (k n b : Nat) (hk : 0 < k) :
    (n + k - 1) / k ≤ b ↔ n ≤ k * b := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul, Nat.mul_comm b k]
  omega

lemma opt_iff (k : Nat) (hk : 0 < k) (a b : Option Nat) :
    natInfLe (mulOpt k a) b ↔ natInfLe a (ceilDivOpt k b) := by
  cases a <;> cases b <;> simp only [natInfLe, mulOpt, ceilDivOpt]
  exact (ceil_iff k _ _ hk).symm

lemma ceil_mono (k : Nat) (hk : 0 < k) {a b : Option Nat} (h : natInfLe a b) :
    natInfLe (ceilDivOpt k a) (ceilDivOpt k b) := by
  cases a <;> cases b <;> simp_all only [natInfLe, ceilDivOpt]
  exact (ceil_iff k _ _ hk).2 (Nat.le_trans h ((ceil_iff k _ _ hk).1 (Nat.le_refl _)))

lemma ceil_lax (k : Nat) (hk : 0 < k) (a b : Option Nat) :
    natInfLe (natInfMul (ceilDivOpt k a) (ceilDivOpt k b)) (ceilDivOpt k (natInfMul a b)) := by
  cases a <;> cases b <;> simp only [natInfLe, natInfMul, ceilDivOpt]
  apply (ceil_iff k _ _ hk).2
  rw [Nat.mul_add]
  exact Nat.add_le_add ((ceil_iff k _ _ hk).1 (Nat.le_refl _))
    ((ceil_iff k _ _ hk).1 (Nat.le_refl _))

end OMA.P_mo_83944

open OMA.P_mo_83944

theorem OMA.solution : type_of% @OMA.S_mo_83944.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q lam mu X Y Z f g hf hg x y
    exact Q.le_trans (hf x y) (lam.mono (hg (f x) (f y)))
  · intro Q lam mu hlam hmu X Y Z
    exact curried hlam hmu X Y Z
  · intro Q lam mu nu hlam hmu hnu X Y Z p q
    exact Q.mul_assoc _ _ _
  · let Q : CommQuantale := {
      V := Option Nat
      le := natInfLe
      le_refl := by intro a; cases a <;> simp [natInfLe]
      le_trans := by intro a b c h h'; cases a <;> cases b <;> cases c <;> simp_all [natInfLe] <;> omega
      le_antisymm := by intro a b h h'; cases a <;> cases b <;> simp_all [natInfLe] <;> omega
      mul := natInfMul
      unit := some 0
      mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [natInfMul, Nat.add_assoc]
      mul_comm := by intro a b; cases a <;> cases b <;> simp [natInfMul, Nat.add_comm]
      mul_unit_left := by intro a; cases a <;> simp [natInfMul]
      mul_mono := by intro a b c d h h'; cases a <;> cases b <;> cases c <;> cases d <;> simp_all [natInfLe, natInfMul] <;> omega
      le_unit := by intro a; cases a <;> simp [natInfLe]
      sInf := natInfSInf
      sInf_le := inf_le
      le_sInf := le_inf }
    refine ⟨Q, rfl, ?_, ?_⟩
    · intros; exact Iff.rfl
    · intro k hk
      let lam : LaxMonEndo Q := {
        fn := ceilDivOpt k
        mono := ceil_mono k hk
        lax_unit := by change (0 + k - 1) / k ≤ 0; exact (ceil_iff k 0 0 hk).2 (by simp)
        lax_mul := ceil_lax k hk }
      let adj : LaxMonEndo Q := {
        fn := mulOpt k
        mono := by intro a b h; change natInfLe a b at h; change natInfLe (mulOpt k a) (mulOpt k b)
                   cases a <;> cases b <;> simp_all only [natInfLe, mulOpt]
                   exact Nat.mul_le_mul_left k h
        lax_unit := by change k * 0 ≤ 0; simp
        lax_mul := by intro a b; change natInfLe (natInfMul (mulOpt k a) (mulOpt k b)) (mulOpt k (natInfMul a b))
                      cases a <;> cases b <;> simp [natInfLe, natInfMul, mulOpt, Nat.mul_add] }
      exact ⟨lam, ⟨adj, opt_iff k hk⟩, fun _ => rfl, fun _ => rfl⟩
