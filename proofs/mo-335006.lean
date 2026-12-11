import OMAStatements.S_mo_335006
import Mathlib

open OMA.S_mo_335006

namespace OMA.P_mo_335006

def A {q : ℕ} (x : AffElem q) : ZMod q := x.a.val
def B {q : ℕ} (x : AffElem q) : ZMod q := x.b.val

lemma cast_inj {q m n : ℕ} (hm : m < q) (hn : n < q)
    (h : (m : ZMod q) = n) : m = n := by
  simpa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using
    (ZMod.natCast_eq_natCast_iff' m n q).mp h

lemma cast_ne {q m : ℕ} (hq : 0 < q) (hm : m < q) (hn : m ≠ 0) :
    (m : ZMod q) ≠ 0 := fun h => hn (cast_inj hm hq (by simpa using h))

@[simp] lemma mul_A {q : ℕ} (hq : q.Prime) (x y : AffElem q) :
    A (affMul hq x y) = A x * A y := by
  simp [A, affMul, ZMod.natCast_mod]

@[simp] lemma mul_B {q : ℕ} (hq : q.Prime) (x y : AffElem q) :
    B (affMul hq x y) = A x * B y + B x := by
  simp [A, B, affMul, ZMod.natCast_mod]

lemma aff_ext {q : ℕ} (x y : AffElem q) (ha : A x = A y) (hb : B x = B y) :
    x = y := by
  have ha' : x.a = y.a := Fin.ext (cast_inj x.a.isLt y.a.isLt ha)
  have hb' : x.b = y.b := Fin.ext (cast_inj x.b.isLt y.b.isLt hb)
  cases x
  cases y
  simp_all

lemma trans_iff {q : ℕ} (hq : q.Prime) (x : AffElem q) :
    IsTranslation x ↔ A x = 1 := by
  constructor
  · intro h
    simp [A, show x.a.val = 1 from h]
  · exact fun h => cast_inj x.a.isLt hq.one_lt (by simpa [A] using h)

lemma comm_trans {q : ℕ} (hq : q.Prime) {x : AffElem q} (h : IsCommutator hq x) :
    IsTranslation x := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,k,h⟩ := h
  have he := congrArg A h
  simp only [mul_A] at he
  have hn : A k * A g ≠ 0 := mul_ne_zero
    (cast_ne hq.pos k.a.isLt k.ha) (cast_ne hq.pos g.a.isLt g.ha)
  apply (trans_iff hq x).mpr
  apply mul_right_cancel₀ hn
  calc
    A x * (A k * A g) = A g * A k := by rw [← mul_assoc, ← he]
    _ = 1 * (A k * A g) := by ring

lemma subgroup_trans {q : ℕ} (hq : q.Prime) {x : AffElem q} (h : InCommSubgroup hq x) :
    IsTranslation x := by
  induction h with
  | one => rfl
  | of_comm h => exact comm_trans hq h
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [trans_iff hq] at *
    simp_all

lemma trans_comm {q : ℕ} (hq : q.Prime) (ho : q % 2 = 1) (x : AffElem q)
    (hx : IsTranslation x) : IsCommutator hq x := by
  have ht : 2 < q := by have := hq.two_le; omega
  let g : AffElem q := ⟨⟨2, ht⟩, ⟨0, hq.pos⟩, by simp⟩
  refine ⟨g, x, aff_ext _ _ ?_ ?_⟩
  · simp [mul_A, g, A, affMul, ZMod.natCast_mod, show x.a.val = 1 from hx]
  · have ha := (trans_iff hq x).mp hx
    simp only [mul_B, mul_A, ha, one_mul]
    have ha2 : A g = 2 := by simp [A, g]
    rw [ha2]
    ring

lemma iter_val {q : ℕ} (hq : q.Prime) (g : AffElem q) (hg : IsTranslation g)
    (n : ℕ) (x : Fin q) :
    ((affActIter hq g n x).val : ZMod q) = (x.val : ZMod q) + n * B g := by
  induction n with
  | zero => simp [affActIter]
  | succ n ih =>
    simp only [affActIter, affAct, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, show g.a.val = 1 from hg, one_mul, B] at *
    rw [ih]
    ring

lemma act_cycle : Part2 := by
  intro q hq _ g hg hb
  letI : Fact q.Prime := ⟨hq⟩
  have ht := subgroup_trans hq hg
  have bn : B g ≠ 0 := cast_ne hq.pos g.b.isLt hb
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    let f : Fin q → Fin q := fun n => affActIter hq g n.val x
    have hi : Function.Injective f := by
      intro m n e
      have he := congrArg (fun t : Fin q => (t.val : ZMod q)) e
      change ((affActIter hq g m.val x).val : ZMod q) =
        ((affActIter hq g n.val x).val : ZMod q) at he
      rw [iter_val hq g ht, iter_val hq g ht] at he
      exact Fin.ext (cast_inj m.isLt n.isLt (mul_right_cancel₀ bn (add_left_cancel he)))
    obtain ⟨n, hn⟩ := Finite.surjective_of_injective hi y
    exact ⟨n.val, n.isLt, hn⟩
  · intro x
    apply Fin.ext
    apply cast_inj (affActIter hq g q x).isLt x.isLt
    rw [iter_val hq g ht]
    simp
  · intro x n hn hlt he
    have he' := congrArg (fun t : Fin q => (t.val : ZMod q)) he
    change ((affActIter hq g n x).val : ZMod q) = x.val at he'
    rw [iter_val hq g ht] at he'
    have hz : (n : ZMod q) * B g = 0 := by
      apply add_left_cancel (a := (x.val : ZMod q))
      simpa using he'
    exact (cast_ne hq.pos hlt (by omega) (Or.resolve_right (mul_eq_zero.mp hz) bn))

lemma sum_sub {r : ℕ} (e : Fin r → ℕ) (he : ∀ i, 1 ≤ e i) :
    sumFinNat (fun i => e i - 1) + r = sumFinNat e := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumFinNat]
    have hi := ih (fun i : Fin r => e i.castSucc) (fun i => he i.castSucc)
    have hh := he (Fin.last r)
    omega

set_option maxHeartbeats 3000000 in
lemma genus_calc : Part3 := by
  intro q g hq ho hg
  obtain ⟨k, rfl⟩ : ∃ k, q = 2*k+1 := ⟨q/2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, g = m+1 := ⟨g-1, by omega⟩
  have h1 : 2*k+1-1 = 2*k := by omega
  have h2 : 2*(m+1)-2 = 2*m := by omega
  have h3 : 2*(m+1)-1 = 2*m+1 := by omega
  have h4 : (2*k)/2 = k := by omega
  simp only [h1, h2, h3, h4, Nat.add_sub_cancel]
  constructor
  · intro u hu hp
    have he : 2*u = (2*k+1)*(2*m)+2 := by omega
    have h : u = (2*k+1)*m+1 := by nlinarith
    have hle : m+1 ≤ u := by nlinarith
    have hs := Nat.sub_add_cancel hle
    exact ⟨h, by nlinarith⟩
  · intro r u e hr hp he hsum hh
    have hs := sum_sub e he
    rw [hsum] at hs
    have hs' : sumFinNat (fun i => e i - 1) = 2*k+1-r := by omega
    have hh' : 2*u = (2*k+1)*(2*m)+sumFinNat (fun i => e i - 1)+2 := by omega
    have hle : m+1 ≤ u := by nlinarith
    have hd := Nat.sub_add_cancel hle
    have hdiff : 2*(u-(m+1)) = 2*(2*k)*m+(2*k+1-r) := by nlinarith
    refine ⟨hs', hdiff, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have : 2*k+1-r = 2*k := by nlinarith
      omega
    · intro h
      have : 2*k+1-r = 2*k := by omega
      nlinarith
    · intro h
      have : 2*k+1-r = 2*k := by omega
      have hu : u+k = (2*k+1)*(m+1) := by nlinarith
      have hv : u-(m+1) = (2*m+1)*k := by nlinarith
      have hw : 2*k*m ≤ u-(m+1) := by nlinarith
      have hx := Nat.sub_add_cancel hw
      exact ⟨by omega, hv, by nlinarith⟩

lemma cancel_left {V : Type*} (S : QSpace V) {a b c : V}
    (h : S.add a b = S.add a c) : b = c := by
  simpa only [← S.add_assoc, S.neg_add, S.zero_add] using congrArg (S.add (S.neg a)) h

lemma map_zero {V W : Type*} {S : QSpace V} {T : QSpace W} (f : QLinearMap S T) :
    f.toFun S.zero = T.zero := by
  apply cancel_left T (a := f.toFun S.zero)
  rw [T.add_zero, ← f.map_add, S.zero_add]

lemma split_space : Part4 := by
  constructor
  · intro V W S T pull push q hq h
    have hqn : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hinv : (q : ℚ)⁻¹ * (q : ℚ) = 1 := inv_mul_cancel₀ hqn
    have hinv' : (q : ℚ) * (q : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hqn
    have inj : ∀ a b, S.smul (q : ℚ) a = S.smul (q : ℚ) b → a = b := by
      intro a b hab
      simpa only [S.smul_smul, hinv, S.one_smul] using congrArg (S.smul (q : ℚ)⁻¹) hab
    refine ⟨fun a b hab => inj a b (by rw [← h, ← h, hab]), ?_⟩
    intro w
    let v := S.smul (q : ℚ)⁻¹ (push.toFun w)
    let p := T.add (T.neg (pull.toFun v)) w
    have hpv : push.toFun (pull.toFun v) = push.toFun w := by
      rw [h]
      simp only [v, S.smul_smul, hinv', S.one_smul]
    have hw : w = T.add (pull.toFun v) p := by
      simp only [p, ← T.add_assoc, T.add_neg, T.zero_add]
    have hp : push.toFun p = S.zero := by
      simp only [p, push.map_add, push.map_neg, hpv, S.neg_add]
    refine ⟨v, p, hw, hp, ?_⟩
    intro v' p' hw' hp'
    have he := congrArg push.toFun hw'
    rw [push.map_add, hp', S.add_zero, h] at he
    have hv : v' = v := inj _ _ (he.symm.trans (h v ▸ hpv.symm))
    exact ⟨hv, cancel_left T (by simpa only [hv] using hw'.symm.trans hw)⟩
  · intro q hq
    let z : Fin q := ⟨0, by omega⟩
    refine ⟨fun _ => z, fun _ => z, ?_, z, ⟨1, by omega⟩, ?_, rfl⟩
    · intro x
      simp [z, Nat.mul_mod_right]
    · intro h
      have := congrArg Fin.val h
      simp [z] at this

end OMA.P_mo_335006

open OMA.P_mo_335006

theorem OMA.solution : type_of% @OMA.S_mo_335006.main := by
  refine ⟨?_, act_cycle, genus_calc, split_space⟩
  intro q hq ho g
  exact ⟨⟨subgroup_trans hq, fun h => InCommSubgroup.of_comm (trans_comm hq ho g h)⟩,
    trans_comm hq ho g⟩
