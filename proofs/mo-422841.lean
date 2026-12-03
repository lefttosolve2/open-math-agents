import OMAStatements.S_mo_422841

open OMA.S_mo_422841

namespace OMA.P_mo_422841

structure G144 where
  q : ZMod 3
  x : ZMod 4
  r : ZMod 3
  c : Bool
  h : Bool
  deriving DecidableEq

lemma G144.ext {a b : G144} (hq : a.q = b.q) (hx : a.x = b.x) (hr : a.r = b.r)
    (hc : a.c = b.c) (hh : a.h = b.h) : a = b := by cases a; cases b; simp_all

def G144.mul (a b : G144) : G144 :=
  ⟨a.q + (if a.h then -b.q else b.q), a.x + (if xor a.c a.h then -b.x else b.x),
   a.r + (if a.c then -b.r else b.r), xor a.c b.c, xor a.h b.h⟩

def G144.inv (a : G144) : G144 :=
  ⟨if a.h then a.q else -a.q, if xor a.c a.h then a.x else -a.x, if a.c then a.r else -a.r, a.c, a.h⟩

instance : Group G144 where
  mul := G144.mul; one := ⟨0, 0, 0, false, false⟩; inv := G144.inv
  mul_assoc a b c := by
    change G144.mul (G144.mul a b) c = G144.mul a (G144.mul b c)
    rcases a with ⟨aq, ax, ar, ac, ah⟩
    rcases b with ⟨bq, bx, br, bc, bh⟩
    rcases c with ⟨cq, cx, cr, cc, ch⟩
    cases ac <;> cases ah <;> cases bc <;> cases bh <;> cases cc <;> cases ch <;>
      apply G144.ext <;> dsimp only [G144.mul] <;> simp <;> try ring
  one_mul a := by
    change G144.mul ⟨0, 0, 0, false, false⟩ a = a
    rcases a with ⟨aq, ax, ar, ac, ah⟩; apply G144.ext <;> simp [G144.mul]
  mul_one a := by
    change G144.mul a ⟨0, 0, 0, false, false⟩ = a
    rcases a with ⟨aq, ax, ar, ac, ah⟩
    cases ac <;> cases ah <;> apply G144.ext <;> simp [G144.mul]
  inv_mul_cancel a := by
    change G144.mul (G144.inv a) a = ⟨0, 0, 0, false, false⟩
    rcases a with ⟨aq, ax, ar, ac, ah⟩
    cases ac <;> cases ah <;> apply G144.ext <;> simp [G144.mul, G144.inv]

def G144Equiv : G144 ≃ ZMod 3 × ZMod 4 × ZMod 3 × Bool × Bool where
  toFun g := (g.q, g.x, g.r, g.c, g.h); invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

noncomputable instance : Fintype G144 := Fintype.ofEquiv _ G144Equiv.symm
lemma card_G144 : Fintype.card G144 = 144 := by
  rw [Fintype.card_congr G144Equiv]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]

lemma zmod3_add3 (a : ZMod 3) : a + a + a = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  linear_combination a * h

abbrev K3 := AlgebraicClosure (ZMod 3)

open Classical in
lemma coeff_one_eq {M : Type} [Group M] (m : M) :
    (1 : MonoidAlgebra K3 M).coeff m = if 1 = m then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]

open Classical in
lemma coeff_two_one_sub {M : Type} [Group M] (x m : M) :
    ((2 : K3) • (1 - MonoidAlgebra.single x (1 : K3))).coeff m =
    (2 : K3) * ((if 1 = m then 1 else 0) - (if x = m then 1 else 0)) := by
  simp [MonoidAlgebra.one_def, Finsupp.single_apply]
lemma K3_three : (3 : K3) = 0 := CharP.cast_eq_zero K3 3
lemma K3_two_ne_zero : (2 : K3) ≠ 0 := fun h => by
  have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K3 3 2).1 (by simpa using h); omega
lemma K3_two_mul_two : (2 : K3) * 2 = 1 := by
  have h4 : (4 : K3) = 1 := by
    change ((3 + 1 : ℕ) : K3) = 1
    rw [Nat.cast_add, show ((3 : ℕ) : K3) = 0 from K3_three, zero_add, Nat.cast_one]
  linear_combination h4
lemma exists_sqrt_neg_one : ∃ i : K3, i * i + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial K3).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨i, by simpa [Polynomial.IsRoot, sq] using hi⟩

lemma mul_def (a b : G144) : a * b = G144.mul a b := rfl
lemma one_def : (1 : G144) = ⟨0, 0, 0, false, false⟩ := rfl
lemma inv_def (a : G144) : a⁻¹ = G144.inv a := rfl

def x0 : G144 := ⟨0, 1, 0, false, false⟩
def x2 : G144 := ⟨0, 2, 0, false, false⟩
def cElt : G144 := ⟨0, 0, 0, true, false⟩
def hElt : G144 := ⟨0, 0, 0, false, true⟩
def p0 (q r : ZMod 3) : G144 := ⟨q, 0, r, false, false⟩

lemma x2_central (g : G144) : x2 * g = g * x2 := by
  have h2 : (-2 : ZMod 4) = 2 := by decide
  rcases g with ⟨gq, gx, gr, gc, gh⟩
  cases gc <;> cases gh <;> apply G144.ext <;> simp [mul_def, G144.mul, x2, h2] <;> ring
lemma x2_sq : x2 * x2 = 1 := by apply G144.ext <;> simp [mul_def, G144.mul, x2, one_def]; decide
lemma x0_conj_xor {g : G144} (hg : xor g.c g.h = true) : x0 * g * x0⁻¹ = x2 * g := by
  cases hc : g.c <;> cases hh : g.h <;> simp [hc, hh] at hg <;>
    apply G144.ext <;> simp [mul_def, G144.mul, inv_def, G144.inv, x0, x2, hc, hh] <;> ring

def Q0 : Subgroup G144 where
  carrier := {g | g.x = 0 ∧ g.r = 0 ∧ g.c = false ∧ g.h = false}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by rintro a b ⟨ha⟩ ⟨hb⟩; simp_all [mul_def, G144.mul]
  inv_mem' := by rintro a ⟨ha⟩; simp_all [inv_def, G144.inv]

def R0 : Subgroup G144 where
  carrier := {g | g.q = 0 ∧ g.x = 0 ∧ g.c = false ∧ g.h = false}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by rintro a b ⟨ha⟩ ⟨hb⟩; simp_all [mul_def, G144.mul]
  inv_mem' := by rintro a ⟨ha⟩; simp_all [inv_def, G144.inv]

abbrev P0 : Subgroup G144 := Q0 ⊔ R0

lemma Q0_normal : Q0.Normal where
  conj_mem n hn g := by
    rcases hn with ⟨hx, hr, hc, hh⟩
    rcases g with ⟨gq, gx, gr, gc, gh⟩
    cases gc <;> cases gh <;> exact ⟨by simp [mul_def, G144.mul, inv_def, G144.inv, hx, hc, hh],
      by simp [mul_def, G144.mul, inv_def, G144.inv, hr, hc, hh],
      by simp [mul_def, G144.mul, inv_def, G144.inv, hc], by simp [mul_def, G144.mul, inv_def, G144.inv, hh]⟩

lemma mem_P0_iff (g : G144) : g ∈ P0 ↔ g.x = 0 ∧ g.c = false ∧ g.h = false := by
  constructor
  · intro hg
    let S : Subgroup G144 :=
      { carrier := {g | g.x = 0 ∧ g.c = false ∧ g.h = false}
        one_mem' := ⟨rfl, rfl, rfl⟩
        mul_mem' := by rintro a b ⟨ha⟩ ⟨hb⟩; simp_all [mul_def, G144.mul]
        inv_mem' := by rintro a ⟨ha⟩; simp_all [inv_def, G144.inv] }
    exact (sup_le (fun _ h => ⟨h.1, h.2.2⟩) (fun _ h => ⟨h.2.1, h.2.2⟩) : P0 ≤ S) hg
  · rintro ⟨hx, hc, hh⟩
    rw [show g = ⟨g.q, 0, 0, false, false⟩ * ⟨0, 0, g.r, false, false⟩ from
      G144.ext (by simp [mul_def, G144.mul]) (by simp [mul_def, G144.mul, hx]) (by simp [mul_def, G144.mul])
        (by simp [mul_def, G144.mul, hc]) (by simp [mul_def, G144.mul, hh])]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨rfl, rfl, rfl, rfl⟩) (Subgroup.mem_sup_right ⟨rfl, rfl, rfl, rfl⟩)

lemma card_P0 : Nat.card P0 = 9 := by
  classical
  have e : P0 ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun g => (g.1.q, g.1.r), invFun := fun p => ⟨p0 p.1 p.2, (mem_P0_iff _).2 ⟨rfl, rfl, rfl⟩⟩,
      left_inv := fun g => by obtain ⟨hx, hc, hh⟩ := (mem_P0_iff g.1).1 g.2; exact Subtype.ext (G144.ext rfl hx.symm rfl hc.symm hh.symm),
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

lemma mem_centralizer_P0 (g : G144) : g ∈ Subgroup.centralizer (P0 : Set G144) ↔ g.c = false ∧ g.h = false := by
  constructor
  · intro hg
    have hq := congrArg G144.q (Subgroup.mem_centralizer_iff.mp hg ⟨1, 0, 0, false, false⟩ ((mem_P0_iff _).2 ⟨rfl, rfl, rfl⟩))
    have hr := congrArg G144.r (Subgroup.mem_centralizer_iff.mp hg ⟨0, 0, 1, false, false⟩ ((mem_P0_iff _).2 ⟨rfl, rfl, rfl⟩))
    cases hc : g.c <;> cases hh : g.h <;> simp [hc, hh, mul_def, G144.mul] at hq hr ⊢
    · have : (1 : ZMod 3) = -1 := by linear_combination hq
      revert this; decide
    · have : (1 : ZMod 3) = -1 := by linear_combination hr
      revert this; decide
    · have : (1 : ZMod 3) = -1 := by linear_combination hq
      revert this; decide
  · rintro ⟨hc, hh⟩ p hp; obtain ⟨hx, hpc, hph⟩ := (mem_P0_iff p).1 hp
    apply G144.ext <;> simp [mul_def, G144.mul, hc, hh, hx, hpc, hph] <;> ring

lemma mem_centralizer_Q0 (g : G144) : g ∈ Subgroup.centralizer (Q0 : Set G144) ↔ g.h = false := by
  constructor
  · intro hg
    have hq := congrArg G144.q (Subgroup.mem_centralizer_iff.mp hg ⟨1, 0, 0, false, false⟩ ⟨rfl, rfl, rfl, rfl⟩)
    cases hh : g.h <;> simp [hh, mul_def, G144.mul] at hq ⊢
    have : (1 : ZMod 3) = -1 := by linear_combination hq
    revert this; decide
  · intro hh q hq; rcases hq with ⟨hqx, hqr, hqc, hqh⟩
    cases gc : g.c <;> apply G144.ext <;> simp [mul_def, G144.mul, hh, gc, hqx, hqr, hqc, hqh] <;> ring

instance : CommGroup (Subgroup.centralizer (P0 : Set G144)) where
  mul_comm a b := by
    obtain ⟨hac, hah⟩ := (mem_centralizer_P0 a.1).1 a.2; obtain ⟨hbc, hbh⟩ := (mem_centralizer_P0 b.1).1 b.2
    exact Subtype.ext (G144.ext (by simp [mul_def, G144.mul, hah, hbh, add_comm])
      (by simp [mul_def, G144.mul, hac, hah, hbc, hbh, add_comm])
      (by simp [mul_def, G144.mul, hac, hbc, add_comm]) (by simp [mul_def, G144.mul, hac, hbc]) (by simp [mul_def, G144.mul, hah, hbh]))

lemma three_smul_eq_zero {R : Type*} [Ring R] [Module K3 R] (x : R) : (3 : ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul K3 3 x, show ((3 : ℕ) : K3) = 0 from K3_three, zero_smul]

lemma sub_pow_three_of_commute {R : Type*} [Ring R] [Module K3 R] {x y : R} (h : Commute x y) :
    (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
  have he : y * x = x * y := h.eq.symm
  have h1 : (x - y) ^ 3 = x ^ 3 - (3 : ℕ) • (x ^ 2 * y) + (3 : ℕ) • (x * y ^ 2) - y ^ 3 := by
    have hxyx : x * (y * x) = x * (x * y) := by rw [he]
    have hyxx : y * (x * x) = x * (x * y) := by rw [← mul_assoc, he, mul_assoc, hxyx]
    have hyxy : y * (x * y) = x * (y * y) := by rw [← mul_assoc, he, mul_assoc]
    have hyyx : y * (y * x) = x * (y * y) := by rw [he, hyxy]
    have h3 : ∀ a : R, (3 : ℕ) • a = a + a + a := fun a => by rw [succ_nsmul, two_nsmul]
    rw [show (x - y) ^ 3 = (x - y) * (x - y) * (x - y) by rw [pow_succ, pow_two]]
    rw [show x ^ 3 = x * x * x by rw [pow_succ, pow_two]]
    rw [show y ^ 3 = y * y * y by rw [pow_succ, pow_two]]
    rw [pow_two, pow_two, h3, h3]
    simp only [mul_sub, sub_mul, mul_assoc, hxyx, hyxx, hyxy, hyyx]
    abel
  rw [h1, three_smul_eq_zero, three_smul_eq_zero, sub_zero, add_zero]

lemma add_pow_three_of_commute {R : Type*} [Ring R] [Module K3 R] {x y : R} (h : Commute x y) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h1 := sub_pow_three_of_commute h.neg_right
  have hneg : (-y) ^ 3 = -(y ^ 3) := by rw [pow_succ, pow_two, pow_succ, pow_two]; noncomm_ring
  rw [sub_neg_eq_add, hneg, sub_neg_eq_add] at h1
  exact h1

lemma sum_pow_three_comm {ι R : Type*} [Ring R] [Module K3 R] (s : Finset ι) (f : ι → R)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (f j)) (hpow : ∀ i ∈ s, f i ^ 3 = 0) : (∑ i ∈ s, f i) ^ 3 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_three_of_commute
      (Commute.sum_right _ _ _ fun i hi => hcomm a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi))]
    rw [hpow a (Finset.mem_insert_self a s), ih (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hpow i (Finset.mem_insert_of_mem hi)), add_zero]

lemma center_coeff_conj {M : Type} [Group M] {z : MonoidAlgebra K3 M}
    (hz : z ∈ Subalgebra.center K3 (MonoidAlgebra K3 M)) (g m : M) : z.coeff (g * m * g⁻¹) = z.coeff m := by
  have hconj : MonoidAlgebra.single g (1 : K3) * z * MonoidAlgebra.single g⁻¹ 1 = z := by
    rw [Subalgebra.mem_center_iff.mp hz _, mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, mul_one]
  have hlhs : (MonoidAlgebra.single g (1 : K3) * z * MonoidAlgebra.single g⁻¹ 1).coeff (g * m * g⁻¹) = z.coeff m := by
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (g * m) (fun _ _ => by simp),
        MonoidAlgebra.coeff_single_mul_eq_mul_coeff m (fun _ _ => by simp), one_mul, mul_one]
  rwa [hconj] at hlhs

lemma isBlock_of_mulEquiv {M N : Type} [Group M] [Group N] (e : M ≃* N)
    {b : MonoidAlgebra K3 M} (hb : IsBlock K3 N (MonoidAlgebra.domCongr K3 K3 e b)) : IsBlock K3 M b := by
  let φ : MonoidAlgebra K3 M ≃ₐ[K3] MonoidAlgebra K3 N := MonoidAlgebra.domCongr K3 K3 e
  rcases hb with ⟨hne, hidem, hcent, hprim⟩
  refine ⟨fun h => hne (by simp [h]), φ.injective (by simp [φ, hidem]),
    Subalgebra.mem_center_iff.mpr fun x => φ.injective (by simpa [φ] using (Subalgebra.mem_center_iff.mp hcent (φ x))),
    fun f hf hf2 hfb => ?_⟩
  rcases hprim (φ f) (Subalgebra.mem_center_iff.mpr fun y => by obtain ⟨x, rfl⟩ := φ.surjective y; simpa [φ] using congrArg φ (Subalgebra.mem_center_iff.mp hf x))
    (by simpa [φ] using congrArg φ hf2) (by simpa [φ] using congrArg φ hfb) with h0 | h1
  · exact Or.inl (φ.injective (by simpa [φ] using h0))
  · exact Or.inr (φ.injective (by simpa [φ] using h1))

def topMulEquiv (G : Type) [Group G] : (⊤ : Subgroup G) ≃* G where
  toFun x := x.1; invFun g := ⟨g, trivial⟩; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

lemma single_mul_single_one {M : Type} [Group M] (a b : M) :
    MonoidAlgebra.single a (1 : K3) * MonoidAlgebra.single b 1 = MonoidAlgebra.single (a * b) 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul]

lemma idempotent_of_cube_sub_eq_zero {M : Type} [Group M] {z b : MonoidAlgebra K3 M} {ω : K3}
    (hb_ne : b ≠ 0) (hb_id : b * b = b) (hb_cent : b ∈ Subalgebra.center K3 (MonoidAlgebra K3 M))
    (hz_id : z * z = z) (hz_b : z * b = z) (hcub : (z * b - ω • b) ^ 3 = 0) : z = 0 ∨ z = b := by
  have hcomm : Commute z (ω • b) := Subalgebra.mem_center_iff.mp (Subalgebra.smul_mem _ hb_cent ω) z
  rw [hz_b, sub_pow_three_of_commute hcomm] at hcub
  rw [show z ^ 3 = z from by rw [pow_succ, pow_two, hz_id, hz_id],
      show (ω • b) ^ 3 = (ω ^ 3) • b from by rw [smul_pow, show b ^ 3 = b from by rw [pow_succ, pow_two, hb_id, hb_id]], sub_eq_zero] at hcub
  have hsq : (ω ^ 3 * ω ^ 3 - ω ^ 3) • b = 0 := by
    have hzz : z * z = (ω ^ 3 * ω ^ 3) • b := by rw [hcub, smul_mul_smul_comm, hb_id]
    rw [hz_id, hcub] at hzz; rw [sub_smul, ← hzz, sub_self]
  rcases smul_eq_zero.mp hsq with h0 | hb0
  · rcases mul_eq_zero.mp (by linear_combination h0 : ω ^ 3 * (ω ^ 3 - 1) = 0) with hw | hw
    · exact Or.inl (by rw [hcub, hw, zero_smul])
    · exact Or.inr (by rw [hcub, sub_eq_zero.mp hw, one_smul])
  · exact absurd hb0 hb_ne

def mkPC (q : ZMod 3) (x : ZMod 4) (r : ZMod 3) : Subgroup.centralizer (P0 : Set G144) :=
  ⟨⟨q, x, r, false, false⟩, (mem_centralizer_P0 _).2 ⟨rfl, rfl⟩⟩

lemma isBlock_b_subgroup (M : Subgroup G144) [Fintype M]
    (hPC4 : Subgroup.centralizer (P0 : Set G144) ≤ M) (hcElt : cElt ∈ M)
    (h_case : (∀ m : M, m.1.h = false) ∨ (∀ g : G144, g ∈ M)) :
    IsBlock K3 M ((2 : K3) • (1 - MonoidAlgebra.single (⟨x2, hPC4 ((mem_centralizer_P0 x2).2 ⟨rfl, rfl⟩)⟩ : M) 1)) := by
  classical
  let mkM : ZMod 3 → ZMod 4 → ZMod 3 → M := fun q x r => ⟨(mkPC q x r).1, hPC4 (mkPC q x r).2⟩
  let x0M : M := mkM 0 1 0; let x2M : M := mkM 0 2 0; let cM : M := ⟨cElt, hcElt⟩
  let s2 : MonoidAlgebra K3 M := MonoidAlgebra.single x2M 1
  let bM : MonoidAlgebra K3 M := (2 : K3) • (1 - s2)
  have hx2_ne : x2M ≠ 1 := fun h => by have : (2 : ZMod 4) = 0 := congrArg (fun u : M => u.1.x) h; revert this; decide
  have hb_ne : bM ≠ 0 := fun h => by
    have hc := congrArg (fun u : MonoidAlgebra K3 M => u.coeff 1) h
    simp only [bM, s2, coeff_two_one_sub, if_true, hx2_ne, if_false, sub_zero, mul_one,
      MonoidAlgebra.coeff_zero] at hc
    exact K3_two_ne_zero hc
  have hs2_sq : s2 * s2 = 1 := by rw [single_mul_single_one, show x2M * x2M = 1 from Subtype.ext x2_sq, ← MonoidAlgebra.one_def]
  have hb_id : bM * bM = bM := by
    have h1 : (1 - s2) * (1 - s2) = (2 : K3) • (1 - s2) := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hs2_sq, two_smul]
      abel
    rw [smul_mul_smul_comm, K3_two_mul_two, one_smul, h1]
  have hb_cent : bM ∈ Subalgebra.center K3 (MonoidAlgebra K3 M) :=
    Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.mem_center_iff.mpr fun w =>
      ((MonoidAlgebra.single_commute (fun m' => Subtype.ext (x2_central m'.1)) (fun _ => Commute.all _ _)) w).symm.eq)) 2
  have hs2_b : s2 * bM = -bM := by
    calc s2 * bM = (2 : K3) • (s2 - s2 * s2) := by rw [mul_smul_comm, mul_sub, mul_one]
      _ = -bM := by rw [hs2_sq]; simp only [bM, smul_sub, neg_sub]
  have h1s2_b : (1 + s2) * bM = 0 := by rw [add_mul, one_mul, hs2_b, add_neg_cancel]
  refine ⟨hb_ne, hb_id, hb_cent, fun z hz hz2 hzb => ?_⟩
  let ω : K3 := ∑ p : ZMod 3 × ZMod 3, (z.coeff (mkM p.1 0 p.2) - z.coeff (mkM p.1 2 p.2))
  let z02 : MonoidAlgebra K3 M := ∑ p : ZMod 3 × ZMod 3,
    (z.coeff (mkM p.1 0 p.2) • MonoidAlgebra.single (mkM p.1 0 p.2) 1 + z.coeff (mkM p.1 2 p.2) • MonoidAlgebra.single (mkM p.1 2 p.2) 1)
  let z13 : MonoidAlgebra K3 M := ∑ p : ZMod 3 × ZMod 3,
    (z.coeff (mkM p.1 1 p.2) • MonoidAlgebra.single (mkM p.1 1 p.2) 1 + z.coeff (mkM p.1 3 (-p.2)) • MonoidAlgebra.single (mkM p.1 3 (-p.2)) 1)
  let zxor : MonoidAlgebra K3 M := ∑ g ∈ Finset.univ.filter (fun m : M => xor m.1.c m.1.h = true), z.coeff g • MonoidAlgebra.single g 1
  let z11 : MonoidAlgebra K3 M := ∑ g ∈ Finset.univ.filter (fun m : M => m.1.c = true ∧ m.1.h = true), z.coeff g • MonoidAlgebra.single g 1
  have hz_split : z = z02 + z13 + zxor + z11 := by
    have hz_all : z = ∑ g : M, z.coeff g • MonoidAlgebra.single g 1 := by ext m; simp [MonoidAlgebra.coeff_single]
    have h00 : z02 + z13 = ∑ g ∈ Finset.univ.filter (fun m : M => m.1.c = false ∧ m.1.h = false), z.coeff g • MonoidAlgebra.single g 1 := by
      have hre : (∑ p : ZMod 3 × ZMod 3, z.coeff (mkM p.1 3 (-p.2)) • MonoidAlgebra.single (mkM p.1 3 (-p.2)) (1 : K3)) =
          ∑ p : ZMod 3 × ZMod 3, z.coeff (mkM p.1 3 p.2) • MonoidAlgebra.single (mkM p.1 3 p.2) (1 : K3) :=
        Finset.sum_bij (fun p _ => (p.1, -p.2)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 (neg_inj.mp (Prod.mk.inj h).2))
          (fun y _ => ⟨(y.1, -y.2), Finset.mem_univ _, Prod.ext rfl (neg_neg _)⟩) (fun _ _ => rfl)
      have hz4 : ∀ f : ZMod 4 → MonoidAlgebra K3 M, (∑ x : ZMod 4, f x) = f 0 + f 1 + f 2 + f 3 := fun f => by
        rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]; abel
      rw [show z02 + z13 = ∑ p : ZMod 3 × ZMod 3, ∑ x : ZMod 4, z.coeff (mkM p.1 x p.2) • MonoidAlgebra.single (mkM p.1 x p.2) 1 from by
        simp only [z02, z13, Finset.sum_add_distrib, hre, hz4]; abel, ← Finset.sum_product']
      exact (Finset.sum_bij (fun g _ => ((g.1.q, g.1.r), g.1.x)) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by rw [Finset.mem_filter] at ha hb; exact Subtype.ext (G144.ext (congrArg (fun t => t.1.1) h) (congrArg Prod.snd h) (congrArg (fun t => t.1.2) h) (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)))
        (fun y _ => ⟨mkM y.1.1 y.2 y.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩)
        (fun g hg => by rw [Finset.mem_filter] at hg; rw [show mkM g.1.q g.1.x g.1.r = g from Subtype.ext (G144.ext rfl rfl rfl hg.2.1.symm hg.2.2.symm)])).symm
    rw [hz_all, h00, add_assoc]
    simp only [zxor, z11, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by cases g.1.c <;> cases g.1.h <;> simp
  have hzx_zero : zxor * bM = 0 := by
    have h2 : (2 : K3) • (zxor * bM) = 0 := by
      have hre : zxor = ∑ g ∈ Finset.univ.filter (fun m : M => xor m.1.c m.1.h = true), z.coeff g • MonoidAlgebra.single (x2M * g) 1 :=
        (Finset.sum_bij (fun g _ => x2M * g)
          (fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.mem_filter] at hg; simpa [x2M, mkM, mkPC, mul_def, G144.mul] using hg.2⟩)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun g hg => ⟨x2M * g, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.mem_filter] at hg; simpa [x2M, mkM, mkPC, mul_def, G144.mul] using hg.2⟩,
            by rw [← mul_assoc, show x2M * x2M = 1 from Subtype.ext x2_sq, one_mul]⟩)
          (fun g hg => by rw [Finset.mem_filter] at hg; have hc := center_coeff_conj hz x0M g; rw [show x0M * g * x0M⁻¹ = x2M * g from Subtype.ext (x0_conj_xor hg.2)] at hc; rw [hc])).symm
      calc (2 : K3) • (zxor * bM) = (zxor + zxor) * bM := by rw [two_smul, add_mul]
        _ = ∑ g ∈ Finset.univ.filter (fun m : M => xor m.1.c m.1.h = true), z.coeff g • (MonoidAlgebra.single g 1 * ((1 + s2) * bM)) := by
            conv_lhs => lhs; rhs; rw [hre]
            rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, ← add_mul, ← mul_assoc, mul_add, mul_one,
              single_mul_single_one, show g * x2M = x2M * g from Subtype.ext (x2_central g.1).symm]
        _ = 0 := Finset.sum_eq_zero fun g _ => by rw [h1s2_b, mul_zero, smul_zero]
    exact (smul_eq_zero.mp h2).resolve_left K3_two_ne_zero
  let ιM : MonoidAlgebra K3 (Subgroup.centralizer (P0 : Set G144)) →ₐ[K3] MonoidAlgebra K3 M :=
    MonoidAlgebra.mapDomainAlgHom K3 K3 (Subgroup.inclusion hPC4)
  let u0 : MonoidAlgebra K3 (Subgroup.centralizer (P0 : Set G144)) := ∑ p : ZMod 3 × ZMod 3,
    ((z.coeff (mkM p.1 0 p.2) - z.coeff (mkM p.1 2 p.2)) • (MonoidAlgebra.single (mkPC p.1 0 p.2) 1 - 1) +
     z.coeff (mkM p.1 1 p.2) • (MonoidAlgebra.single (mkPC p.1 1 p.2) 1 - MonoidAlgebra.single (mkPC p.1 1 (-p.2)) 1))
  have hu0_cube : u0 ^ 3 = 0 := sum_pow_three_comm _ _ (fun _ _ _ _ => Commute.all _ _) fun p _ => by
    have hp0_3 : mkPC p.1 0 p.2 ^ 3 = 1 := Subtype.ext <| by
      rw [pow_succ, pow_two]; apply G144.ext <;> simp [mkPC, mul_def, G144.mul, one_def, zmod3_add3]
    have hp1_3 : mkPC p.1 1 p.2 ^ 3 = mkPC 0 3 0 := Subtype.ext <| by
      rw [pow_succ, pow_two]; apply G144.ext <;> simp [mkPC, mul_def, G144.mul, zmod3_add3]; decide
    have hp1m_3 : mkPC p.1 1 (-p.2) ^ 3 = mkPC 0 3 0 := Subtype.ext <| by
      rw [pow_succ, pow_two]; apply G144.ext <;> simp [mkPC, mul_def, G144.mul, zmod3_add3]; decide
    have hA : (MonoidAlgebra.single (mkPC p.1 0 p.2) (1 : K3) - 1) ^ 3 = 0 := by
      rw [sub_pow_three_of_commute (Commute.all _ _), MonoidAlgebra.single_pow, one_pow, hp0_3,
        one_pow, ← MonoidAlgebra.one_def, sub_self]
    have hB : (MonoidAlgebra.single (mkPC p.1 1 p.2) (1 : K3) - MonoidAlgebra.single (mkPC p.1 1 (-p.2)) 1) ^ 3 = 0 := by
      rw [sub_pow_three_of_commute (Commute.all _ _), MonoidAlgebra.single_pow, MonoidAlgebra.single_pow,
        one_pow, hp1_3, hp1m_3, sub_self]
    rw [add_pow_three_of_commute (Commute.all _ _), smul_pow, hA, smul_zero, zero_add, smul_pow, hB, smul_zero]
  have hu0_eq : ιM u0 * bM = (z02 + z13) * bM - ω • bM := by
    have him : ∀ q x r, ιM (MonoidAlgebra.single (mkPC q x r) (1 : K3)) = MonoidAlgebra.single (mkM q x r) 1 := fun _ _ _ => by
      simp only [ιM, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]; rfl
    have hp2_mul : ∀ q r, mkM q 2 r = mkM q 0 r * x2M := fun q r => Subtype.ext <|
      G144.ext (by simp [mkM, mkPC, x2M, mul_def, G144.mul]) (by simp [mkM, mkPC, x2M, mul_def, G144.mul]) (by simp [mkM, mkPC, x2M, mul_def, G144.mul]) rfl rfl
    have hp3_mul : ∀ q r, mkM q 3 (-r) = mkM q 1 (-r) * x2M := fun q r => Subtype.ext <|
      G144.ext (by simp [mkM, mkPC, x2M, mul_def, G144.mul]) (by simp [mkM, mkPC, x2M, mul_def, G144.mul]; ring) (by simp [mkM, mkPC, x2M, mul_def, G144.mul]) rfl rfl
    have hc_conj : ∀ q r, z.coeff (mkM q 3 (-r)) = z.coeff (mkM q 1 r) := fun q r => by
      have h := center_coeff_conj hz cM (mkM q 1 r)
      rwa [show cM * mkM q 1 r * cM⁻¹ = mkM q 3 (-r) from Subtype.ext (by apply G144.ext <;> simp [cM, cElt, mkM, mkPC, mul_def, G144.mul, inv_def, G144.inv]; decide)] at h
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, map_sum, Finset.sum_mul]
    simp only [map_add, map_smul, map_sub, map_one, him, ω, Finset.sum_smul, sub_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hm2 : MonoidAlgebra.single (mkM p.1 2 p.2) (1 : K3) * bM = -(MonoidAlgebra.single (mkM p.1 0 p.2) 1 * bM) := by
      rw [hp2_mul, ← single_mul_single_one, mul_assoc, hs2_b, mul_neg]
    have hm3 : MonoidAlgebra.single (mkM p.1 3 (-p.2)) (1 : K3) * bM = -(MonoidAlgebra.single (mkM p.1 1 (-p.2)) 1 * bM) := by
      rw [hp3_mul, ← single_mul_single_one, mul_assoc, hs2_b, mul_neg]
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hc_conj, hm2, hm3, smul_sub, smul_neg]
    abel
  have hcube_zero : (z * bM - ω • bM) ^ 3 = 0 := by
    rw [show z * bM - ω • bM = ιM u0 * bM + z11 * bM from by rw [hz_split, add_mul, add_mul, hzx_zero, add_zero, hu0_eq]; abel]
    rcases h_case with hno_h | hall
    · have hz11 : z11 = 0 := Finset.sum_eq_zero fun g hg => by rw [Finset.mem_filter] at hg; exact absurd (hno_h g) (by simp [hg.2.2])
      rw [hz11, zero_mul, add_zero, Commute.mul_pow (Subalgebra.mem_center_iff.mp hb_cent (ιM u0)), ← map_pow, hu0_cube, map_zero, zero_mul]
    · let g11 : ZMod 4 → M := fun x => ⟨⟨0, x, 0, true, true⟩, hall _⟩
      let Psum : MonoidAlgebra K3 M := ∑ p : ZMod 3 × ZMod 3, MonoidAlgebra.single (mkM p.1 0 p.2) 1
      have hP_sq : Psum * Psum = 0 := by
        rw [Finset.sum_mul]
        have hstep : ∀ p : ZMod 3 × ZMod 3, MonoidAlgebra.single (mkM p.1 0 p.2) (1 : K3) * Psum = Psum := fun p => by
          rw [Finset.mul_sum]; refine Finset.sum_bij (fun p' _ => (p.1 + p'.1, p.2 + p'.2)) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h)))
            (fun y _ => ⟨(y.1 - p.1, y.2 - p.2), Finset.mem_univ _, Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩)
            (fun p' _ => by
              rw [single_mul_single_one, show mkM p.1 0 p.2 * mkM p'.1 0 p'.2 = mkM (p.1 + p'.1) 0 (p.2 + p'.2) from
                Subtype.ext (by apply G144.ext <;> simp [mkM, mkPC, mul_def, G144.mul])])
        simp only [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
        change (9 : ℕ) • Psum = 0
        rw [← Nat.cast_smul_eq_nsmul K3 9 Psum, show ((9 : ℕ) : K3) = (3 : K3) * 3 by norm_num, K3_three, zero_mul, zero_smul]
      have hP_comm : ∀ x : ZMod 4, Commute Psum (MonoidAlgebra.single (g11 x) 1) := fun x => by
        rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_bij (fun p _ => (-p.1, -p.2)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Prod.ext (neg_inj.mp (congrArg Prod.fst h)) (neg_inj.mp (congrArg Prod.snd h)))
          (fun y _ => ⟨(-y.1, -y.2), Finset.mem_univ _, Prod.ext (neg_neg _) (neg_neg _)⟩)
          (fun p _ => by rw [single_mul_single_one, single_mul_single_one]; congr 1; apply Subtype.ext; apply G144.ext <;> simp [mkM, mkPC, g11, mul_def, G144.mul])
      have hP_comm_pc : ∀ q x' r x, Commute (MonoidAlgebra.single (mkM q x' r) (1 : K3)) (Psum * MonoidAlgebra.single (g11 x) 1) := fun q x' r x => by
        rw [Commute, SemiconjBy, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_bij (fun p _ => (p.1 + 2 * q, p.2 + 2 * r)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h)))
          (fun y _ => ⟨(y.1 - 2 * q, y.2 - 2 * r), Finset.mem_univ _, Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩)
          (fun p _ => by
            rw [single_mul_single_one, single_mul_single_one, single_mul_single_one, single_mul_single_one]
            congr 1; apply Subtype.ext; apply G144.ext <;> simp [mkM, mkPC, g11, mul_def, G144.mul] <;> ring_nf
            all_goals (have h3 : (3 : ZMod 3) = 0 := by decide); try linear_combination -q * h3; try linear_combination -r * h3)
      let W : MonoidAlgebra K3 M := ∑ x : ZMod 4, z.coeff (g11 x) • MonoidAlgebra.single (g11 x) 1
      have hz11_eq : z11 = Psum * W := by
        have hcoeff : ∀ g : M, g.1.c = true → g.1.h = true → z.coeff g = z.coeff (g11 g.1.x) := fun g hc hh => by
          have hc1 := center_coeff_conj hz (mkM (2 * g.1.q) 0 (2 * g.1.r)) (g11 g.1.x)
          have hconj : mkM (2 * g.1.q) 0 (2 * g.1.r) * g11 g.1.x * (mkM (2 * g.1.q) 0 (2 * g.1.r))⁻¹ = g := by
            apply Subtype.ext; apply G144.ext <;> simp [mkM, mkPC, g11, mul_def, G144.mul, inv_def, G144.inv, hc, hh] <;> ring_nf
            all_goals (have h4 : (4 : ZMod 3) = 1 := by decide); try rw [h4, mul_one]
          rwa [hconj] at hc1
        rw [Finset.sum_mul]; simp only [W, Finset.mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun g _ => ((g.1.q, g.1.r), g.1.x)) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by rw [Finset.mem_filter] at ha hb; exact Subtype.ext (G144.ext (congrArg (fun t => t.1.1) h) (congrArg Prod.snd h) (congrArg (fun t => t.1.2) h) (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)))
          (fun y _ => ⟨mkM y.1.1 0 y.1.2 * g11 y.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [mkM, mkPC, g11, mul_def, G144.mul]⟩, by simp [mkM, mkPC, g11, mul_def, G144.mul]⟩)
          (fun g hg => by rw [Finset.mem_filter] at hg; rw [hcoeff g hg.2.1 hg.2.2, mul_smul_comm, single_mul_single_one]; congr 2; apply Subtype.ext; apply G144.ext <;> simp [mkM, mkPC, g11, mul_def, G144.mul, hg.2.1, hg.2.2])
      have hcomm_uv : Commute (ιM u0 * bM) (z11 * bM) := by
        have him : ∀ q x r, ιM (MonoidAlgebra.single (mkPC q x r) (1 : K3)) = MonoidAlgebra.single (mkM q x r) 1 := fun _ _ _ => by
          simp only [ιM, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]; rfl
        rw [hz11_eq]; refine Commute.mul_right (Commute.mul_left ?_ (Subalgebra.mem_center_iff.mp hb_cent _).symm) (Subalgebra.mem_center_iff.mp hb_cent _)
        rw [show Psum * W = ∑ x : ZMod 4, z.coeff (g11 x) • (Psum * MonoidAlgebra.single (g11 x) 1) from by simp only [W, Finset.mul_sum, mul_smul_comm]]
        refine Commute.sum_right _ _ _ fun x _ => Commute.smul_right ?_ _
        rw [map_sum]; refine Commute.sum_left _ _ _ fun p _ => ?_
        simp only [map_add, map_smul, map_sub, map_one, him]
        exact Commute.add_left
          (Commute.smul_left (Commute.sub_left (hP_comm_pc _ _ _ _) (Commute.one_left _)) _)
          (Commute.smul_left (Commute.sub_left (hP_comm_pc _ _ _ _) (hP_comm_pc _ _ _ _)) _)
      have hPW_sq : (Psum * W) ^ 2 = 0 := by
        rw [Commute.mul_pow (Commute.sum_right _ _ _ fun x _ => Commute.smul_right (hP_comm x) _), sq, hP_sq, zero_mul]
      rw [add_pow_three_of_commute hcomm_uv, Commute.mul_pow (Subalgebra.mem_center_iff.mp hb_cent (ιM u0)),
        ← map_pow, hu0_cube, map_zero, zero_mul, hz11_eq, Commute.mul_pow (Subalgebra.mem_center_iff.mp hb_cent (Psum * W)),
        show (Psum * W) ^ 3 = Psum * W * (Psum * W) ^ 2 by rw [pow_succ'], hPW_sq, mul_zero, zero_mul, add_zero]
  exact idempotent_of_cube_sub_eq_zero hb_ne hb_id hb_cent hz2 hzb hcube_zero

lemma isBlock_e_PC4 (i : K3) (hi : i * i + 1 = 0) :
    IsBlock K3 (Subgroup.centralizer (P0 : Set G144))
      (1 - i • MonoidAlgebra.single (mkPC 0 1 0) 1 - MonoidAlgebra.single (mkPC 0 2 0) 1 + i • MonoidAlgebra.single (mkPC 0 3 0) 1) := by
  classical
  let x1 := mkPC 0 1 0; let x2P := mkPC 0 2 0; let x3P := mkPC 0 3 0
  let s1 : MonoidAlgebra K3 _ := MonoidAlgebra.single x1 1; let s2 : MonoidAlgebra K3 _ := MonoidAlgebra.single x2P 1; let s3 : MonoidAlgebra K3 _ := MonoidAlgebra.single x3P 1
  let e : MonoidAlgebra K3 (Subgroup.centralizer (P0 : Set G144)) := 1 - i • s1 - s2 + i • s3
  have hx1_ne : x1 ≠ 1 := fun h => by have : (1 : ZMod 4) = 0 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx2_ne : x2P ≠ 1 := fun h => by have : (2 : ZMod 4) = 0 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx3_ne : x3P ≠ 1 := fun h => by have : (3 : ZMod 4) = 0 := congrArg (fun u => u.1.x) h; revert this; decide
  have he_ne : e ≠ 0 := fun h => by
    have hc := congrArg (fun u : MonoidAlgebra K3 _ => u.coeff 1) h
    simp [e, s1, s2, s3, hx1_ne, hx2_ne, hx3_ne] at hc
  have hs1s1 : s1 * s1 = s2 := by
    rw [single_mul_single_one, show x1 * x1 = x2P from Subtype.ext (by apply G144.ext <;> simp [x1, x2P, mkPC, mul_def, G144.mul]; decide)]
  have hs1s2 : s1 * s2 = s3 := by
    rw [single_mul_single_one, show x1 * x2P = x3P from Subtype.ext (by apply G144.ext <;> simp [x1, x2P, x3P, mkPC, mul_def, G144.mul]; decide)]
  have hs1s3 : s1 * s3 = 1 := by
    rw [single_mul_single_one, show x1 * x3P = 1 from Subtype.ext (by apply G144.ext <;> simp [x1, x3P, mkPC, mul_def, G144.mul, one_def]; decide), ← MonoidAlgebra.one_def]
  have hi2 : i * i = -1 := by linear_combination hi
  have hs1e : s1 * e = i • e := by
    calc s1 * e = s1 - i • s2 - s3 + i • 1 := by simp only [e, mul_add, mul_sub, mul_one, mul_smul_comm, hs1s1, hs1s2, hs1s3]
      _ = i • (1 - i • s1 - s2 + i • s3) := by
            simp only [smul_add, smul_sub, smul_smul, hi2, neg_one_smul]
            abel
  have hs2e : s2 * e = -e := by rw [← hs1s1, mul_assoc, hs1e, mul_smul_comm, hs1e, smul_smul, hi2, neg_one_smul]
  have hs3e : s3 * e = (-i) • e := by rw [← hs1s2, mul_comm s1 s2, mul_assoc, hs1e, mul_smul_comm, hs2e, smul_neg, neg_smul]
  have he_id : e * e = e := by
    calc e * e = e - i • (i • e) - (-e) + i • ((-i) • e) := by rw [add_mul, sub_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, hs1e, hs2e, hs3e]
      _ = e := by
            rw [smul_smul, smul_smul, mul_neg, hi2, neg_neg, one_smul, neg_one_smul]
            have h3e : (3 : ℕ) • e = e + e + e := by rw [succ_nsmul, two_nsmul]
            rw [show e - -e - -e + e = (3 : ℕ) • e + e by rw [h3e]; abel, three_smul_eq_zero, zero_add]
  refine ⟨he_ne, he_id, Subalgebra.mem_center_iff.mpr fun _ => mul_comm _ _, fun z _ hz2 hze => ?_⟩
  let c : ZMod 3 × ZMod 3 → K3 := fun p => z.coeff (mkPC p.1 0 p.2) + i * z.coeff (mkPC p.1 1 p.2) - z.coeff (mkPC p.1 2 p.2) - i * z.coeff (mkPC p.1 3 p.2)
  have hz_all : z = ∑ p : ZMod 3 × ZMod 3, ∑ x : ZMod 4, z.coeff (mkPC p.1 x p.2) • MonoidAlgebra.single (mkPC p.1 x p.2) 1 := by
    have h1 : z = ∑ g : Subgroup.centralizer (P0 : Set G144), z.coeff g • MonoidAlgebra.single g 1 := by
      ext m; simp [MonoidAlgebra.coeff_single]
    conv_lhs => rw [h1]
    rw [← Finset.sum_product']
    exact Finset.sum_bij (fun g _ => ((g.1.q, g.1.r), g.1.x)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by obtain ⟨hac, hah⟩ := (mem_centralizer_P0 a.1).1 a.2; obtain ⟨hbc, hbh⟩ := (mem_centralizer_P0 b.1).1 b.2; exact Subtype.ext (G144.ext (congrArg (fun t => t.1.1) h) (congrArg Prod.snd h) (congrArg (fun t => t.1.2) h) (hac.trans hbc.symm) (hah.trans hbh.symm)))
      (fun y _ => ⟨mkPC y.1.1 y.2 y.1.2, Finset.mem_univ _, rfl⟩)
      (fun g _ => by
        obtain ⟨hc, hh⟩ := (mem_centralizer_P0 g.1).1 g.2
        have hg : g = mkPC g.1.q g.1.x g.1.r := Subtype.ext (G144.ext rfl rfl rfl hc hh)
        conv_lhs => rw [hg])
  have hz4 : ∀ f : ZMod 4 → MonoidAlgebra K3 (Subgroup.centralizer (P0 : Set G144)),
      (∑ x : ZMod 4, f x) = f 0 + f 1 + f 2 + f 3 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; abel
  have hze_eq : z * e - (∑ p : ZMod 3 × ZMod 3, c p) • e = (∑ p : ZMod 3 × ZMod 3, c p • (MonoidAlgebra.single (mkPC p.1 0 p.2) (1 : K3) - 1)) * e := by
    have hm : ∀ q x r, mkPC q x r = mkPC q 0 r * mkPC 0 x 0 := fun q x r => Subtype.ext <|
      G144.ext (by simp [mkPC, mul_def, G144.mul]) (by simp [mkPC, mul_def, G144.mul]) (by simp [mkPC, mul_def, G144.mul]) rfl rfl
    rw [hz_all, Finset.sum_mul, Finset.sum_mul]; simp only [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hm1 : MonoidAlgebra.single (mkPC p.1 1 p.2) (1 : K3) * e = i • (MonoidAlgebra.single (mkPC p.1 0 p.2) 1 * e) := by
      rw [hm, ← single_mul_single_one, mul_assoc, hs1e, mul_smul_comm]
    have hm2 : MonoidAlgebra.single (mkPC p.1 2 p.2) (1 : K3) * e = -(MonoidAlgebra.single (mkPC p.1 0 p.2) 1 * e) := by
      rw [hm, ← single_mul_single_one, mul_assoc, hs2e, mul_neg]
    have hm3 : MonoidAlgebra.single (mkPC p.1 3 p.2) (1 : K3) * e = (-i) • (MonoidAlgebra.single (mkPC p.1 0 p.2) 1 * e) := by
      rw [hm, ← single_mul_single_one, mul_assoc, hs3e, mul_smul_comm]
    rw [hz4, add_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hm1, hm2, hm3]
    dsimp only [c]
    simp only [sub_smul, add_smul, smul_sub, sub_mul, add_mul, smul_mul_assoc, one_mul, smul_smul,
      smul_neg, neg_smul, mul_comm i]
    abel
  have hcub : (z * e - (∑ p : ZMod 3 × ZMod 3, c p) • e) ^ 3 = 0 := by
    rw [hze_eq, mul_pow, show (∑ p : ZMod 3 × ZMod 3, c p • (MonoidAlgebra.single (mkPC p.1 0 p.2) (1 : K3) - 1)) ^ 3 = 0 from
      sum_pow_three_comm _ _ (fun _ _ _ _ => Commute.all _ _) fun p _ => by
        have hp3 : mkPC p.1 0 p.2 ^ 3 = 1 := Subtype.ext <| by
          rw [pow_succ, pow_two]; apply G144.ext <;> simp [mkPC, mul_def, G144.mul, one_def, zmod3_add3]
        have hA : (MonoidAlgebra.single (mkPC p.1 0 p.2) (1 : K3) - 1) ^ 3 = 0 := by
          rw [sub_pow_three_of_commute (Commute.all _ _), MonoidAlgebra.single_pow, one_pow, hp3,
            one_pow, ← MonoidAlgebra.one_def, sub_self]
        rw [smul_pow, hA, smul_zero], zero_mul]
  exact idempotent_of_cube_sub_eq_zero he_ne he_id (Subalgebra.mem_center_iff.mpr fun _ => mul_comm _ _) hz2 hze hcub

end OMA.P_mo_422841

open OMA.P_mo_422841

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422841.main) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨i, hi⟩ := exists_sqrt_neg_one
  let b : MonoidAlgebra K3 G144 := (2 : K3) • (1 - MonoidAlgebra.single x2 1)
  have hb : IsBlock K3 G144 b := isBlock_of_mulEquiv (topMulEquiv G144).symm <| by
    have hdom : MonoidAlgebra.domCongr K3 K3 (topMulEquiv G144).symm b =
        (2 : K3) • (1 - MonoidAlgebra.single (⟨x2, Subgroup.mem_top x2⟩ : (⊤ : Subgroup G144)) 1) := by
      ext m
      simp only [b, MonoidAlgebra.coeff_domCongr, coeff_two_one_sub, topMulEquiv,
        MulEquiv.symm_symm, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      have h1 : ((1 : G144) = m.1) ↔ ((1 : (⊤ : Subgroup G144)) = m) :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have h2 : (x2 = m.1) ↔ ((⟨x2, Subgroup.mem_top x2⟩ : (⊤ : Subgroup G144)) = m) :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases hm1 : (1 : (⊤ : Subgroup G144)) = m <;>
        by_cases hm2 : (⟨x2, Subgroup.mem_top x2⟩ : (⊤ : Subgroup G144)) = m <;>
        simp [h1, h2, hm1, hm2]
    rw [hdom]
    exact isBlock_b_subgroup ⊤ (fun _ _ => trivial) trivial (Or.inr fun _ => trivial)
  let x1P := mkPC 0 1 0; let x2P := mkPC 0 2 0; let x3P := mkPC 0 3 0
  let e : MonoidAlgebra K3 (Subgroup.centralizer (P0 : Set G144)) := 1 - i • MonoidAlgebra.single x1P 1 - MonoidAlgebra.single x2P 1 + i • MonoidAlgebra.single x3P 1
  have hbrP : brauerHom K3 G144 P0 b = (2 : K3) • (1 - MonoidAlgebra.single x2P 1) := by
    ext m
    simp only [brauerHom, b, MonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply, coeff_two_one_sub]
    have h1 : ((1 : G144) = m.1) ↔ ((1 : Subgroup.centralizer (P0 : Set G144)) = m) :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have h2 : (x2 = m.1) ↔ (x2P = m) := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    by_cases hm1 : (1 : Subgroup.centralizer (P0 : Set G144)) = m <;>
      by_cases hm2 : x2P = m <;> simp [h1, h2, hm1, hm2]
  have hx2e : MonoidAlgebra.single x2P (1 : K3) * e = -e := by
    have hs1 : MonoidAlgebra.single x2P (1 : K3) * MonoidAlgebra.single x1P 1 = MonoidAlgebra.single x3P 1 := by
      rw [single_mul_single_one, show x2P * x1P = x3P from Subtype.ext (by apply G144.ext <;> simp [x1P, x2P, x3P, mkPC, mul_def, G144.mul]; decide)]
    have hs2 : MonoidAlgebra.single x2P (1 : K3) * MonoidAlgebra.single x2P 1 = 1 := by
      rw [single_mul_single_one, show x2P * x2P = 1 from Subtype.ext x2_sq, ← MonoidAlgebra.one_def]
    have hs3 : MonoidAlgebra.single x2P (1 : K3) * MonoidAlgebra.single x3P 1 = MonoidAlgebra.single x1P 1 := by
      rw [single_mul_single_one, show x2P * x3P = x1P from Subtype.ext (by apply G144.ext <;> simp [x1P, x2P, x3P, mkPC, mul_def, G144.mul]; decide)]
    simp only [e, mul_add, mul_sub, mul_one, mul_smul_comm, hs1, hs2, hs3]; abel
  have hbrP_e : brauerHom K3 G144 P0 b * e = e := by
    rw [hbrP, smul_mul_assoc, sub_mul, one_mul, hx2e, sub_neg_eq_add,
      show e + e = (2 : K3) • e from (two_smul K3 e).symm, smul_smul, K3_two_mul_two, one_smul]
  have hP_pair : IsBrauerPair 3 K3 G144 b P0 e :=
    ⟨IsPGroup.of_card_dvd_pow (n := 2) (by rw [card_P0]; decide), isBlock_e_PC4 i hi, hbrP_e⟩
  have hbrauer_le : ∀ {X Y : Sigma (fun A : Subgroup G144 => MonoidAlgebra K3 (Subgroup.centralizer (A : Set G144)))},
      Relation.ReflTransGen (NormalBrauerLE K3 G144) X Y → X.1 ≤ Y.1 := fun h => by
    induction h with
    | refl => exact le_rfl
    | tail _ h' ih => exact ih.trans h'.1
  have hP_max : IsMaximalBrauerPair 3 K3 G144 b P0 e := ⟨hP_pair, fun P' e' hP' hle => by
    have hsub : P0 ≤ P' := hbrauer_le hle
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hP'.1
    have hcard : Nat.card P' ∣ 144 := by rw [← card_G144, ← Nat.card_eq_fintype_card (α := G144)]; exact P'.card_subgroup_dvd_card
    have hcop : Nat.Coprime (Nat.card P') 16 := ((by decide : Nat.Coprime 16 3).pow_right n).symm.coprime_dvd_left hn
    have hle9 : Fintype.card P' ≤ 9 := Nat.card_eq_fintype_card (α := P') ▸ Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_left (by simpa [mul_comm 16 9] using hcard))
    have hcardP0 : Fintype.card P0 = 9 := by rw [← Nat.card_eq_fintype_card, card_P0]
    have hfin : (Finset.univ.filter (· ∈ P0) : Finset G144) = Finset.univ.filter (· ∈ P') :=
      Finset.eq_of_subset_of_card_le (fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub (Finset.mem_filter.1 hg).2⟩)
        (by rw [Fintype.card_subtype] at hle9 hcardP0; omega)
    ext g; simpa [Finset.ext_iff] using (Finset.ext_iff.mp hfin g).symm⟩
  let x2Q : Subgroup.centralizer (Q0 : Set G144) := ⟨x2, (mem_centralizer_Q0 _).2 rfl⟩
  let bQ : MonoidAlgebra K3 (Subgroup.centralizer (Q0 : Set G144)) := (2 : K3) • (1 - MonoidAlgebra.single x2Q 1)
  have hbQ : IsBlock K3 _ bQ := isBlock_b_subgroup _ (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr le_sup_left)) ((mem_centralizer_Q0 _).2 rfl) (Or.inl fun m => (mem_centralizer_Q0 m.1).1 m.2)
  have hbrQ : brauerHom K3 G144 Q0 b = bQ := by
    ext m
    simp only [brauerHom, b, bQ, MonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply, coeff_two_one_sub]
    have h1 : ((1 : G144) = m.1) ↔ ((1 : Subgroup.centralizer (Q0 : Set G144)) = m) :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have h2 : (x2 = m.1) ↔ (x2Q = m) := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    by_cases hm1 : (1 : Subgroup.centralizer (Q0 : Set G144)) = m <;>
      by_cases hm2 : x2Q = m <;> simp [h1, h2, hm1, hm2]
  have hQ_pair : IsBrauerPair 3 K3 G144 b Q0 bQ :=
    ⟨fun q => by
      obtain ⟨k, hk⟩ := hP_pair.1 ⟨q.1, (le_sup_left : Q0 ≤ P0) q.2⟩
      exact ⟨k, Subtype.ext (by simpa [Subgroup.coe_pow] using congrArg Subtype.val hk)⟩,
     hbQ, by rw [hbrQ, hbQ.2.1]⟩
  have hiota_bQ : iota K3 G144 _ bQ = b := by simp [iota, bQ, b, x2Q, map_smul, map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  have h_stab : ∀ g : G144, MonoidAlgebra.single g (1 : K3) * iota K3 G144 _ bQ * MonoidAlgebra.single g⁻¹ 1 = iota K3 G144 _ bQ := fun g => by
    rw [hiota_bQ, Subalgebra.mem_center_iff.mp hb.2.2.1 _, mul_assoc, single_mul_single_one, mul_inv_cancel, ← MonoidAlgebra.one_def, mul_one]
  have hbrsub : brauerSub K3 G144 Q0 P0 le_sup_left bQ = brauerHom K3 G144 P0 b := by
    rw [hbrP]
    ext m
    simp only [brauerSub, bQ, MonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply, coeff_two_one_sub]
    have h1 : ((1 : Subgroup.centralizer (Q0 : Set G144)) = ⟨m.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (le_sup_left : Q0 ≤ P0)) m.2⟩) ↔
        ((1 : Subgroup.centralizer (P0 : Set G144)) = m) :=
      ⟨fun h => Subtype.ext (congrArg (fun u : Subgroup.centralizer (Q0 : Set G144) => u.1) h),
       fun h => Subtype.ext (congrArg (fun u : Subgroup.centralizer (P0 : Set G144) => u.1) h)⟩
    have h2 : (x2Q = ⟨m.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (le_sup_left : Q0 ≤ P0)) m.2⟩) ↔ (x2P = m) :=
      ⟨fun h => Subtype.ext (congrArg (fun u : Subgroup.centralizer (Q0 : Set G144) => u.1) h),
       fun h => Subtype.ext (congrArg (fun u : Subgroup.centralizer (P0 : Set G144) => u.1) h)⟩
    by_cases hm1 : (1 : Subgroup.centralizer (P0 : Set G144)) = m <;>
      by_cases hm2 : x2P = m <;> simp [h1, h2, hm1, hm2]
  have hQ_le : BrauerLE K3 G144 Q0 bQ P0 e :=
    Relation.ReflTransGen.single ⟨le_sup_left, fun g _ q hq => Q0_normal.conj_mem q hq g, fun g _ => h_stab g, by rw [hbrsub, hbrP_e]⟩
  have hQ_fn : IsFullyNormalized 3 K3 G144 b P0 e Q0 bQ := fun Q' _ _ _ _ ⟨g, hg, _⟩ => by
    have hQ'eq : Q' = Q0 := by
      ext q; constructor
      · intro hq
        have h1 : g * q * g⁻¹ ∈ Q0 := by rw [← hg]; exact Subgroup.mem_map_of_mem _ hq
        have hinv : g⁻¹ * (g * q * g⁻¹) * g⁻¹⁻¹ = q := by group
        rw [← hinv]; exact Q0_normal.conj_mem _ h1 g⁻¹
      · intro hq
        have h1 : g * q * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom Q' := by
          rw [hg]; exact Q0_normal.conj_mem _ hq g
        obtain ⟨q', hq', hqq'⟩ := Subgroup.mem_map.mp h1
        have heq : g * q' * g⁻¹ = g * q * g⁻¹ := hqq'
        exact (mul_left_cancel (mul_right_cancel heq)) ▸ hq'
    rw [hQ'eq]
  have hRN : R0 ≤ P0 ⊓ Subgroup.normalizer (Q0 : Set G144) := le_inf le_sup_right fun r _ =>
    Subgroup.mem_normalizer_iff.mpr fun q => ⟨fun h => Q0_normal.conj_mem q h r, fun h => by
      have hinv : r⁻¹ * (r * q * r⁻¹) * r⁻¹⁻¹ = q := by group
      rw [← hinv]; exact Q0_normal.conj_mem (r * q * r⁻¹) h r⁻¹⟩
  have hRH : R0 ≤ inertializer K3 G144 Q0 bQ := fun r hr => ⟨(hRN hr).2, h_stab r⟩
  have hcent := hmain 3 K3 G144 b hb P0 e hP_max Q0 le_sup_left bQ hQ_pair hQ_le hQ_fn R0 hRN hRH e hP_pair Relation.ReflTransGen.refl
  have hhH : hElt ∈ inertializer K3 G144 Q0 bQ := ⟨Subgroup.mem_normalizer_iff.mpr fun q =>
    ⟨fun h => Q0_normal.conj_mem q h hElt, fun h => by
      have hinv : hElt⁻¹ * (hElt * q * hElt⁻¹) * hElt⁻¹⁻¹ = q := by group
      rw [← hinv]; exact Q0_normal.conj_mem (hElt * q * hElt⁻¹) h hElt⁻¹⟩, h_stab hElt⟩
  let hC : Subgroup.centralizer (R0.subgroupOf (inertializer K3 G144 Q0 bQ) : Set (inertializer K3 G144 Q0 bQ)) :=
    ⟨⟨hElt, hhH⟩, fun r hr => Subtype.ext (by
      have hr' : r.1 ∈ R0 := hr
      rcases hr' with ⟨hrq, hrx, hrc, hrh⟩
      apply G144.ext <;> simp [hElt, mul_def, G144.mul, hrq, hrx, hrc, hrh])⟩
  let emb := embedQR K3 G144 Q0 bQ hbQ.2.2.1 R0
  have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun u => u.1.1) h)
  have hcomm : MonoidAlgebra.single hC (1 : K3) * MonoidAlgebra.mapDomainAlgHom K3 K3 emb e = MonoidAlgebra.mapDomainAlgHom K3 K3 emb e * MonoidAlgebra.single hC 1 :=
    Subalgebra.mem_center_iff.mp hcent _
  have hm_eq : hC * emb x1P = emb x3P * hC := Subtype.ext (Subtype.ext (by
    apply G144.ext <;> simp [hC, emb, embedQR, x1P, x3P, mkPC, hElt, mul_def, G144.mul]; decide))
  have hx1_ne_1 : (1 : Subgroup.centralizer (P0 : Set G144)) ≠ x1P := fun h => by have : (0 : ZMod 4) = 1 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx3_ne_1 : (1 : Subgroup.centralizer (P0 : Set G144)) ≠ x3P := fun h => by have : (0 : ZMod 4) = 3 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx2_ne_x1 : x2P ≠ x1P := fun h => by have : (2 : ZMod 4) = 1 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx3_ne_x1 : x3P ≠ x1P := fun h => by have : (3 : ZMod 4) = 1 := congrArg (fun u => u.1.x) h; revert this; decide
  have hx1_ne_x3 : x1P ≠ x3P := hx3_ne_x1.symm
  have hx2_ne_x3 : x2P ≠ x3P := fun h => by have : (2 : ZMod 4) = 3 := congrArg (fun u => u.1.x) h; revert this; decide
  have hlhs : (MonoidAlgebra.single hC (1 : K3) * MonoidAlgebra.mapDomainAlgHom K3 K3 emb e).coeff (hC * emb x1P) = -i := by
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (emb x1P) (fun _ _ => by simp), one_mul,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply hemb_inj]
    simp [e, coeff_one_eq, hx1_ne_1, hx2_ne_x1, hx3_ne_x1]
  have hrhs : (MonoidAlgebra.mapDomainAlgHom K3 K3 emb e * MonoidAlgebra.single hC (1 : K3)).coeff (hC * emb x1P) = i := by
    rw [hm_eq, MonoidAlgebra.coeff_mul_single_eq_coeff_mul (emb x3P) (fun _ _ => by simp), mul_one,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply hemb_inj]
    simp [e, coeff_one_eq, hx3_ne_1, hx1_ne_x3, hx2_ne_x3]
  have hieq : -i = i := hlhs.symm.trans ((congrArg (fun u : MonoidAlgebra K3 _ => u.coeff (hC * emb x1P)) hcomm).trans hrhs)
  have hi0 : i = 0 := (mul_eq_zero.mp (show (2 : K3) * i = 0 by linear_combination -hieq)).resolve_left K3_two_ne_zero
  rw [hi0, zero_mul, zero_add] at hi; exact one_ne_zero hi
