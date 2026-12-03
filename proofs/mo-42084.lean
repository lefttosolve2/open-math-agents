import OMAStatements.S_mo_42084
import Mathlib

open OMA.S_mo_42084

namespace MO42084Proof

open scoped Classical

section Part1

private abbrev CommPair (n : ℕ) :=
  {fg : (ZMod n → ZMod n) × (ZMod n → ZMod n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1}

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i : ZMod n)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv i := by
    ext
    exact ZMod.val_natCast_of_lt i.isLt
  right_inv a := ZMod.natCast_zmod_val a

private def cpEquiv (n : ℕ) [NeZero n] :
    {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} ≃ CommPair n :=
  let e := finEquivZMod n
  { toFun := fun ⟨⟨f, g⟩, h⟩ =>
      ⟨⟨e ∘ f ∘ e.symm, e ∘ g ∘ e.symm⟩, by
        funext x
        have hx := congrFun h (e.symm x)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx ⊢
        exact congrArg e hx⟩
    invFun := fun ⟨⟨f, g⟩, h⟩ =>
      ⟨⟨e.symm ∘ f ∘ e, e.symm ∘ g ∘ e⟩, by
        funext x
        have hx := congrFun h (e x)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx ⊢
        exact congrArg e.symm hx⟩
    left_inv := fun ⟨⟨f, g⟩, _⟩ => by
      ext x <;> simp
    right_inv := fun ⟨⟨f, g⟩, _⟩ => by
      ext x <;> simp }

private def stabT {n : ℕ} (x : CommPair n) : AddSubgroup (ZMod n) where
  carrier := {a : ZMod n | (∀ y, x.1.1 (y + a) = x.1.1 y + a) ∧ (∀ y, x.1.2 (y + a) = x.1.2 y + a)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun y => ?_, fun y => ?_⟩
    · rw [← add_assoc, hb.1 (y + a), ha.1 y, add_assoc]
    · rw [← add_assoc, hb.2 (y + a), ha.2 y, add_assoc]
  neg_mem' := by
    intro a ha
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have h1 := ha.1 (y + -a)
      rw [neg_add_cancel_right] at h1
      calc x.1.1 (y + -a) = (x.1.1 (y + -a) + a) + -a := by abel
        _ = x.1.1 y + -a := by rw [h1]
    · have h2 := ha.2 (y + -a)
      rw [neg_add_cancel_right] at h2
      calc x.1.2 (y + -a) = (x.1.2 (y + -a) + a) + -a := by abel
        _ = x.1.2 y + -a := by rw [h2]

private def actPair {n : ℕ} (H : AddSubgroup (ZMod n)) (g : ZMod n × H × H)
    (u : {x : CommPair n // stabT x = H}) : {x : CommPair n // stabT x = H} :=
  let a := g.1
  let c := g.2.1.1
  let c' := g.2.2.1
  let f := u.1.1.1
  let k := u.1.1.2
  have hc : c ∈ stabT u.1 := by rw [u.2]; exact g.2.1.2
  have hc' : c' ∈ stabT u.1 := by rw [u.2]; exact g.2.2.2
  let f' : ZMod n → ZMod n := fun y => f (y - a) + a + c
  let k' : ZMod n → ZMod n := fun y => k (y - a) + a + c'
  have hcomm : f' ∘ k' = k' ∘ f' := by
    funext y
    simp only [Function.comp_apply, f', k']
    have h1 : k (y - a) + a + c' - a = k (y - a) + c' := by abel
    have h2 : f (y - a) + a + c - a = f (y - a) + c := by abel
    have hfc' : f (k (y - a) + c') = f (k (y - a)) + c' := hc'.1 (k (y - a))
    have hkc : k (f (y - a) + c) = k (f (y - a)) + c := hc.2 (f (y - a))
    have hfk : f (k (y - a)) = k (f (y - a)) := congrFun u.1.2 (y - a)
    rw [h1, h2, hfc', hkc, hfk]
    abel
  ⟨⟨(f', k'), hcomm⟩, by
    rw [← u.2]
    ext b
    change ((∀ y, f' (y + b) = f' y + b) ∧ (∀ y, k' (y + b) = k' y + b)) ↔
      ((∀ y, f (y + b) = f y + b) ∧ (∀ y, k (y + b) = k y + b))
    constructor
    · rintro ⟨hf, hk⟩
      refine ⟨fun z => ?_, fun z => ?_⟩
      · have h := hf (z + a)
        simp only [f'] at h
        have h1 : z + a + b - a = z + b := by abel
        have h2 : z + a - a = z := by abel
        rw [h1, h2] at h
        have h3 : f (z + b) + (a + c) = (f z + b) + (a + c) := by
          calc f (z + b) + (a + c) = f (z + b) + a + c := by abel
            _ = f z + a + c + b := h
            _ = (f z + b) + (a + c) := by abel
        exact add_right_cancel h3
      · have h := hk (z + a)
        simp only [k'] at h
        have h1 : z + a + b - a = z + b := by abel
        have h2 : z + a - a = z := by abel
        rw [h1, h2] at h
        have h3 : k (z + b) + (a + c') = (k z + b) + (a + c') := by
          calc k (z + b) + (a + c') = k (z + b) + a + c' := by abel
            _ = k z + a + c' + b := h
            _ = (k z + b) + (a + c') := by abel
        exact add_right_cancel h3
    · rintro ⟨hf, hk⟩
      refine ⟨fun y => ?_, fun y => ?_⟩
      · simp only [f']
        have h1 : y + b - a = (y - a) + b := by abel
        rw [h1, hf (y - a)]
        abel
      · simp only [k']
        have h1 : y + b - a = (y - a) + b := by abel
        rw [h1, hk (y - a)]
        abel⟩

private lemma card_torsion_zmod {n h : ℕ} [NeZero n] (hh : h ∣ n) :
    Nat.card ({a : ZMod n | h • a = 0} : Set (ZMod n)) = h := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos hh hn
  set q := n / h with hq_def
  have hhq : h * q = n := Nat.mul_div_cancel' hh
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hhq
    omega
  let ψ : Fin h → {a : ZMod n // h • a = 0} := fun j =>
    ⟨((j.1 * q : ℕ) : ZMod n), by
      rw [nsmul_eq_mul, ← Nat.cast_mul]
      have : h * (j.1 * q) = j.1 * n := by
        calc h * (j.1 * q) = j.1 * (h * q) := by ring
          _ = j.1 * n := by rw [hhq]
      rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval : (((i.1 * q : ℕ) : ZMod n)).val = (((j.1 * q : ℕ) : ZMod n)).val :=
        congrArg ZMod.val (congrArg Subtype.val hij)
      have hi : i.1 * q < n := by
        have hlt : i.1 * q < h * q := Nat.mul_lt_mul_of_pos_right i.isLt hqpos
        omega
      have hj : j.1 * q < n := by
        have hlt : j.1 * q < h * q := Nat.mul_lt_mul_of_pos_right j.isLt hqpos
        omega
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqpos hval)
    · rintro ⟨a, ha⟩
      have h0 : ((h * a.val : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact ha
      have hdvd : n ∣ h * a.val := (ZMod.natCast_eq_zero_iff (h * a.val) n).mp h0
      have hdvd' : h * q ∣ h * a.val := dvd_trans (dvd_of_eq hhq) hdvd
      have hqdvd : q ∣ a.val := (mul_dvd_mul_iff_left (Nat.ne_of_gt hpos)).mp hdvd'
      have hjlt : a.val / q < h := by
        have hlt : a.val < h * q := by have := ZMod.val_lt a; omega
        exact (Nat.div_lt_iff_lt_mul hqpos).mpr (by simpa [mul_comm] using hlt)
      refine ⟨⟨a.val / q, hjlt⟩, Subtype.ext ?_⟩
      change (((a.val / q * q : ℕ) : ZMod n)) = a
      rw [Nat.div_mul_cancel hqdvd, ZMod.natCast_zmod_val]
  rw [show Nat.card ({a : ZMod n | h • a = 0} : Set (ZMod n)) =
      Nat.card {a : ZMod n // h • a = 0} from rfl,
    ← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_fin]

private lemma dvd_card_fiber (n : ℕ) [NeZero n] (H : AddSubgroup (ZMod n)) :
    n ∣ Fintype.card {x : CommPair n // stabT x = H} := by
  let U := {x : CommPair n // stabT x = H}
  let G := ZMod n × H × H
  let _instAct : AddAction G U :=
    { vadd := actPair H
      zero_vadd := by
        intro u
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · funext y
          change u.1.1.1 (y - 0) + 0 + 0 = u.1.1.1 y
          abel
        · funext y
          change u.1.1.2 (y - 0) + 0 + 0 = u.1.1.2 y
          abel
      add_vadd := by
        intro g₁ g₂ u
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · funext y
          change u.1.1.1 (y - (g₁.1 + g₂.1)) + (g₁.1 + g₂.1) + (g₁.2.1.1 + g₂.2.1.1) =
            u.1.1.1 (y - g₁.1 - g₂.1) + g₂.1 + g₂.2.1.1 + g₁.1 + g₁.2.1.1
          have hsub : y - g₁.1 - g₂.1 = y - (g₁.1 + g₂.1) := by abel
          rw [hsub]
          abel_nf
        · funext y
          change u.1.1.2 (y - (g₁.1 + g₂.1)) + (g₁.1 + g₂.1) + (g₁.2.2.1 + g₂.2.2.1) =
            u.1.1.2 (y - g₁.1 - g₂.1) + g₂.1 + g₂.2.2.1 + g₁.1 + g₁.2.2.1
          have hsub : y - g₁.1 - g₂.1 = y - (g₁.1 + g₂.1) := by abel
          rw [hsub]
          abel_nf }
  let r := AddAction.orbitRel G U
  have hcard : Fintype.card U =
      ∑ q : Quotient r, Fintype.card {u : U // Quotient.mk r u = q} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm, Fintype.card_sigma]
  rw [hcard]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep q
  have heq_orb : Fintype.card {u : U // Quotient.mk r u = Quotient.mk r u₀} =
      Fintype.card (AddAction.orbit G u₀) := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun u => ?_)
    rw [Quotient.eq]
    exact Iff.rfl
  rw [heq_orb]
  have horb := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup G u₀
  have hG : Fintype.card G = n * (Nat.card H * Nat.card H) := by
    simp only [G, Fintype.card_prod, ZMod.card, Nat.card_eq_fintype_card]
  rw [hG] at horb
  set S := AddAction.stabilizer G u₀
  set h := Nat.card H
  have hS_dvd : Fintype.card S ∣ h * h := by
    rw [← Nat.card_eq_fintype_card]
    let π : S →+ ZMod n :=
      (AddMonoidHom.fst (ZMod n) (H × H)).comp S.subtype
    have hπ_inj : Function.Injective π := by
      intro s₁ s₂ hEq
      have hsub : s₁ - s₂ ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hEq, sub_self]
      suffices h0 : ∀ s : S, π s = 0 → s = 0 by
        exact sub_eq_zero.mp (h0 (s₁ - s₂) hsub)
      intro s hs
      have ha0 : s.1.1 = 0 := hs
      have hact : s.1 +ᵥ u₀ = u₀ := s.2
      have hf0 : u₀.1.1.1 (0 - s.1.1) + s.1.1 + s.1.2.1.1 = u₀.1.1.1 0 :=
        congrFun (congrArg Prod.fst (congrArg Subtype.val (congrArg Subtype.val hact))) 0
      have hk0 : u₀.1.1.2 (0 - s.1.1) + s.1.1 + s.1.2.2.1 = u₀.1.1.2 0 :=
        congrFun (congrArg Prod.snd (congrArg Subtype.val (congrArg Subtype.val hact))) 0
      rw [ha0, sub_zero, add_zero] at hf0 hk0
      have hc0 : s.1.2.1.1 = 0 := add_left_cancel (hf0.trans (add_zero _).symm)
      have hc'0 : s.1.2.2.1 = 0 := add_left_cancel (hk0.trans (add_zero _).symm)
      apply Subtype.ext
      exact Prod.ext ha0 (Prod.ext (Subtype.ext hc0) (Subtype.ext hc'0))
    let K := π.range
    have hSK : Nat.card S = Nat.card K := by
      let eSK : S ≃ K := Equiv.ofBijective (fun s => ⟨π s, ⟨s, rfl⟩⟩)
        ⟨fun _ _ hxy => hπ_inj (congrArg Subtype.val hxy), fun ⟨_, s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩
      exact Nat.card_congr eSK
    rw [hSK]
    let φ : K →+ ZMod n := (nsmulAddMonoidHom h).comp K.subtype
    have hK_split : Nat.card K = Nat.card φ.ker * Nat.card φ.range := by
      have h1 := AddSubgroup.card_mul_index φ.ker
      have h2 : φ.ker.index = Nat.card (K ⧸ φ.ker) := rfl
      have h3 : Nat.card (K ⧸ φ.ker) = Nat.card φ.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
      rw [← h1, h2, h3]
    rw [hK_split]
    have hrange_le : φ.range ≤ H := by
      rintro y ⟨⟨a, s, hs⟩, rfl⟩
      have hact : (h • s.1) +ᵥ u₀ = u₀ := (h • s).2
      have hhc1 : h • s.1.2.1 = 0 := by
        rw [show h = Fintype.card H from Nat.card_eq_fintype_card]
        exact card_nsmul_eq_zero
      have hhc2 : h • s.1.2.2 = 0 := by
        rw [show h = Fintype.card H from Nat.card_eq_fintype_card]
        exact card_nsmul_eq_zero
      have hfst : ∀ z, u₀.1.1.1 (z - h • s.1.1) + h • s.1.1 + (h • s.1.2.1).1 = u₀.1.1.1 z :=
        fun z => congrFun (congrArg Prod.fst (congrArg Subtype.val (congrArg Subtype.val hact))) z
      have hsnd : ∀ z, u₀.1.1.2 (z - h • s.1.1) + h • s.1.1 + (h • s.1.2.2).1 = u₀.1.1.2 z :=
        fun z => congrFun (congrArg Prod.snd (congrArg Subtype.val (congrArg Subtype.val hact))) z
      have hmem : h • s.1.1 ∈ stabT u₀.1 := by
        refine ⟨fun z => ?_, fun z => ?_⟩
        · have hz := hfst (z + h • s.1.1)
          rw [hhc1, AddSubgroup.coe_zero, add_zero, add_sub_cancel_right] at hz
          exact hz.symm
        · have hz := hsnd (z + h • s.1.1)
          rw [hhc2, AddSubgroup.coe_zero, add_zero, add_sub_cancel_right] at hz
          exact hz.symm
      rw [u₀.2] at hmem
      have hpi : s.1.1 = a := hs
      simpa [φ, hpi] using hmem
    have hrange_dvd : Nat.card φ.range ∣ h :=
      AddSubgroup.card_dvd_of_le hrange_le
    let T : AddSubgroup (ZMod n) := (nsmulAddMonoidHom h).ker
    have hker_le : φ.ker.map K.subtype ≤ T := by
      rintro a ⟨k, hk, rfl⟩
      exact hk
    have hker_card : Nat.card φ.ker = Nat.card (φ.ker.map K.subtype) := by
      let e : φ.ker ≃ φ.ker.map K.subtype :=
        Equiv.ofBijective (fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun ⟨⟨a, ha⟩, hx⟩ ⟨⟨b, hb⟩, hy⟩ hxy => by
             have hab : a = b := Subtype.mk.inj hxy
             subst hab
             rfl,
           fun ⟨_, ⟨k, hk, rfl⟩⟩ => ⟨⟨k, hk⟩, rfl⟩⟩
      exact Nat.card_congr e
    have hH_dvd_n : h ∣ n := by
      have hd := AddSubgroup.card_addSubgroup_dvd_card H
      simpa [h, Nat.card_zmod] using hd
    have hT_card : Nat.card T = h := by
      have hT_eq : (T : Set (ZMod n)) = {a : ZMod n | h • a = 0} := rfl
      rw [← card_torsion_zmod hH_dvd_n, ← hT_eq]
      rfl
    have hker_dvd : Nat.card φ.ker ∣ h := by
      rw [hker_card, ← hT_card]
      exact AddSubgroup.card_dvd_of_le hker_le
    exact mul_dvd_mul hker_dvd hrange_dvd
  obtain ⟨r, hr⟩ := hS_dvd
  have hSpos : 0 < Fintype.card S := Fintype.card_pos
  have hmul : Fintype.card (AddAction.orbit G u₀) * Fintype.card S = (n * r) * Fintype.card S := by
    rw [horb, hr]
    ring
  have heq : Fintype.card (AddAction.orbit G u₀) = n * r :=
    Nat.eq_of_mul_eq_mul_right hSpos hmul
  exact ⟨r, heq⟩

private lemma part1 (n : ℕ) (hn : 0 < n) : n ∣ cp n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  unfold cp
  rw [Fintype.card_congr (cpEquiv n)]
  have hsum : Fintype.card (CommPair n) =
      ∑ H : AddSubgroup (ZMod n), Fintype.card {x : CommPair n // stabT x = H} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv stabT).symm, Fintype.card_sigma]
  rw [hsum]
  exact Finset.dvd_sum fun H _ => dvd_card_fiber n H

end Part1

section Part2

private lemma padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hdvd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨k, rfl⟩ := hdvd
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hk : k ≠ 0 := right_ne_zero_of_mul hb
  rw [padicValNat.mul ha hk]
  omega

private lemma padicValNat_finset_prod {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValNat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValNat p (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hs_ne : (∏ i ∈ s, g i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha_ne hs_ne, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private lemma padicValNat_factorial_mono {p a b : ℕ} [Fact p.Prime] (hab : a ≤ b) :
    padicValNat p a.factorial ≤ padicValNat p b.factorial :=
  padicValNat_le_of_dvd (Nat.factorial_ne_zero b) (Nat.factorial_dvd_factorial hab)

private lemma padicValNat_factorial_add {p a b : ℕ} [Fact p.Prime] :
    padicValNat p a.factorial + padicValNat p b.factorial ≤ padicValNat p (a + b).factorial := by
  have hdvd : a.factorial * b.factorial ∣ (a + b).factorial := by
    refine ⟨(a + b).choose a, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  have hle := padicValNat_le_of_dvd (p := p) (Nat.factorial_ne_zero (a + b)) hdvd
  rw [padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)] at hle
  exact hle

private lemma sum_padicValNat_factorial_le {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ s, padicValNat p (g i).factorial ≤ padicValNat p (∑ i ∈ s, g i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) padicValNat_factorial_add

private lemma padicValNat_factorial_eq_div {p : ℕ} [Fact p.Prime] (m : ℕ) :
    padicValNat p m.factorial = padicValNat p (m / p).factorial + m / p := by
  rw [← padicValNat_mul_div_factorial (p := p) m, padicValNat_factorial_mul]

private lemma pow_pred_ge_self {p v : ℕ} (hp : 2 ≤ p) (hv : 1 ≤ v) : v ≤ p ^ (v - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hv
  simp only [Nat.add_sub_cancel]
  clear hv
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    rw [h1]
    have h2 : 2 * (k + 1) ≤ p * p ^ k := Nat.mul_le_mul hp ih
    omega

private lemma pow_pred_ge_succ_of_ge_three {p v : ℕ} (hp : 2 ≤ p) (hv : 3 ≤ v) :
    v + 1 ≤ p ^ (v - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub]
  clear hv hsub
  induction k with
  | zero =>
    have h4 : 4 ≤ p ^ 2 := by
      have := Nat.mul_le_mul hp hp
      simpa [sq] using this
    omega
  | succ k ih =>
    have h1 : p ^ (k + 1 + 2) = p * p ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    rw [h1]
    have h2 : 2 * (k + 3 + 1) ≤ p * p ^ (k + 2) := Nat.mul_le_mul hp ih
    omega

private lemma f_le_full {p i c : ℕ} [hp : Fact p.Prime] (hi : 1 ≤ i) :
    c * padicValNat p i + padicValNat p c.factorial ≤ padicValNat p (i * c).factorial := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hdvd : p ∣ i
  · rw [padicValNat_factorial_eq_div (i * c)]
    have hdiv : i * c / p = (i / p) * c := (Nat.div_mul_right_comm hdvd c).symm
    rw [hdiv]
    set v := padicValNat p i
    have hv_pos : 1 ≤ v := one_le_padicValNat_of_dvd (by omega) hdvd
    have hpv_dvd : p ^ v ∣ i := pow_padicValNat_dvd
    have hpv_le : p ^ v ≤ i := Nat.le_of_dvd (by omega) hpv_dvd
    have hq_ge_pow : p ^ (v - 1) ≤ i / p := by
      rw [Nat.le_div_iff_mul_le hp.out.pos]
      have hmul : p ^ (v - 1) * p = p ^ v := by
        rw [← pow_succ, Nat.sub_add_cancel hv_pos]
      rw [hmul]
      exact hpv_le
    have hv_le_q : v ≤ i / p := le_trans (pow_pred_ge_self hp.out.two_le hv_pos) hq_ge_pow
    have hq_pos : 1 ≤ i / p := le_trans hv_pos hv_le_q
    have h1 : c * v ≤ (i / p) * c := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right c hv_le_q
    have h2 : padicValNat p c.factorial ≤ padicValNat p ((i / p) * c).factorial :=
      padicValNat_factorial_mono (Nat.le_mul_of_pos_left c hq_pos)
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hdvd, mul_zero, zero_add]
    exact padicValNat_factorial_mono (Nat.le_mul_of_pos_left c hi)

private lemma f_le_pred {p i c : ℕ} [hp : Fact p.Prime]
    (hi : 2 ≤ i) (hc : 1 ≤ c) (hne : i ≠ p) (h24 : ¬ (p = 2 ∧ i = 4)) :
    c * padicValNat p i + padicValNat p c.factorial ≤ padicValNat p (i * c - 1).factorial := by
  by_cases hdvd : p ∣ i
  · rw [padicValNat_factorial_eq_div (i * c - 1)]
    set q := i / p with hq_def
    have hpq : p * q = i := Nat.mul_div_cancel' hdvd
    have hq_pos : 1 ≤ q :=
      Nat.pos_of_ne_zero fun hq0 => by rw [hq0, mul_zero] at hpq; omega
    have hqc_pos : 1 ≤ q * c := Nat.mul_pos hq_pos hc
    have hdiv : (i * c - 1) / p = q * c - 1 := by
      have hdecomp : i * c - 1 = (p - 1) + p * (q * c - 1) := by
        have h1 : i * c = p * (q * c) := by rw [← hpq, mul_assoc]
        have h2 : p * (q * c) = p * (q * c - 1) + p := by
          conv_lhs => rw [show q * c = (q * c - 1) + 1 by omega]
          rw [mul_add, mul_one]
        have hp1 : 1 ≤ p := hp.out.pos
        rw [h1, h2]
        omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hp.out.pos,
        Nat.div_eq_of_lt (Nat.sub_lt hp.out.pos Nat.zero_lt_one), zero_add]
    rw [hdiv]
    set v := padicValNat p i
    have hv_pos : 1 ≤ v := one_le_padicValNat_of_dvd (by omega) hdvd
    obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : p ^ v ∣ i)
    change i = p ^ v * u at hu
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this, mul_zero] at hu
      omega
    have hq_eq : q = p ^ (v - 1) * u := by
      apply Nat.eq_of_mul_eq_mul_left hp.out.pos
      calc p * q = i := hpq
        _ = p ^ v * u := hu
        _ = (p * p ^ (v - 1)) * u := by rw [← pow_succ', Nat.sub_add_cancel hv_pos]
        _ = p * (p ^ (v - 1) * u) := by rw [mul_assoc]
    have hq_ge : v + 1 ≤ q ∧ 2 ≤ q := by
      by_cases hv1 : v = 1
      · rw [hv1, Nat.sub_self, pow_zero, one_mul] at hq_eq
        rw [hv1, pow_one] at hu
        have hu2 : 2 ≤ u := by
          by_contra hlt
          have hu1 : u = 1 := by omega
          rw [hu1, mul_one] at hu
          exact hne hu
        omega
      · by_cases hv2 : v = 2
        · rw [hv2, show 2 - 1 = 1 by rfl, pow_one] at hq_eq
          by_cases hp2 : p = 2
          · rw [hv2, hp2] at hu
            rw [hp2] at hq_eq
            have hu2 : 2 ≤ u := by
              by_contra hlt
              have hu1 : u = 1 := by omega
              rw [hu1, mul_one] at hu
              exact h24 ⟨hp2, by simpa using hu⟩
            omega
          · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
            have hpu : 3 ≤ p * u := le_trans hp3 (Nat.le_mul_of_pos_right p hu_pos)
            omega
        · have hv3 : 3 ≤ v := by omega
          have hpow := pow_pred_ge_succ_of_ge_three hp.out.two_le hv3
          have hqpow : p ^ (v - 1) ≤ q := by
            rw [hq_eq]
            exact Nat.le_mul_of_pos_right _ hu_pos
          omega
    have h1 : c * v ≤ q * c - 1 := by
      have hmul : (v + 1) * c ≤ q * c := Nat.mul_le_mul_right c hq_ge.1
      have : (v + 1) * c = c * v + c := by ring
      omega
    have h2 : c ≤ q * c - 1 := by
      have hmul : 2 * c ≤ q * c := Nat.mul_le_mul_right c hq_ge.2
      omega
    have h3 : padicValNat p c.factorial ≤ padicValNat p (q * c - 1).factorial :=
      padicValNat_factorial_mono h2
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hdvd, mul_zero, zero_add]
    have hle : c ≤ i * c - 1 := by
      have hmul : 2 * c ≤ i * c := Nat.mul_le_mul_right c hi
      omega
    exact padicValNat_factorial_mono hle

private lemma multiset_sum_eq_finset_sum (m : Multiset ℕ) :
    m.sum = ∑ i ∈ m.toFinset, i * m.count i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun hxa => hxa ▸ ha) id, Or.inr⟩
      rw [hfin]
      have has : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ has, ← Finset.add_sum_erase _ _ has]
      have hrest : ∑ x ∈ s.toFinset.erase a, x * (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, x * s.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      ring
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp [Multiset.mem_toFinset]
      have has : a ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using ha
      rw [hfin, Finset.sum_insert has, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
      have hrest : ∑ x ∈ s.toFinset, x * (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset, x * s.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]
      ring

private lemma multiset_prod_eq_finset_prod (m : Multiset ℕ) :
    m.prod = ∏ i ∈ m.toFinset, i ^ m.count i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun hxa => hxa ▸ ha) id, Or.inr⟩
      rw [hfin]
      have has : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.mul_prod_erase _ _ has, ← Finset.mul_prod_erase _ _ has]
      have hrest : ∏ x ∈ s.toFinset.erase a, x ^ (a ::ₘ s).count x =
          ∏ x ∈ s.toFinset.erase a, x ^ s.count x := by
        apply Finset.prod_congr rfl
        intro x hx
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, pow_succ']
      ring
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp [Multiset.mem_toFinset]
      have has : a ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using ha
      rw [hfin, Finset.prod_insert has, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha,
        zero_add, pow_one]
      have hrest : ∏ x ∈ s.toFinset, x ^ (a ::ₘ s).count x =
          ∏ x ∈ s.toFinset, x ^ s.count x := by
        apply Finset.prod_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]

private lemma centralizerCard_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ =
      (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ i ∈ σ.cycleType.toFinset, (σ.cycleType.count i).factorial := by
  have h1 : centralizerCard σ = Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) := by
    unfold centralizerCard
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    rw [Subgroup.mem_centralizer_singleton_iff]
  rw [h1, Equiv.Perm.nat_card_centralizer σ, Fintype.card_fin]

private lemma centralizerCard_dvd_factorial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ ∣ n.factorial := by
  rw [centralizerCard_eq σ]
  have h := Equiv.Perm.card_isConj_mul_eq σ
  rw [Fintype.card_fin] at h
  exact ⟨Nat.card {h : Equiv.Perm (Fin n) | IsConj σ h}, by rw [mul_comm, h]⟩

private lemma centralizerCard_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    0 < centralizerCard σ := by
  unfold centralizerCard
  exact Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩

private lemma part2 (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hndvd : ¬ centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  set C := centralizerCard σ
  have hCpos : 0 < C := centralizerCard_pos σ
  have hCne : C ≠ 0 := Nat.ne_of_gt hCpos
  have hfn1 : (n - 1).factorial ≠ 0 := Nat.factorial_ne_zero (n - 1)
  have hnot_le : ¬ C.factorization ≤ (n - 1).factorial.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hCne hfn1).mp hle)
  have hex : ∃ p : ℕ, p.Prime ∧ padicValNat p (n - 1).factorial < padicValNat p C := by
    by_contra hall
    push Not at hall
    apply hnot_le
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def C hp, Nat.factorization_def (n - 1).factorial hp]
      exact hall p hp
    · rw [Nat.factorization_eq_zero_of_not_prime C hp,
        Nat.factorization_eq_zero_of_not_prime (n - 1).factorial hp]
  obtain ⟨p, hp, hlt⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have hCdvd : C ∣ n.factorial := centralizerCard_dvd_factorial σ
  have hCle : padicValNat p C ≤ padicValNat p n.factorial :=
    padicValNat_le_of_dvd (Nat.factorial_ne_zero n) hCdvd
  have hnfact : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hvnfact : padicValNat p n.factorial = padicValNat p n + padicValNat p (n - 1).factorial := by
    rw [hnfact, padicValNat.mul (by omega) hfn1]
  have hvpn_pos : 0 < padicValNat p n := by omega
  have hpn : p ∣ n := by
    by_contra hnd
    have h0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  set T := σ.cycleType.toFinset
  set c0 := n - σ.cycleType.sum
  let c : ℕ → ℕ := fun i => σ.cycleType.count i
  let f : ℕ → ℕ := fun i => c i * padicValNat p i + padicValNat p (c i).factorial
  have hsum_le : σ.cycleType.sum ≤ n := by
    simpa [Fintype.card_fin] using σ.sum_cycleType_le
  have hnsum : c0 + ∑ i ∈ T, i * c i = n := by
    rw [← multiset_sum_eq_finset_sum]
    omega
  have hvC : padicValNat p C = padicValNat p c0.factorial + ∑ i ∈ T, f i := by
    have hCeq : C = c0.factorial * (∏ i ∈ T, i ^ c i) * ∏ i ∈ T, (c i).factorial := by
      dsimp only [C]
      rw [centralizerCard_eq σ, multiset_prod_eq_finset_prod]
    have hpow_ne : ∀ i ∈ T, i ^ c i ≠ 0 := by
      intro i hi
      have hi2 : 2 ≤ i := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hi)
      exact pow_ne_zero _ (by omega)
    have hprod1_ne : (∏ i ∈ T, i ^ c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpow_ne
    have hprod2_ne : (∏ i ∈ T, (c i).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    rw [hCeq, padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero c0) hprod1_ne) hprod2_ne,
      padicValNat.mul (Nat.factorial_ne_zero c0) hprod1_ne,
      padicValNat_finset_prod T (fun i => i ^ c i) hpow_ne,
      padicValNat_finset_prod T (fun i => (c i).factorial) (fun i _ => Nat.factorial_ne_zero _)]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [padicValNat.pow i (c i)]
  have hall_good : ∀ i ∈ T, i = p ∨ (p = 2 ∧ i = 4) := by
    intro i₀ hi₀
    by_contra hbad
    push Not at hbad
    obtain ⟨hne, h24⟩ := hbad
    have hi₀_mem : i₀ ∈ σ.cycleType := Multiset.mem_toFinset.mp hi₀
    have hi₀_ge : 2 ≤ i₀ := Equiv.Perm.two_le_of_mem_cycleType hi₀_mem
    have hci₀_pos : 1 ≤ c i₀ := Multiset.count_pos.mpr hi₀_mem
    have hf0 : f i₀ ≤ padicValNat p (i₀ * c i₀ - 1).factorial :=
      f_le_pred hi₀_ge hci₀_pos hne (fun h => h24 h.1 h.2)
    have hfrest : ∑ i ∈ T.erase i₀, f i ≤
        padicValNat p (∑ i ∈ T.erase i₀, i * c i).factorial := by
      calc ∑ i ∈ T.erase i₀, f i
          ≤ ∑ i ∈ T.erase i₀, padicValNat p (i * c i).factorial := by
            apply Finset.sum_le_sum
            intro i hi
            have hi2 : 2 ≤ i :=
              Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hi))
            exact f_le_full (by omega)
        _ ≤ padicValNat p (∑ i ∈ T.erase i₀, i * c i).factorial :=
            sum_padicValNat_factorial_le (T.erase i₀) (fun i => i * c i)
    have hsplit_f : ∑ i ∈ T, f i = f i₀ + ∑ i ∈ T.erase i₀, f i :=
      (Finset.add_sum_erase T f hi₀).symm
    have hsplit_m : ∑ i ∈ T, i * c i = i₀ * c i₀ + ∑ i ∈ T.erase i₀, i * c i :=
      (Finset.add_sum_erase T (fun i => i * c i) hi₀).symm
    have hC_le : padicValNat p C ≤
        padicValNat p (c0 + (i₀ * c i₀ - 1) + ∑ i ∈ T.erase i₀, i * c i).factorial := by
      calc padicValNat p C
          = padicValNat p c0.factorial + (f i₀ + ∑ i ∈ T.erase i₀, f i) := by rw [hvC, hsplit_f]
        _ ≤ padicValNat p c0.factorial +
              (padicValNat p (i₀ * c i₀ - 1).factorial +
                padicValNat p (∑ i ∈ T.erase i₀, i * c i).factorial) := by omega
        _ = (padicValNat p c0.factorial + padicValNat p (i₀ * c i₀ - 1).factorial) +
              padicValNat p (∑ i ∈ T.erase i₀, i * c i).factorial := by ring
        _ ≤ padicValNat p (c0 + (i₀ * c i₀ - 1)).factorial +
              padicValNat p (∑ i ∈ T.erase i₀, i * c i).factorial :=
            Nat.add_le_add_right padicValNat_factorial_add _
        _ ≤ padicValNat p (c0 + (i₀ * c i₀ - 1) + ∑ i ∈ T.erase i₀, i * c i).factorial :=
            padicValNat_factorial_add
    have harg : c0 + (i₀ * c i₀ - 1) + ∑ i ∈ T.erase i₀, i * c i = n - 1 := by
      have hpos : 1 ≤ i₀ * c i₀ := Nat.mul_pos (by omega) hci₀_pos
      omega
    rw [harg] at hC_le
    omega
  by_cases hallp : ∀ k ∈ σ.cycleType, k = p
  · exact Or.inl ⟨p, hp, hpn, hallp⟩
  · push Not at hallp
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hallp
    have hk₀_T : k₀ ∈ T := Multiset.mem_toFinset.mpr hk₀_mem
    have hp2k4 : p = 2 ∧ k₀ = 4 := (hall_good k₀ hk₀_T).resolve_left hk₀_ne
    obtain ⟨rfl, rfl⟩ := hp2k4
    right
    refine ⟨?_, fun k hk => ?_⟩
    · have hT_sub : T ⊆ ({2, 4} : Finset ℕ) := by
        intro i hi
        rcases hall_good i hi with rfl | ⟨_, rfl⟩ <;> simp
      have hf24 : ∑ i ∈ T, f i = f 2 + f 4 := by
        have hsum_sub : ∑ i ∈ T, f i = ∑ i ∈ ({2, 4} : Finset ℕ), f i := by
          apply Finset.sum_subset hT_sub
          intro i _ hiT
          have hci0 : c i = 0 := Multiset.count_eq_zero.mpr (by simpa [T] using hiT)
          simp [f, hci0]
        rw [hsum_sub, Finset.sum_pair (by decide)]
      have hm24 : ∑ i ∈ T, i * c i = 2 * c 2 + 4 * c 4 := by
        have hsum_sub : ∑ i ∈ T, i * c i = ∑ i ∈ ({2, 4} : Finset ℕ), i * c i := by
          apply Finset.sum_subset hT_sub
          intro i _ hiT
          have hci0 : c i = 0 := Multiset.count_eq_zero.mpr (by simpa [T] using hiT)
          simp [hci0]
        rw [hsum_sub, Finset.sum_pair (by decide)]
      have hf2_eq : f 2 = padicValNat 2 (2 * c 2).factorial := by
        simp only [f, padicValNat.self (by decide : 1 < 2), mul_one, padicValNat_factorial_mul]
        omega
      have hf4_eq : f 4 + c 4 = padicValNat 2 (4 * c 4).factorial := by
        have hv4 : padicValNat 2 4 = 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, padicValNat.prime_pow]
        have h4f : padicValNat 2 (4 * c 4).factorial =
            padicValNat 2 (c 4).factorial + 3 * c 4 := by
          rw [show 4 * c 4 = 2 * (2 * c 4) by ring, padicValNat_factorial_mul,
            padicValNat_factorial_mul]
          omega
        simp only [f, hv4, h4f]
        omega
      have hc4_pos : 1 ≤ c 4 := Multiset.count_pos.mpr hk₀_mem
      have hC_plus : padicValNat 2 C + c 4 ≤ padicValNat 2 n.factorial := by
        calc padicValNat 2 C + c 4
            = padicValNat 2 c0.factorial + f 2 + (f 4 + c 4) := by
              rw [hvC, hf24]; omega
          _ = padicValNat 2 c0.factorial + padicValNat 2 (2 * c 2).factorial +
                padicValNat 2 (4 * c 4).factorial := by
              rw [hf2_eq, hf4_eq]
          _ ≤ padicValNat 2 (c0 + 2 * c 2).factorial + padicValNat 2 (4 * c 4).factorial :=
              Nat.add_le_add_right padicValNat_factorial_add _
          _ ≤ padicValNat 2 (c0 + 2 * c 2 + 4 * c 4).factorial :=
              padicValNat_factorial_add
          _ = padicValNat 2 n.factorial := by
              congr 2
              omega
      have hv2n : 2 ≤ padicValNat 2 n := by omega
      exact dvd_trans (pow_dvd_pow 2 hv2n) (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
    · rcases hall_good k (Multiset.mem_toFinset.mpr hk) with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

end Part2

end MO42084Proof

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨MO42084Proof.part1, MO42084Proof.part2⟩
