import OMAStatements.S_mo_335006
import Mathlib

-- Problem: mo-335006
-- Upstream: https://mathoverflow.net/questions/335006
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_335006

open OMA.S_mo_335006

def z {q : ℕ} (x : Fin q) : ZMod q := (x.val : ZMod q)

theorem z_inj {q : ℕ} : Function.Injective (@z q) := by
  intro x y h
  have hv := congrArg ZMod.val h
  have hx : (z x).val = x.val := ZMod.val_natCast_of_lt x.isLt
  have hy : (z y).val = y.val := ZMod.val_natCast_of_lt y.isLt
  exact Fin.ext (hx.symm.trans (hv.trans hy))

theorem za_mul {q : ℕ} (hq : q.Prime) (g h : AffElem q) :
    z (affMul hq g h).a = z g.a * z h.a := by
  simp [z, affMul, ZMod.natCast_mod]

theorem zb_mul {q : ℕ} (hq : q.Prime) (g h : AffElem q) :
    z (affMul hq g h).b = z g.a * z h.b + z g.b := by
  simp [z, affMul, ZMod.natCast_mod]

theorem za_ne {q : ℕ} (hq : q.Prime) (g : AffElem q) : z g.a ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  intro h
  have hz : z (⟨0, hq.pos⟩ : Fin q) = 0 := by simp [z]
  exact g.ha (congrArg Fin.val (z_inj (h.trans hz.symm)))

theorem za_one {q : ℕ} (hq : q.Prime) (g : AffElem q) :
    IsTranslation g ↔ z g.a = 1 := by
  have h1 : z (affOne hq).a = 1 := by simp [z, affOne]
  constructor
  · intro h
    change g.a.val = 1 at h
    simp [z, h]
  · intro h
    exact congrArg Fin.val (z_inj (h.trans h1.symm))

theorem ext_aff {q : ℕ} (g h : AffElem q)
    (ha : z g.a = z h.a) (hb : z g.b = z h.b) : g = h := by
  have ha' := z_inj ha
  have hb' := z_inj hb
  cases g
  cases h
  congr

theorem comm_trans {q : ℕ} (hq : q.Prime) (k : AffElem q)
    (hk : IsCommutator hq k) : IsTranslation k := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, h, e⟩ := hk
  have he := congrArg (fun u : AffElem q => z u.a) e
  simp only [za_mul] at he
  have hh : z k.a * (z g.a * z h.a) = 1 * (z g.a * z h.a) := by
    calc
      _ = (z k.a * z h.a) * z g.a := by ring
      _ = z g.a * z h.a := he.symm
      _ = _ := by ring
  exact (za_one hq k).mpr (mul_right_cancel₀ (mul_ne_zero (za_ne hq g) (za_ne hq h)) hh)

theorem subgroup_trans {q : ℕ} (hq : q.Prime) (k : AffElem q)
    (hk : InCommSubgroup hq k) : IsTranslation k := by
  induction hk with
  | one => rfl
  | of_comm h => exact comm_trans hq _ h
  | mul _ _ h1 h2 =>
    apply (za_one hq _).mpr
    rw [za_mul, (za_one hq _).mp h1, (za_one hq _).mp h2, mul_one]

theorem trans_comm {q : ℕ} (hq : q.Prime) (ho : q % 2 = 1)
    (k : AffElem q) (ht : IsTranslation k) : IsCommutator hq k := by
  have hq2 := hq.two_le
  have h2 : 2 < q := by omega
  let g : AffElem q := ⟨⟨2, h2⟩, ⟨0, hq.pos⟩, by change 2 ≠ 0; omega⟩
  let h : AffElem q := k
  have hz : z k.a = 1 := (za_one hq k).mp ht
  have hg : z g.a = 2 := by simp [g, z]
  have hg0 : z g.b = 0 := by simp [g, z]
  refine ⟨g, h, ext_aff _ _ ?_ ?_⟩
  · simp only [za_mul, h, hz, hg]
    ring
  · simp only [zb_mul, za_mul, h, hz, hg, hg0]
    ring

theorem p1 : Part1 := by
  intro q hq ho g
  exact ⟨⟨subgroup_trans hq g, fun h => .of_comm (trans_comm hq ho g h)⟩,
    trans_comm hq ho g⟩

theorem zact {q : ℕ} (hq : q.Prime) (g : AffElem q) (x : Fin q) :
    z (affAct hq g x) = z g.a * z x + z g.b := by
  simp [affAct, z, ZMod.natCast_mod]

theorem ziter {q : ℕ} (hq : q.Prime) (g : AffElem q)
    (ht : IsTranslation g) (n : ℕ) (x : Fin q) :
    z (affActIter hq g n x) = z x + (n : ZMod q) * z g.b := by
  induction n with
  | zero => simp [affActIter]
  | succ n ih =>
    rw [affActIter, zact, (za_one hq g).mp ht, one_mul, ih, Nat.cast_succ]
    ring

theorem p2 : Part2 := by
  intro q hq _ g hs hb
  let : Fact q.Prime := ⟨hq⟩
  have ht := subgroup_trans hq g hs
  have hbn : z g.b ≠ 0 := by
    intro e
    have hz : z (⟨0, hq.pos⟩ : Fin q) = 0 := by simp [z]
    exact hb (congrArg Fin.val (z_inj (e.trans hz.symm)))
  have hi (x : Fin q) : Function.Injective (fun n : Fin q => affActIter hq g n.val x) := by
    intro a b e
    have he := congrArg z e
    simp only [ziter hq g ht] at he
    exact z_inj (mul_right_cancel₀ hbn (add_left_cancel he))
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    obtain ⟨n, hn⟩ := Finite.surjective_of_injective (hi x) y
    exact ⟨n.val, n.isLt, hn⟩
  · intro x
    apply z_inj
    simp [ziter hq g ht]
  · intro x n hn hlt e
    have eqn : (⟨n, hlt⟩ : Fin q) = ⟨0, hq.pos⟩ :=
      hi x (show affActIter hq g n x = affActIter hq g 0 x from e)
    have := congrArg Fin.val eqn
    simp at this
    omega

theorem sum_sub {r : ℕ} (e : Fin r → ℕ) (he : ∀ i, 1 ≤ e i) :
    sumFinNat (fun i => e i - 1) + r = sumFinNat e := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h := ih (fun i => e i.castSucc) (fun i => he i.castSucc)
    have hh := he (Fin.last r)
    simp only [sumFinNat]
    omega

theorem p3 : Part3 := by
  intro q g hq ho hg
  have hbase : 2 * g - 2 = 2 * (g - 1) := by omega
  have hprod : q * (2 * g - 2) = 2 * (q * (g - 1)) := by rw [hbase]; ring
  have hsplit : q * (g - 1) = (q - 1) * (g - 1) + (g - 1) := by
    have hq' : q = (q - 1) + 1 := by omega
    calc
      q * (g - 1) = ((q - 1) + 1) * (g - 1) := congrArg (fun x => x * (g - 1)) hq'
      _ = _ := by ring
  have ht : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hgm : 2 * g - 1 = 2 * (g - 1) + 1 := by omega
  have hexpand : (2 * g - 1) * (q - 1) =
      2 * ((q - 1) * (g - 1)) + (q - 1) := by rw [hgm]; ring
  have hhalf : (2 * g - 1) * ((q - 1) / 2) =
      (q - 1) * (g - 1) + (q - 1) / 2 := by
    calc
      _ = (2 * (g - 1) + 1) * ((q - 1) / 2) := by rw [hgm]
      _ = (2 * ((q - 1) / 2)) * (g - 1) + (q - 1) / 2 := by ring
      _ = _ := by rw [← ht]
  have hqg : q * g = q * (g - 1) + q := by
    have hh : g = g - 1 + 1 := by omega
    calc
      _ = q * (g - 1 + 1) := congrArg (fun x => q * x) hh
      _ = _ := by ring
  constructor
  · intro gu he hu
    rw [hprod] at he
    constructor <;> omega
  · intro r gp e hr hp he hsum hRH
    have hs := sum_sub e he
    have hsr : sumFinNat (fun i => e i - 1) = q - r := by omega
    rw [hprod, hsr] at hRH
    refine ⟨hsr, ?_, ?_, ?_⟩
    · rw [mul_assoc]
      omega
    · rw [hexpand]
      omega
    · intro hr1
      subst r
      refine ⟨?_, ?_, ?_⟩
      · omega
      · rw [hhalf]
        omega
      · omega


theorem p4 : Part4 := by
  constructor
  · intro V W SV SW pull push q hq hp
    have hqn : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hinv (v : V) : SV.smul (q : ℚ)⁻¹ (SV.smul (q : ℚ) v) = v := by
      rw [SV.smul_smul, inv_mul_cancel₀ hqn, SV.one_smul]
    have hinv' (v : V) : SV.smul (q : ℚ) (SV.smul (q : ℚ)⁻¹ v) = v := by
      rw [SV.smul_smul, mul_inv_cancel₀ hqn, SV.one_smul]
    have hs : Function.Injective (SV.smul (q : ℚ)) := by
      intro a b e
      have h := congrArg (SV.smul (q : ℚ)⁻¹) e
      simpa only [hinv] using h
    constructor
    · intro v₁ v₂ h
      apply hs
      rw [← hp, ← hp, h]
    · intro w
      let v := SV.smul (q : ℚ)⁻¹ (push.toFun w)
      let p := SW.add (SW.neg (pull.toFun v)) w
      have hv : SV.smul (q : ℚ) v = push.toFun w := hinv' _
      have hw : w = SW.add (pull.toFun v) p := by
        dsimp only [p]
        rw [← SW.add_assoc, SW.add_neg, SW.zero_add]
      have hz : push.toFun p = SV.zero := by
        dsimp only [p]
        rw [push.map_add, push.map_neg, hp, hv, SV.neg_add]
      refine ⟨v, p, hw, hz, ?_⟩
      intro v' p' hw' hz'
      have h := congrArg push.toFun hw'
      rw [push.map_add, hp, hz', SV.add_zero, ← hv] at h
      have hv' : v' = v := hs h.symm
      refine ⟨hv', ?_⟩
      rw [hv'] at hw'
      have he := congrArg (SW.add (SW.neg (pull.toFun v))) (hw'.symm.trans hw)
      simpa only [← SW.add_assoc, SW.neg_add, SW.zero_add] using he
  · intro q hq
    have hq0 : 0 < q := by omega
    have hq1 : 1 < q := by omega
    refine ⟨fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩, ?_, ?_⟩
    · intro x
      simp
    · refine ⟨⟨0, hq0⟩, ⟨1, hq1⟩, ?_, rfl⟩
      intro h
      have hh := congrArg Fin.val h
      simp at hh

end OMA.Aux_mo_335006

theorem OMA.solution : type_of% @OMA.S_mo_335006.main := by
  exact ⟨OMA.Aux_mo_335006.p1, OMA.Aux_mo_335006.p2,
    OMA.Aux_mo_335006.p3, OMA.Aux_mo_335006.p4⟩
