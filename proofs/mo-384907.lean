import OMAStatements.S_mo_384907
import Mathlib

open OMA.S_mo_384907

namespace HV18v

structure Ext (k G : Type*) [Field k] [Group G] (α : G → G → kˣ) where
  s : kˣ
  g : G

variable {k G : Type*} [Field k] [Group G] {α : G → G → kˣ}

lemma Ext.ext2 {p q : Ext k G α} (h1 : p.s = q.s) (h2 : p.g = q.g) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

def M (α : G → G → kˣ) : Mul (Ext k G α) := ⟨fun p q => ⟨p.s * q.s * α p.g q.g, p.g * q.g⟩⟩
def O (α : G → G → kˣ) : One (Ext k G α) := ⟨⟨1, 1⟩⟩
def I (α : G → G → kˣ) : Inv (Ext k G α) := ⟨fun p => ⟨p.s⁻¹ * (α p.g⁻¹ p.g)⁻¹, p.g⁻¹⟩⟩

def grp (hc : ∀ s t r : G, α s t * α (s * t) r = α s (t * r) * α t r)
    (hn : ∀ s : G, α 1 s = 1 ∧ α s 1 = 1) : Group (Ext k G α) :=
  @Group.ofLeftAxioms _ (M α) (I α) (O α)
    (fun a b c => Ext.ext2 (by
      show a.s * b.s * α a.g b.g * c.s * α (a.g * b.g) c.g =
        a.s * (b.s * c.s * α b.g c.g) * α a.g (b.g * c.g)
      have h := hc a.g b.g c.g
      calc a.s * b.s * α a.g b.g * c.s * α (a.g * b.g) c.g
          = a.s * b.s * c.s * (α a.g b.g * α (a.g * b.g) c.g) := by ac_rfl
        _ = a.s * b.s * c.s * (α a.g (b.g * c.g) * α b.g c.g) := by rw [h]
        _ = a.s * (b.s * c.s * α b.g c.g) * α a.g (b.g * c.g) := by ac_rfl)
      (mul_assoc a.g b.g c.g))
    (fun a => Ext.ext2 (by show 1 * a.s * α 1 a.g = a.s; rw [(hn _).1]; simp) (one_mul a.g))
    (fun a => Ext.ext2 (by
      show a.s⁻¹ * (α a.g⁻¹ a.g)⁻¹ * a.s * α a.g⁻¹ a.g = 1
      rw [mul_comm a.s⁻¹, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel])
      (inv_mul_cancel a.g))

end HV18v

open HV18v in
theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc hn a g ha x hx
  let _ := grp (k := k) hc hn
  let L : G → Ext k G α := fun t => ⟨1, t⟩
  have mulL : ∀ s t, L s * L t = ⟨α s t, s * t⟩ := fun s t =>
    Ext.ext2 (by show 1 * 1 * α s t = α s t; simp) rfl
  have comm_iff : ∀ s t : G, s * t = t * s → (Commute (L s) (L t) ↔ α s t = α t s) := by
    intro s t hst
    constructor
    · intro h; have := congrArg Ext.s h.eq; rwa [mulL, mulL] at this
    · intro h; show L s * L t = L t * L s; rw [mulL, mulL, h, hst]
  have gproj : ∀ p q : Ext k G α, (p * q).g = p.g * q.g := fun _ _ => rfl
  have iproj : ∀ p : Ext k G α, p⁻¹.g = p.g⁻¹ := fun _ => rfl
  have decomp : ∀ p : Ext k G α, p = (⟨p.s, 1⟩ : Ext k G α) * L p.g := fun p =>
    Ext.ext2 (by show p.s = p.s * 1 * α 1 p.g; rw [(hn _).1]; simp)
      (by show p.g = 1 * p.g; simp)
  have central : ∀ (c : kˣ) (p : Ext k G α), Commute (⟨c, 1⟩ : Ext k G α) p := fun c p =>
    Ext.ext2 (by show c * p.s * α 1 p.g = p.s * c * α p.g 1; rw [(hn _).1, (hn _).2, mul_comm c])
      (by show 1 * p.g = p.g * 1; simp)
  have hy : (g⁻¹ * x * g) * a = a * (g⁻¹ * x * g) := by
    have h' : x * (g * a * g⁻¹) = (g * a * g⁻¹) * x := hx
    calc g⁻¹ * x * g * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * a * g⁻¹) * x) * g := by rw [h']
      _ = a * (g⁻¹ * x * g) := by group
  have h1 : Commute (L (g⁻¹ * x * g)) (L a) := (comm_iff _ a hy).2 (ha _ hy)
  have conjC : ∀ (h p q : Ext k G α), Commute p q → Commute (h * p * h⁻¹) (h * q * h⁻¹) := by
    intro h p q hpq
    show h * p * h⁻¹ * (h * q * h⁻¹) = h * q * h⁻¹ * (h * p * h⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc p, hpq.eq, mul_assoc]
  have h2 := conjC (L g) _ _ h1
  have hgx : (L g * L (g⁻¹ * x * g) * (L g)⁻¹).g = x := by
    rw [gproj, gproj, iproj]; show g * (g⁻¹ * x * g) * g⁻¹ = x; group
  have hgb : (L g * L a * (L g)⁻¹).g = g * a * g⁻¹ := by
    rw [gproj, gproj, iproj]
  rw [decomp (L g * L (g⁻¹ * x * g) * (L g)⁻¹), decomp (L g * L a * (L g)⁻¹), hgx, hgb] at h2
  have cancel : ∀ (c d : kˣ) (p q : Ext k G α),
      Commute ((⟨c, 1⟩ : Ext k G α) * p) ((⟨d, 1⟩ : Ext k G α) * q) → Commute p q := by
    intro c d p q h
    have h3 := (central c _).inv_left.mul_left h
    have h4 := ((central d _).inv_left.symm).mul_right h3
    simpa only [inv_mul_cancel_left] using h4
  exact (comm_iff x _ hx).1 (cancel _ _ _ _ h2)
