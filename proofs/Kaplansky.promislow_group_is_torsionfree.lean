import FormalConjectures.Wikipedia.Kaplansky
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Every element of the Promislow group has the form `a ^ i * b ^ j * z ^ k`, with
`z = a * b * a * b`. The normal-form argument closes under right multiplication by
the generators and their inverses. The dihedral coordinates rule out finite
order in every nontrivial normal-form case. -/

namespace OMA

open PresentedGroup

abbrev R : Set (FreeGroup (Fin 2)) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  {b⁻¹ * a * a * b * a * a, a⁻¹ * b * b * a * b * b}

abbrev P := PresentedGroup R
abbrev a : P := of (0 : Fin 2)
abbrev b : P := of (1 : Fin 2)
def z : P := a * b * a * b

lemma cz {g h : P} (hh : g * h * g⁻¹ = h⁻¹) (s : ℤˣ) (k : ℤ) :
    h ^ k * g ^ (s : ℤ) = g ^ (s : ℤ) * h ^ (-k) := by
  set x := g ^ (s : ℤ)
  have hx : x * h * x⁻¹ = h⁻¹ := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [x] using hh
    · calc x * h * x⁻¹ = g⁻¹ * (g * h * g⁻¹)⁻¹ * g := by rw [hh, inv_inv]; simp [x]
        _ = h⁻¹ := by group
  rw [show h ^ k = (x * h * x⁻¹) ^ (-k) by rw [hx]; simp, conj_zpow, inv_mul_cancel_right]

lemma nf (g : P) : ∃ i j k : ℤ, g = a ^ i * b ^ j * z ^ k := by
  have h1 : b⁻¹ * (a * a) * b = (a * a)⁻¹ ∧ a⁻¹ * (b * b) * a = (b * b)⁻¹ := by
    constructor <;> apply eq_inv_of_mul_eq_one_left <;>
      [have h := one_of_mem (rels := R) (.inl rfl);
       have h := one_of_mem (rels := R) (.inr rfl)] <;>
      simpa [of, mul_assoc] using h
  have az : a * z * a⁻¹ = z⁻¹ :=
    calc a * z * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a * b * a⁻¹ := by unfold z; group
      _ = b⁻¹ * (a⁻¹ * (b * b) * a)⁻¹ * a⁻¹ * b * a⁻¹ := by rw [h1.1, h1.2, inv_inv]; group
      _ = z⁻¹ := by unfold z; group
  have bz : b * z * b⁻¹ = z⁻¹ :=
    calc b * z * b⁻¹ = a⁻¹ * (a * z * a⁻¹)⁻¹ * a := by rw [az, inv_inv]; unfold z; group
      _ = z⁻¹ := by group
  have hba (s : ℤˣ) : b * a ^ (s : ℤ) = a ^ ((-s : ℤˣ) : ℤ) * (b⁻¹ * z⁻¹) := by
    rw [show b⁻¹ * z⁻¹ = z * b⁻¹ by simpa using (cz bz (-1) 1).symm]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [z]
    · group
    · rw [show b * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a by rw [h1.1]; group]; group
  have hb2 (s : ℤˣ) (q : ℤ) : b ^ (2 * q) * a ^ (s : ℤ) = a ^ (s : ℤ) * b ^ (2 * -q) := by
    rw [zpow_mul, zpow_mul, zpow_two]
    simpa [inv_zpow, zpow_neg] using cz (by simpa using h1.2 : a⁻¹ * (b * b) * (a⁻¹)⁻¹ = _) (-s) q
  obtain ⟨⟨L⟩⟩ := g
  change ∃ i j k : ℤ, mk R (FreeGroup.mk L) = a ^ i * b ^ j * z ^ k
  induction L using List.reverseRecOn with
  | nil => exact ⟨0, 0, 0, by change mk R 1 = 1; simp⟩
  | append_singleton tl hd ih =>
    obtain ⟨i, j, k, h⟩ := ih
    rw [← FreeGroup.mul_mk, map_mul, h]
    rcases hd with ⟨r, t⟩
    set s : ℤˣ := if t then 1 else -1
    rw [show mk R (FreeGroup.mk [(r, t)]) = of r ^ (s : ℤ) by
      cases t <;> simp [s, of, FreeGroup.of, ← map_inv, FreeGroup.inv_mk, FreeGroup.invRev]]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [mul_assoc, cz az s, ← mul_assoc, mul_assoc (a ^ i)]
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' j
      · exact ⟨i + s, 2 * -q, -k, by rw [hb2 s, zpow_add]; group⟩
      · exact ⟨i + (-s : ℤˣ), 2 * -q + -1, -1 + -k, by
          rw [zpow_add_one, mul_assoc (b ^ (2 * q)), hba s, ← mul_assoc (b ^ (2 * q)), hb2 (-s),
            zpow_add, zpow_add, zpow_add, zpow_neg_one]; group⟩
    · exact ⟨i, j + s, -k, by rw [mul_assoc, cz bz s, ← mul_assoc, mul_assoc (a ^ i), ← zpow_add]⟩

open DihedralGroup

abbrev D := DihedralGroup 0
def φ : P →* D × D × D := PresentedGroup.toGroup
  (f := fun i => if i = 0 then (r 1, sr 1, sr 0) else (sr 0, r 1, sr 1)) (by rintro _ (rfl | rfl) <;> norm_num [one_def])

lemma fE (t : ZMod 0) (p : ℤ) : (sr t : D) ^ (2*p) = 1 := by simp [zpow_mul, sq]

end OMA

open OMA DihedralGroup in
theorem OMA.solution : type_of% @Kaplansky.promislow_group_is_torsionfree := by
  intro g hne hg
  obtain ⟨n, hn, hp⟩ := hg.exists_pow_eq_one
  have Z (t : ℤ) (h : (r ((Int.cast t : ZMod 0) * n) : D) = 1) : t = 0 :=
    Int.cast_eq_zero.mp ((mul_eq_zero.mp (r.inj (h.trans one_def))).resolve_right
      (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨i,j,k,rfl⟩ := nf g
  have h := congrArg φ hp
  simp [φ, a, b, z] at h
  rcases Int.even_or_odd' j with ⟨q,rfl|rfl⟩
  · obtain rfl := Z i (by simpa [fE] using h.1)
    have := Z (2*q) (by simpa using h.2.1)
    have := Z (2*k) (by simpa [fE, one_add_one_eq_two] using h.2.2)
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ k = 0 := by omega
    exact hne (by simp)
  · rcases Int.even_or_odd' i with ⟨p,rfl|rfl⟩
    · have := Z (2*q+1) (by simpa [fE] using h.2.1)
      omega
    · have := Z (1+2*k) (by simpa [zpow_add,fE,one_add_one_eq_two] using h.2.2)
      omega
