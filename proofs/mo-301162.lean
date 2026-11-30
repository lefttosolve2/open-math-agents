import OMAStatements.S_mo_301162
import Mathlib

/-!
The answer is no, already for `p = 3`. Let the generator of `C_3` act on `V = (ZMod 3)^3`
by the unipotent Jordan block `J`, `J (x, y, z) = (x + y, y + z, z)`, and let `G = V ⋊ C_3`.
Then `|G| = 81`, `[G,G] = {(x, y, 0)}`, `γ_3(G) = {(x, 0, 0)}` and `γ_4(G) = 1`, so `G` has
maximal class. The base `V` is abelian and contains `[G,G]`, so `C_G([G,G]) = V` has exponent
`3`, while `C_9 × C_3` has an element of order `9`.

Coordinates: `(x, y, z, k)` stands for `(v, J^k)` with `v = (x, y, z)`, and
`J^k (x, y, z) = (x + k y + c(k) z, y + k z, z)` with `c(k) = 2k^2 + k = k(k-1)/2` in `ZMod 3`.
-/

namespace OMA.P301162

open scoped commutatorElement

/-- `c k = k (k - 1) / 2` in `ZMod 3`. -/
def c (k : ZMod 3) : ZMod 3 := 2 * k ^ 2 + k

structure W where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  k : ZMod 3
  deriving DecidableEq, Fintype

lemma W.ext' {a b : W} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z)
    (h4 : a.k = b.k) : a = b := by
  cases a; cases b; simp_all

instance : Mul W := ⟨fun a b =>
  ⟨a.x + b.x + a.k * b.y + c a.k * b.z, a.y + b.y + a.k * b.z, a.z + b.z, a.k + b.k⟩⟩
instance : One W := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inv W := ⟨fun a => ⟨-a.x + a.k * a.y - c (-a.k) * a.z, -a.y + a.k * a.z, -a.z, -a.k⟩⟩

lemma three : (3 : ZMod 3) = 0 := rfl

instance : Group W where
  mul_assoc a b d := by
    apply W.ext'
    · show a.x + b.x + a.k * b.y + c a.k * b.z + d.x + (a.k + b.k) * d.y + c (a.k + b.k) * d.z =
        a.x + (b.x + d.x + b.k * d.y + c b.k * d.z) + a.k * (b.y + d.y + b.k * d.z) +
          c a.k * (b.z + d.z)
      unfold c; linear_combination (a.k * b.k * d.z) * three
    · show a.y + b.y + a.k * b.z + d.y + (a.k + b.k) * d.z =
        a.y + (b.y + d.y + b.k * d.z) + a.k * (b.z + d.z)
      ring
    · show a.z + b.z + d.z = a.z + (b.z + d.z); ring
    · show a.k + b.k + d.k = a.k + (b.k + d.k); ring
  one_mul a := by
    apply W.ext'
    · show 0 + a.x + 0 * a.y + c 0 * a.z = a.x; unfold c; ring
    · show 0 + a.y + 0 * a.z = a.y; ring
    · show 0 + a.z = a.z; ring
    · show 0 + a.k = a.k; ring
  mul_one a := by
    apply W.ext'
    · show a.x + 0 + a.k * 0 + c a.k * 0 = a.x; ring
    · show a.y + 0 + a.k * 0 = a.y; ring
    · show a.z + 0 = a.z; ring
    · show a.k + 0 = a.k; ring
  inv_mul_cancel a := by
    apply W.ext'
    · show -a.x + a.k * a.y - c (-a.k) * a.z + a.x + (-a.k) * a.y + c (-a.k) * a.z = 0; ring
    · show -a.y + a.k * a.z + a.y + (-a.k) * a.z = 0; ring
    · show -a.z + a.z = 0; ring
    · show -a.k + a.k = 0; ring

/-- `[G,G] ≤ {(x, y, 0, 0)}` -/
def H1 : Subgroup W where
  carrier := {g | g.z = 0 ∧ g.k = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨show a.z + b.z = 0 by rw [ha.1, hb.1]; ring,
      show a.k + b.k = 0 by rw [ha.2, hb.2]; ring⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨show -a.z = 0 by rw [ha.1]; ring, show -a.k = 0 by rw [ha.2]; ring⟩

/-- `γ_3 ≤ {(x, 0, 0, 0)}` -/
def H2 : Subgroup W where
  carrier := {g | g.y = 0 ∧ g.z = 0 ∧ g.k = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨?_, ?_, ?_⟩
    · show a.y + b.y + a.k * b.z = 0
      rw [ha.1, hb.1, ha.2.2]; ring
    · show a.z + b.z = 0
      rw [ha.2.1, hb.2.1]; ring
    · show a.k + b.k = 0
      rw [ha.2.2, hb.2.2]; ring
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨?_, ?_, ?_⟩
    · show -a.y + a.k * a.z = 0
      rw [ha.1, ha.2.1]; ring
    · show -a.z = 0
      rw [ha.2.1]; ring
    · show -a.k = 0
      rw [ha.2.2]; ring

lemma comm1 : ∀ a b : W, ⁅a, b⁆.z = 0 ∧ ⁅a, b⁆.k = 0 := by decide +kernel

lemma comm2 : ∀ a b : W, a.z = 0 → a.k = 0 →
    ⁅a, b⁆.y = 0 ∧ ⁅a, b⁆.z = 0 ∧ ⁅a, b⁆.k = 0 := by decide +kernel

lemma comm3 : ∀ a b : W, a.y = 0 → a.z = 0 → a.k = 0 → ⁅a, b⁆ = 1 := by decide +kernel

lemma lcs1 : (⊤ : Subgroup W).lowerCentralSeries 1 ≤ H1 := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro a _ b _
  exact comm1 a b

lemma lcs2 : (⊤ : Subgroup W).lowerCentralSeries 2 ≤ H2 := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro a ha b _
  have := lcs1 ha
  exact comm2 a b this.1 this.2

lemma lcs3 : (⊤ : Subgroup W).lowerCentralSeries 3 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro a ha b _
  have := lcs2 ha
  rw [Subgroup.mem_bot]
  exact comm3 a b this.1 this.2.1 this.2.2

def s : W := ⟨0, 0, 0, 1⟩
def e3 : W := ⟨0, 0, 1, 0⟩

lemma lcs2_ne : (⊤ : Subgroup W).lowerCentralSeries 2 ≠ ⊥ := by
  intro h
  have h1 : ⁅s, e3⁆ ∈ (⊤ : Subgroup W).lowerCentralSeries 1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : ⁅⁅s, e3⁆, s⁆ ∈ (⊤ : Subgroup W).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top _)
  rw [h, Subgroup.mem_bot] at h2
  exact absurd h2 (by decide)

lemma cen_cube : ∀ g : W, ⁅s, e3⁆ * g = g * ⁅s, e3⁆ → g ^ 3 = 1 := by decide +kernel

lemma card_W : Nat.card W = 3 ^ 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

end OMA.P301162

open OMA.P301162 in
open scoped commutatorElement in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301162.main) := by
  intro h
  obtain ⟨e⟩ := h 3 Nat.prime_three (by decide) W card_W lcs3 lcs2_ne
  have hc : ⁅s, e3⁆ ∈ commutator W := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  set a : Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod 3) :=
    (Multiplicative.ofAdd 1, 1) with ha
  have hcube : ∀ g : Subgroup.centralizer ((commutator W : Subgroup W) : Set W), g ^ 3 = 1 := by
    intro g
    apply Subtype.ext
    have hg := (Subgroup.mem_centralizer_iff.mp g.2) _ hc
    simpa using cen_cube g.1 hg
  have h1 : a ^ 3 = 1 := by
    have := congrArg e (hcube (e.symm a))
    simpa [map_pow] using this
  exact absurd h1 (by decide)
