import OMAStatements.S_mo_296479
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

open OMA.S_mo_296479

namespace OMA.P_mo_296479

def Obj (G : SimplicialGroup) (n : Nat) := G.obj n

instance (G : SimplicialGroup) (n : Nat) : Group (Obj G n) :=
  letI : One (Obj G n) := ⟨(G.grp n).one⟩
  letI : Mul (Obj G n) := ⟨(G.grp n).mul⟩
  letI : Inv (Obj G n) := ⟨(G.grp n).inv⟩
  Group.ofLeftAxioms (G.grp n).mul_assoc (G.grp n).one_mul (G.grp n).inv_mul

variable (G : SimplicialGroup)

def D (n i : Nat) (x : Obj G (n+1)) : Obj G n := G.d n i x
def S (n i : Nat) (x : Obj G n) : Obj G (n+1) := G.s n i x

@[local simp] lemma do1 (n i) (h : i ≤ n+1) : D G n i 1 = 1 := G.d_one n i h
@[local simp] lemma dm (n i) (x y : Obj G (n+1)) (h : i ≤ n+1) :
    D G n i (x*y) = D G n i x * D G n i y := G.d_mul n i x y h
@[local simp] lemma di (n i) (x : Obj G (n+1)) (h : i ≤ n+1) :
    D G n i x⁻¹ = (D G n i x)⁻¹ := G.d_inv n i x h
@[local simp] lemma so1 (n i) (h : i ≤ n) : S G n i 1 = 1 := G.s_one n i h
@[local simp] lemma sm (n i) (x y : Obj G n) (h : i ≤ n) :
    S G n i (x*y) = S G n i x * S G n i y := G.s_mul n i x y h
@[local simp] lemma si (n i) (x : Obj G n) (h : i ≤ n) :
    S G n i x⁻¹ = (S G n i x)⁻¹ := G.s_inv n i x h
@[local simp] lemma dl (n i j) (x : Obj G (n+1)) (h : i < j) (hj : j ≤ n+1) :
    D G (n+1) i (S G (n+1) j x) = S G n (j-1) (D G n i x) := G.ds_lt n i j x h hj
@[local simp] lemma de (n j) (x : Obj G n) (h : j ≤ n) :
    D G n j (S G n j x) = x := G.ds_eq n j x h
@[local simp] lemma ds (n j) (x : Obj G n) (h : j ≤ n) :
    D G n (j+1) (S G n j x) = x := G.ds_succ n j x h
@[local simp] lemma dg (n i j) (x : Obj G (n+1)) (h : j+1 < i) (hi : i ≤ n+2) :
    D G (n+1) i (S G (n+1) j x) = S G n j (D G n (i-1) x) := G.ds_gt n i j x h hi

def C {n} (a b : Obj G n) := a*b*a⁻¹*b⁻¹
def P (x y : Obj G 1) := C G (S G 1 1 x) (S G 1 0 y) * (C G (S G 1 0 x) (S G 1 1 y))⁻¹
def Z (m) (x : Obj G (m+1)) := ∀ i, i ≤ m+1 → D G m i x = 1
def B (m) (x : Obj G m) := ∃ u : Obj G (m+1),
  (∀ i, 1 ≤ i → i ≤ m+1 → D G m i u = 1) ∧ D G m 0 u = x

def K (m) : Subgroup (Obj G m) where
  carrier := {x | B G m x}
  one_mem' := ⟨1, fun i _ hi => do1 G m i hi, do1 G m 0 (by omega)⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ea⟩ ⟨v, hv, eb⟩
    exact ⟨u*v, fun i h hi => by simp [dm G m i u v hi, hu i h hi, hv i h hi],
      by simp (disch := omega) [ea, eb]⟩
  inv_mem' := by
    rintro a ⟨u, hu, ea⟩
    exact ⟨u⁻¹, fun i h hi => by simp [di G m i u hi, hu i h hi],
      by simp (disch := omega) [ea]⟩

instance (m) : (K G m).Normal where
  conj_mem := by
    rintro a ⟨u, hu, ea⟩ g
    refine ⟨S G m 0 g * u * (S G m 0 g)⁻¹, fun i h hi => ?_, ?_⟩
    · simp [dm G m i _ _ hi, di G m i _ hi, hu i h hi]
    · simp (disch := omega) [ea]

abbrev q (m) := QuotientGroup.mk' (K G m)

lemma bq {m} {x : Obj G m} : B G m x ↔ q G m x = 1 :=
  (QuotientGroup.eq_one_iff (N := K G m) x).symm

lemma hq {m} {x y : Obj G m} : Homotopic G m x y ↔ q G m x = q G m y := by
  change B G m (x*y⁻¹) ↔ _
  rw [bq, map_mul, map_inv, mul_inv_eq_one]

lemma cb (m) (g z : Obj G (m+1)) (hg : D G m 0 g = 1) (hz : Z G m z) :
    B G (m+1) (C G g z) := by
  refine ⟨S G (m+1) 0 (C G g z) * (C G (S G (m+1) 1 g) (S G (m+1) 0 z))⁻¹, ?_, ?_⟩
  · intro i h hi
    rcases (show i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl | rfl | h'
    · simp (disch := omega) [C]
    · simp (disch := omega) [C, hz 1 (by omega)] <;> group
    · simp (disch := omega) [C, hz (i-1) (by omega)] <;> group
  · simp (disch := omega) [C, hg]

lemma cq (m) (g z : Obj G (m+1)) (hg : D G m 0 g = 1) (hz : Z G m z) :
    q G (m+1) g * q G (m+1) z * (q G (m+1) g)⁻¹ = q G (m+1) z := by
  have h := (bq G).mp (cb G m g z hg hz)
  simpa [C, mul_inv_eq_one] using h

lemma pc (x y : Obj G 1) (hx : Z G 0 x) (hy : Z G 0 y) : Z G 1 (P G x y) := by
  intro i hi
  interval_cases i <;>
    simp (disch := omega) [P, C, hx 0 (by omega), hx 1 (by omega), hy 0 (by omega), hy 1 (by omega)]

lemma symmP (x y : Obj G 1) (hx : Z G 0 x) (hy : Z G 0 y) :
    q G 2 (P G y x) = q G 2 (P G x y) := by
  let a := C G (S G 1 1 x) (S G 1 0 y)
  have ha : D G 1 0 a⁻¹ = 1 := by simp (disch := omega) [a, C, hx 0 (by omega)]
  rw [← cq G 1 a⁻¹ (P G x y) ha (pc G x y hx hy)]
  simp [a, P, C] <;> group

lemma twist (z t : Obj G 2) (hz0 : D G 1 0 z = 1) (hz2 : D G 1 2 z = 1)
    (ht : D G 1 1 t = 1) : B G 2 (C G t z) := by
  refine ⟨C G (S G 2 0 t) (S G 2 0 z) * (C G (S G 2 0 t) (S G 2 1 z))⁻¹, ?_, ?_⟩
  · intro i h hi
    interval_cases i <;> simp (disch := omega) [C, hz2, ht]
  · simp (disch := omega) [C, hz0]

lemma linearL (x₁ x₂ y : Obj G 1) (h₁ : Z G 0 x₁) (h₂ : Z G 0 x₂) (hy : Z G 0 y) :
    q G 2 (P G (x₁*x₂) y) = q G 2 (P G x₁ y) * q G 2 (P G x₂ y) := by
  let a := S G 1 1 x₁
  let b := S G 1 0 x₁
  let u := C G (S G 1 1 x₂) (S G 1 0 y)
  let v := C G (S G 1 0 x₂) (S G 1 1 y)
  have ht : D G 1 1 (a⁻¹*b) = 1 := by simp (disch := omega) [a, b]
  have hv0 : D G 1 0 v = 1 := by simp (disch := omega) [v, C, hy 0 (by omega)]
  have hv2 : D G 1 2 v = 1 := by simp (disch := omega) [v, C, h₂ 1 (by omega)]
  have he := (bq G).mp (twist G v (a⁻¹*b) hv0 hv2 ht)
  have ht' : (q G 2 a)⁻¹ * q G 2 b * q G 2 v * ((q G 2 b)⁻¹ * q G 2 a) = q G 2 v := by
    simpa [C, mul_assoc, mul_inv_eq_iff_eq_mul] using congrArg (fun w => w * q G 2 v) he
  have hab : q G 2 b * q G 2 v * (q G 2 b)⁻¹ = q G 2 a * q G 2 v * (q G 2 a)⁻¹ := by
    have h := congrArg (fun w => q G 2 a * w * (q G 2 a)⁻¹) ht'
    group at h
    simpa only [zpow_neg_one] using h
  have ha : D G 1 0 a = 1 := by simp (disch := omega) [a, h₁ 0 (by omega)]
  have hu : D G 1 0 (a*u*a⁻¹) = 1 := by simp (disch := omega) [u, C, ha, h₂ 0 (by omega)]
  have hm := cq G 1 (a*u*a⁻¹) (P G x₁ y) hu (pc G x₁ y h₁ hy)
  simp only [map_mul, map_inv] at hm
  have hc : (q G 2 a * q G 2 u * (q G 2 a)⁻¹) * q G 2 (P G x₁ y) =
      q G 2 (P G x₁ y) * (q G 2 a * q G 2 u * (q G 2 a)⁻¹) :=
    mul_inv_eq_iff_eq_mul.mp hm
  calc
    _ = (q G 2 a * q G 2 u * (q G 2 a)⁻¹) * q G 2 (P G x₁ y) *
        (q G 2 b * q G 2 v * (q G 2 b)⁻¹)⁻¹ := by simp (disch := omega) [P, a, b, u, v, C] <;> group
    _ = q G 2 (P G x₁ y) * (q G 2 a * q G 2 (P G x₂ y) * (q G 2 a)⁻¹) := by
      rw [hab, hc]
      simp [P, u, v] <;> group
    _ = _ := by rw [cq G 1 a (P G x₂ y) ha (pc G x₂ y h₂ hy)]

lemma zmul {m} {x y : Obj G (m+1)} (hx : Z G m x) (hy : Z G m y) : Z G m (x*y) :=
  fun i hi => by simp [dm G m i x y hi, hx i hi, hy i hi]

lemma linearR (x y₁ y₂ : Obj G 1) (hx : Z G 0 x) (h₁ : Z G 0 y₁) (h₂ : Z G 0 y₂) :
    q G 2 (P G x (y₁*y₂)) = q G 2 (P G x y₁) * q G 2 (P G x y₂) := by
  rw [symmP G (y₁*y₂) x (zmul G h₁ h₂) hx, linearL G y₁ y₂ x h₁ h₂ hx,
    symmP G x y₁ hx h₁, symmP G x y₂ hx h₂]

lemma vanish (x y : Obj G 1) (hx : B G 1 x) (hy : Z G 0 y) : B G 2 (P G x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨C G (S G 2 2 u) (S G 2 0 (S G 1 0 y)) *
    (C G (S G 2 1 u) (S G 2 2 (S G 1 0 y)))⁻¹ *
    C G (S G 2 0 u) (S G 2 1 (S G 1 1 y)), ?_, ?_⟩
  · intro i h hi
    interval_cases i <;> simp (disch := omega) [C, hu 1 (by omega) (by omega),
      hu 2 (by omega) (by omega), hy 1 (by omega)] <;> group
  · simp (disch := omega) [P, C, hy 0 (by omega)]

lemma descendL (x₁ x₂ y : Obj G 1) (h₁ : Z G 0 x₁) (h₂ : Z G 0 x₂) (hy : Z G 0 y)
    (h : Homotopic G 1 x₁ x₂) : q G 2 (P G x₁ y) = q G 2 (P G x₂ y) := by
  have hz : Z G 0 (x₁*x₂⁻¹) := fun i hi => by simp [dm G 0 i _ _ hi, di G 0 i _ hi, h₁ i hi, h₂ i hi]
  have e := linearL G (x₁*x₂⁻¹) x₂ y hz h₂ hy
  have he := (bq G).mp (vanish G (x₁*x₂⁻¹) y h hy)
  simpa [he] using e

end OMA.P_mo_296479

open OMA.P_mo_296479

theorem OMA.solution : type_of% @OMA.S_mo_296479.main := by
  intro G
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m g z hg hz
    exact ⟨cb G m g z hg hz, cb G m g z hg hz⟩
  · intro m x y hx hy
    change Obj G (m+1) at x y
    apply (hq G).2
    change q G (m+1) (x*y) = q G (m+1) (y*x)
    simpa only [map_mul] using mul_inv_eq_iff_eq_mul.mp (cq G m x y (hx 0 (by omega)) hy)
  · intro m x
    exact (hq G).2 rfl
  · intro m x y h
    exact (hq G).2 ((hq G).1 h).symm
  · intro m x y z h₁ h₂
    exact (hq G).2 (((hq G).1 h₁).trans ((hq G).1 h₂))
  · intro m x₁ x₂ y₁ y₂ _ _ _ _ hx hy
    change Obj G (m+1) at x₁ x₂ y₁ y₂
    apply (hq G).2
    change q G (m+1) (x₁*y₁) = q G (m+1) (x₂*y₂)
    simp only [map_mul, (hq G).1 hx, (hq G).1 hy]
  · exact pc G
  · intro x y hx hy
    exact (hq G).2 (symmP G x y hx hy)
  · intro x₁ x₂ y h₁ h₂ hy
    exact (hq G).2 ((linearL G x₁ x₂ y h₁ h₂ hy).trans (map_mul _ _ _).symm)
  · intro x y₁ y₂ hx h₁ h₂
    exact (hq G).2 ((linearR G x y₁ y₂ hx h₁ h₂).trans (map_mul _ _ _).symm)
  · exact vanish G
  · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hx hy
    apply (hq G).2
    change q G 2 (P G x₁ y₁) = q G 2 (P G x₂ y₂)
    rw [descendL G x₁ x₂ y₁ hx₁ hx₂ hy₁ hx, symmP G y₁ x₂ hy₁ hx₂,
      descendL G y₁ y₂ x₂ hy₁ hy₂ hx₂ hy, symmP G x₂ y₂ hx₂ hy₂]
