import OMAStatements.S_mo_311696
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index

/-!
The first limit of the conjugation tower identifies two elements exactly
when they have the same image at a common finite stage. For finite stages,
a single transition realizes all such identifications from a given stage.
Kernels of length-k transitions lie in the k-th upper central subgroup.
-/

namespace OMA.R_mo_311696_R1

open OMA.S_mo_311696
open Function

private abbrev Representatives (G : GrpCat.{0}) := Σ n : ℕ, stage G n

private abbrev Step (G : GrpCat.{0}) (x y : Representatives G) : Prop :=
  ∃ (n : ℕ) (g : stage G n), x = ⟨n, g⟩ ∧ y = ⟨n + 1, next G n g⟩

private def step (G : GrpCat.{0}) (x : Representatives G) : Representatives G :=
  ⟨x.1 + 1, next G x.1 x.2⟩

private def advance (G : GrpCat.{0}) (n : ℕ) : (k : ℕ) → stage G n →* stage G (n + k)
  | 0 => MonoidHom.id _
  | k + 1 => (next G (n + k)).comp (advance G n k)

private theorem advance_rep (G : GrpCat.{0}) (n k : ℕ) (x : stage G n) :
    (step G)^[k] ⟨n, x⟩ = ⟨n + k, advance G n k x⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih]; rfl

private theorem collide_trans {G : GrpCat.{0}} {x y z : Representatives G}
    (hxy : ∃ k l, (step G)^[k] x = (step G)^[l] y)
    (hyz : ∃ k l, (step G)^[k] y = (step G)^[l] z) :
    ∃ k l, (step G)^[k] x = (step G)^[l] z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  rw [iterate_add_apply, hab, ← iterate_add_apply, Nat.add_comm c b,
    iterate_add_apply, hcd, iterate_add_apply]

private def collisionSetoid (G : GrpCat.{0}) : Setoid (Representatives G) where
  r x y := ∃ k l, (step G)^[k] x = (step G)^[l] y
  iseqv := ⟨fun _ => ⟨0, 0, rfl⟩, fun ⟨k, l, h⟩ => ⟨l, k, h.symm⟩, collide_trans⟩

private def intoLimit (G : GrpCat.{0}) (x : Representatives G) : omegaStage G :=
  Quot.mk (Step G) x

private theorem iterate_intoLimit (G : GrpCat.{0}) (x : Representatives G) (k : ℕ) :
    intoLimit G ((step G)^[k] x) = intoLimit G x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    let y := (step G)^[k] x
    exact (Quot.sound (r := Step G) ⟨y.1, y.2, rfl, rfl⟩).symm.trans ih

/-- Two representatives of the limit coincide exactly when their images
coincide after finitely many conjugation maps from each stage. -/
private theorem limit_eq_iff_collision (G : GrpCat.{0}) (x y : Representatives G) :
    intoLimit G x = intoLimit G y ↔ ∃ k l, (step G)^[k] x = (step G)^[l] y := by
  constructor
  · intro h
    let f : omegaStage G → Quotient (collisionSetoid G) :=
      Quot.lift Quotient.mk'' (by
        rintro _ _ ⟨n, g, rfl, rfl⟩
        exact Quotient.sound ⟨1, 0, rfl⟩)
    exact Quotient.exact (congrArg f h)
  · rintro ⟨k, l, h⟩
    rw [← iterate_intoLimit G x k, ← iterate_intoLimit G y l, h]

private theorem same_stage_eq (G : GrpCat.{0}) (n : ℕ) (x y : stage G n) :
    intoLimit G ⟨n, x⟩ = intoLimit G ⟨n, y⟩ ↔ ∃ k, advance G n k x = advance G n k y := by
  rw [limit_eq_iff_collision]
  constructor
  · rintro ⟨k, l, h⟩
    rw [advance_rep, advance_rep] at h
    have hkl : k = l := Nat.add_left_cancel (congrArg Sigma.fst h)
    subst l
    exact ⟨k, Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq⟩
  · rintro ⟨k, h⟩
    exact ⟨k, k, by rw [advance_rep, advance_rep, h]⟩

private theorem advance_eq_mono (G : GrpCat.{0}) {n k l : ℕ} {x y : stage G n}
    (hle : k ≤ l) (h : advance G n k x = advance G n k y) :
    advance G n l x = advance G n l y := by
  induction hle with
  | refl => exact h
  | step _ ih => exact congrArg (next G _) ih

/-- A composite of `k` conjugation maps can kill only elements in the
`k`-th term of the upper central series of its starting group. -/
private theorem ker_advance_le (G : GrpCat.{0}) (n k : ℕ) :
    (advance G n k).ker ≤ Subgroup.upperCentralSeries (stage G n) k := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    intro x hx
    change MulAut.conj (advance G n k x) = (1 : MulAut (stage G (n + k))) at hx
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have h := DFunLike.congr_fun hx (advance G n k y)
    change advance G n k x * advance G n k y * (advance G n k x)⁻¹ = advance G n k y at h
    exact mul_inv_eq_iff_eq_mul.mp h

private theorem finite_stage (G : GrpCat.{0}) [Finite G] (n : ℕ) : Finite (stage G n) := by
  induction n with
  | zero => exact ‹Finite G›
  | succ n ih =>
    let _ := ih
    change Finite (MulAut (stage G n))
    exact Finite.of_injective (fun g : MulAut (stage G n) => (g : stage G n → stage G n))
      DFunLike.coe_injective

private theorem finite_collapse (G : GrpCat.{0}) [Finite G] (n : ℕ) :
    ∃ k, ∀ x y : stage G n,
      advance G n k x = advance G n k y ↔ intoLimit G ⟨n, x⟩ = intoLimit G ⟨n, y⟩ := by
  classical
  let _ := finite_stage G n
  let _ := Fintype.ofFinite (stage G n)
  let delay (p : stage G n × stage G n) : ℕ :=
    if e : intoLimit G ⟨n, p.1⟩ = intoLimit G ⟨n, p.2⟩ then
      ((same_stage_eq G n p.1 p.2).mp e).choose else 0
  let k := Finset.univ.sup delay
  refine ⟨k, fun x y => ⟨fun h => (same_stage_eq G n x y).mpr ⟨k, h⟩, fun h => ?_⟩⟩
  let witness := (same_stage_eq G n x y).mp h
  have hle : delay (x, y) ≤ k := Finset.le_sup (f := delay) (Finset.mem_univ (x, y))
  have hd : delay (x, y) = witness.choose := dif_pos h
  rw [hd] at hle
  exact advance_eq_mono G hle witness.choose_spec

private theorem range_card_le_limit (G : GrpCat.{0}) [Finite G] [Finite (omegaStage G)] (n : ℕ) :
    ∃ k, Nat.card (advance G n k).range ≤ Nat.card (omegaStage G) := by
  classical
  obtain ⟨k, hk⟩ := finite_collapse G n
  let f := advance G n k
  let lift (v : f.range) : omegaStage G := intoLimit G ⟨n, v.property.choose⟩
  refine ⟨k, Nat.card_le_card_of_injective lift ?_⟩
  intro x y eq
  apply Subtype.ext
  exact x.property.choose_spec.symm.trans ((hk _ _).mpr eq |>.trans y.property.choose_spec)

/-- If all upper central terms have size at most `B` and the limit is finite,
every stage has size at most `B` times the size of the limit. -/
private theorem card_bound (G : GrpCat.{0}) [Finite G] [Finite (omegaStage G)]
    (B : ℕ) (hB : ∀ n k, Nat.card (Subgroup.upperCentralSeries (stage G n) k) ≤ B)
    (n : ℕ) : Nat.card (stage G n) ≤ B * Nat.card (omegaStage G) := by
  let _ := finite_stage G n
  obtain ⟨k, hrange⟩ := range_card_le_limit G n
  let kernel := (advance G n k).ker
  have hker : Nat.card kernel ≤ B :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion (ker_advance_le G n k))
      (Subgroup.inclusion_injective _)).trans (hB n k)
  rw [← kernel.card_mul_index, Subgroup.index_ker]
  exact Nat.mul_le_mul hker hrange

/-- Find a finite starting group whose finite-stage group orders are unbounded. -/
def H1 : Prop :=
  ∃ G : GrpCat.{0}, Finite G ∧ ∀ B : ℕ, ∃ n, B < Nat.card (stage G n)

/-- In every finite-start tower with unbounded stage orders, the upper
central subgroups of its finite stages have uniformly bounded size. -/
def H2 : Prop :=
  ∀ G : GrpCat.{0}, Finite G → (∀ B : ℕ, ∃ n, B < Nat.card (stage G n)) →
    ∃ C : ℕ, ∀ n k, Nat.card (Subgroup.upperCentralSeries (stage G n) k) ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_mo_311696.main := by
  rintro ⟨G, finiteG, growth⟩ bounded
  obtain ⟨C, hC⟩ := bounded G finiteG growth
  refine ⟨G, finiteG, not_finite_iff_infinite.mp fun finiteLimit => ?_⟩
  let _ := finiteG
  let _ := finiteLimit
  obtain ⟨n, hn⟩ := growth (C * Nat.card (omegaStage G))
  exact (not_lt_of_ge (card_bound G C hC n)) hn

end OMA.R_mo_311696_R1
