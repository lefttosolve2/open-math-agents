import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


open scoped BigOperators
open Finset

namespace JaegerDilation

/-- A coordinatewise dilation can separate two prescribed collections when
the product of their cardinalities is smaller than the nonzero-vector space.
Taking `T` to be the coordinate change between two bases gives Lemma 4 of
Nagy and Pach, https://arxiv.org/abs/2107.03956. -/
theorem q29 {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (U V : ι → Finset F) (T : (ι → F) → (ι → F)) (hV : ∀ i, 0 ∉ V i)
    (q94 : (∏ i, (U i).card) * (∏ i, (V i).card) <
      (Fintype.card F - 1) ^ Fintype.card ι) :
    ∃ q39 : ι → F, (∀ i, q39 i ≠ 0) ∧ ∀ x y : ι → F,
      (∀ i, x i ∈ U i) → (∀ i, y i ∈ V i) → T x ≠ fun i => q39 i * y i := by
  classical
  let D := (∀ i, ↥(U i)) × (∀ i, ↥(V i))
  let W := ι → {z : F // z ≠ 0}
  let q61 (w : W) : ι → F := fun i => w i
  let q117 (a : D) : ι → F := fun i => T (fun j => a.1 j) i / a.2 i
  let q126 : Finset (ι → F) := (univ : Finset D).image q117
  let q53 : Finset (ι → F) := (univ : Finset W).image q61
  have q122 : q126.card ≤ (∏ i, (U i).card) * (∏ i, (V i).card) := by
    calc
      _ ≤ (univ : Finset D).card := card_image_le
      _ = _ := by simp [D, Fintype.card_prod, Fintype.card_pi]
  have hc : Fintype.card {z : F // z ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have q133 : Function.Injective q61 := by
    intro w z h
    funext i
    exact Subtype.ext (congrFun h i)
  have q73 : q53.card = (Fintype.card F - 1) ^ Fintype.card ι := by
    change ((univ : Finset W).image q61).card = _
    rw [card_image_of_injective _ q133, card_univ]
    dsimp [W]
    rw [Fintype.card_fun, hc]
  have q102 : q126.card < q53.card := by
    apply q122.trans_lt
    rwa [q73]
  have hx : ∃ w ∈ q53, w ∉ q126 := by
    by_contra! h
    exact (not_le_of_gt q102) (card_le_card h)
  obtain ⟨w, hw, q123⟩ := hx
  obtain ⟨q39, _, rfl⟩ := mem_image.mp hw
  refine ⟨q61 q39, fun i => (q39 i).2, ?_⟩
  intro x y q144 q136 q87
  apply q123
  refine mem_image.mpr ⟨⟨fun i => ⟨x i, q144 i⟩, fun i => ⟨y i, q136 i⟩⟩, mem_univ _, ?_⟩
  funext i
  change T x i / y i = (q39 i : F)
  have q148 : y i ≠ 0 := fun hy => hV i (hy ▸ q136 i)
  exact (div_eq_iff q148).mpr (congrFun q87 i)

end JaegerDilation




open Finset

namespace JaegerMidpoints

private theorem q58 (k : ℕ) (hk : 9 ≤ k) : (2 * k + 1) ^ 2 + 1 < 2 ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 9 + r := ⟨k - 9, by omega⟩
  clear hk
  induction r with
  | zero => decide
  | succ r ih =>
    have q113 : (2 * (9 + (r + 1)) + 1 : ℕ) ^ 2 + 1 ≤ 2 * ((2 * (9 + r) + 1) ^ 2 + 1) := by
      calc
        _ ≤ (2 * (9 + (r + 1)) + 1) ^ 2 + 1 + (4 * r ^ 2 + 68 * r + 282) := Nat.le_add_right _ _
        _ = _ := by ring
    have q83 : (2 : ℕ) ^ (9 + (r + 1)) = 2 * 2 ^ (9 + r) := by
      rw [← Nat.add_assoc, pow_succ']
    rw [q83]
    exact q113.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- A nonempty set in which each point is the midpoint of two distinct
members, built by successively halving `(p-1)/2` and reflecting the chain. -/
theorem q51 (p : ℕ) (hp : 5 ≤ p) (q119 : p % 2 = 1) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ≤ 2 * (Nat.log 2 ((p - 1) / 2) + 1) + 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let a := (p - 1) / 2
  let k := Nat.log 2 a
  let f (i : ℕ) : ZMod p := ((a / 2 ^ i : ℕ) : ZMod p)
  let P := (range (k + 1)).image f
  let N := P.image fun x : ZMod p => -x
  let S := insert 0 (P ∪ N)
  have ha : 0 < a := by dsimp [a]; omega
  have q147 : 2 * a + 1 = p := by dsimp [a]; omega
  have q83 : 2 ^ k ≤ a := Nat.pow_log_le_self 2 ha.ne'
  have hpow' : a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have q103 (i : ℕ) (hi : i ≤ k) : 0 < a / 2 ^ i :=
    Nat.div_pos ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans q83) (by positivity)
  have hf (i : ℕ) (hi : i ≤ k) : f i ∈ P := mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have q141 (i : ℕ) (hi : i ≤ k) : f i ∈ S := mem_insert_of_mem (mem_union_left _ (hf i hi))
  have q104 : a / 2 ^ k = 1 := by
    apply le_antisymm _ (q103 k le_rfl)
    have hl : a / (2 ^ k) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [pow_succ'] using hpow')
    omega
  have q137 : (1 : ZMod p) ∈ P := by simpa only [f, q104, Nat.cast_one] using hf k le_rfl
  have h1 : (1 : ZMod p) ∈ S := mem_insert_of_mem (mem_union_left _ q137)
  have q130 : (-1 : ZMod p) ∈ S := mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨1, q137, rfl⟩))
  have h0 : (0 : ZMod p) ∈ S := mem_insert_self _ _
  have q42 (t : ℕ) (ht : 0 < t) (q102 : t < p) : (t : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt q102) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff t p).mp hz))
  have q111 (x : ZMod p) (hx : x ∈ S) : -x ∈ S := by
    rcases mem_insert.mp hx with rfl | hx
    · simpa using h0
    rcases mem_union.mp hx with hx | hx
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa only [neg_neg] using (show y ∈ S from mem_insert_of_mem (mem_union_left _ hy))
  have hP (x : ZMod p) (hx : x ∈ P) : ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have q159 : i ≤ k := by have := mem_range.mp hi; omega
    cases i with
    | zero =>
      refine ⟨-1, q130, 0, h0, ?_, ?_⟩
      · simpa using q42 1 (by decide) (by omega)
      · have q25 := congrArg (fun n : ℕ => (n : ZMod p)) q147
        push_cast at q25
        rw [ZMod.natCast_self] at q25
        simpa only [f, pow_zero, Nat.div_one, add_zero] using eq_neg_of_add_eq_zero_left q25
    | succ i =>
      let t := a / 2 ^ i
      have q112 : 0 < t := q103 i (by omega)
      have q162 : t ≤ a := Nat.div_le_self _ _
      have q134 : t < p := by omega
      have q81 : a / 2 ^ (i + 1) = t / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases he : t % 2 = 0
      · refine ⟨f i, q141 i (by omega), 0, h0, q42 t q112 q134, ?_⟩
        have hn : 2 * (t / 2) = t := by omega
        have q25 := congrArg (fun n : ℕ => (n : ZMod p)) hn
        push_cast at q25
        simpa only [f, q81, add_zero] using q25
      · refine ⟨f i, q141 i (by omega), -1, q130, ?_, ?_⟩
        · intro hh
          change (t : ZMod p) = -1 at hh
          apply q42 (t + 1) (by omega) (by omega)
          simp [hh]
        · have hn : 2 * (t / 2) + 1 = t := by omega
          have q25 := congrArg (fun n : ℕ => (n : ZMod p)) hn
          push_cast at q25
          change 2 * ((a / 2 ^ (i + 1) : ℕ) : ZMod p) = (t : ZMod p) + (-1)
          rw [q81]
          linear_combination q25
  have q160 : P.card ≤ k + 1 := card_image_le.trans_eq (card_range (k + 1))
  have q161 : N.card ≤ P.card := card_image_le
  have q121 : S.card ≤ 2 * (k + 1) + 1 := by
    have hU : (P ∪ N).card ≤ P.card + N.card := card_union_le _ _
    have hi : S.card ≤ (P ∪ N).card + 1 := card_insert_le _ _
    omega
  refine ⟨S, ⟨0, h0⟩, q121, ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨1, h1, -1, q130, ?_, by simp⟩
    intro he
    apply q42 2 (by decide) (by omega)
    change (2 : ZMod p) = 0
    linear_combination he
  rcases mem_union.mp hx with hx | hx
  · exact hP x hx
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, z, hz, q66, q50⟩ := hP u hu
    refine ⟨-y, q111 y hy, -z, q111 z hz, ?_, ?_⟩
    · intro h
      exact q66 (by simpa only [neg_neg] using congrArg Neg.neg h)
    · calc
        2 * -u = -(2 * u) := by ring
        _ = -(y + z) := congrArg Neg.neg q50
        _ = -y + -z := by ring

/-- The halving construction gives the cardinality needed in the Nagy–Pach
counting argument for every odd order at least 512. -/
theorem q12 (p : ℕ) (hp : 512 ≤ p) (q119 : p % 2 = 1) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  obtain ⟨S, q66, q121, q50⟩ := q51 p (by omega) q119
  let k := Nat.log 2 p
  have hk : 9 ≤ k := Nat.le_log_of_pow_le (by decide) hp
  have q140 : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have q156 : Nat.log 2 ((p - 1) / 2) + 1 ≤ k := by
    calc
      _ ≤ Nat.log 2 (p / 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (show (p - 1) / 2 ≤ p / 2 by omega)) 1
      _ = k := by rw [Nat.log_div_base]; omega
  have q95 : S.card ≤ 2 * k + 1 := by omega
  have q163 : S.card ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left q95 2
  exact ⟨S, q66, by have := q58 k hk; omega, q50⟩

end JaegerMidpoints


namespace JaegerMidpoints

/-- Witness q54 for the bounded range. The explicit cases were found
by a search starting with the midpoint triple `{-1,0,1}`. The kernel checks
each full certificate independently. -/
private def q54 : ℕ → List ℕ
  | 67 => [0, 1, 5, 10, 36, 51, 64, 66]
  | 71 => [0, 1, 5, 27, 38, 54, 68, 70]
  | 73 => [0, 1, 5, 31, 52, 62, 70, 72]
  | 83 => [0, 1, 2, 17, 40, 70, 77, 81, 82]
  | 89 => [0, 1, 3, 13, 25, 50, 82, 87, 88]
  | 97 => [0, 1, 3, 13, 28, 55, 90, 95, 96]
  | 101 => [0, 1, 4, 39, 70, 86, 93, 99, 100]
  | 103 => [0, 1, 2, 8, 16, 56, 79, 99, 101, 102]
  | 107 => [0, 1, 2, 6, 26, 53, 93, 103, 105, 106]
  | 109 => [0, 1, 2, 8, 47, 78, 93, 105, 107, 108]
  | 113 => [0, 1, 2, 8, 48, 81, 97, 109, 111, 112]
  | 127 => [0, 1, 2, 4, 16, 64, 95, 119, 123, 125, 126]
  | 131 => [0, 1, 2, 4, 17, 38, 75, 122, 127, 129, 130]
  | 137 => [0, 1, 2, 4, 17, 69, 102, 128, 133, 135, 136]
  | 139 => [0, 1, 2, 4, 17, 69, 104, 130, 135, 137, 138]
  | 149 => [0, 1, 2, 4, 8, 36, 73, 129, 141, 145, 147, 148]
  | 151 => [0, 1, 2, 4, 8, 40, 72, 95, 143, 147, 149, 150]
  | 157 => [0, 1, 2, 4, 7, 37, 74, 134, 149, 153, 155, 156]
  | 163 => [0, 1, 2, 4, 9, 67, 114, 138, 155, 159, 161, 162]
  | 167 => [0, 1, 2, 4, 8, 40, 79, 143, 159, 163, 165, 166]
  | 173 => [0, 1, 2, 4, 8, 17, 83, 124, 157, 165, 169, 171, 172]
  | 179 => [0, 1, 2, 4, 8, 49, 114, 146, 163, 171, 175, 177, 178]
  | 181 => [0, 1, 2, 4, 8, 17, 83, 132, 165, 173, 177, 179, 180]
  | 191 => [0, 1, 2, 4, 8, 32, 64, 127, 175, 183, 187, 189, 190]
  | 193 => [0, 1, 2, 4, 8, 32, 64, 129, 177, 185, 189, 191, 192]
  | 197 => [0, 1, 2, 4, 8, 46, 91, 167, 181, 189, 193, 195, 196]
  | 257 => [0, 1, 2, 4, 8, 16, 32, 128, 193, 225, 241, 249, 253, 255, 256]
  | p =>
    let a := (p + 1) / 4
    let q82 := ((List.range 9).map fun j => a / 2 ^ j).filter (fun x => x > 0)
    0 :: ((p - 1) / 2) :: (q82 ++ q82.map (p - ·))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem q38 :
    ∀ p : Fin 512, 61 < p.val → p.val ≠ 79 → p.val.Prime →
      let S := (q54 p.val).toFinset
      S.Nonempty ∧ S.card ^ 2 < p.val - 1 ∧
        (∀ x : ↥S, x.val < p.val) ∧
        ∀ x : ↥S, ∃ y z : ↥S, y ≠ z ∧
          (2 * x.val) % p.val = (y.val + z.val) % p.val := by
  decide +kernel

theorem q11 {p : ℕ} (hp : p.Prime)
    (q116 : 61 < p) (q146 : p < 512) (q85 : p ≠ 79) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let C := (q54 p).toFinset
  let S := C.image (fun x : ℕ => (x : ZMod p))
  obtain ⟨q66, q65, q75, q50⟩ := q38 ⟨p, q146⟩ q116 q85 hp
  have q121 : S.card ≤ C.card := card_image_le
  refine ⟨S, q66.image _, (Nat.pow_le_pow_left q121 2).trans_lt q65, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, c, q152, q87⟩ := q50 ⟨a, ha⟩
  refine ⟨b.val, mem_image.mpr ⟨b.val, b.2, rfl⟩,
    c.val, mem_image.mpr ⟨c.val, c.2, rfl⟩, ?_, ?_⟩
  · intro q25
    have hm := (ZMod.natCast_eq_natCast_iff b.val c.val p).mp q25
    change b.val % p = c.val % p at hm
    rw [Nat.mod_eq_of_lt (q75 b), Nat.mod_eq_of_lt (q75 c)] at hm
    exact q152 (Subtype.ext hm)
  · have q25 := (ZMod.natCast_eq_natCast_iff (2 * a) (b.val + c.val) p).mpr q87
    push_cast at q25
    exact q25

end JaegerMidpoints



namespace JaegerMidpoints

/-- A small midpoint set inside the nonzero elements for the entire
prime-order range of the Nagy–Pach theorem. -/
theorem q21 {p : ℕ} (hp : p.Prime) (q116 : 61 < p) (q85 : p ≠ 79) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ 0 ∉ S ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hS : ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
    by_cases large : 512 ≤ p
    · exact q12 p large he
    · exact q11 hp q116 (by omega) q85
  obtain ⟨S, q66, q65, q50⟩ := hS
  have q102 : S.card < p := by
    have q164 : S.card ≤ S.card ^ 2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left S.card (Finset.card_pos.mpr q66)
    omega
  have q76 : ∃ t : ZMod p, t ∉ S := by
    by_contra! h
    have q72 : S = univ := by ext x; simp [h x]
    rw [q72, card_univ, ZMod.card] at q102
    exact (lt_irrefl _) q102
  obtain ⟨t, ht⟩ := q76
  let U := S.image fun x => x - t
  have q151 : U.card ≤ S.card := card_image_le
  refine ⟨U, q66.image _, ?_, (Nat.pow_le_pow_left q151 2).trans_lt q65, ?_⟩
  · intro h0
    obtain ⟨x, hx, q87⟩ := mem_image.mp h0
    exact ht ((sub_eq_zero.mp q87) ▸ hx)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, c, hc, q66, q60⟩ := q50 a ha
    refine ⟨b - t, mem_image.mpr ⟨b, hb, rfl⟩,
      c - t, mem_image.mpr ⟨c, hc, rfl⟩, ?_, ?_⟩
    · intro h
      exact q66 (by linear_combination h)
    · linear_combination q60

end JaegerMidpoints




open scoped BigOperators
open Finset

namespace JaegerGroupRing

private noncomputable def q7 {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) : AddChar (Fin n → ZMod p) ℂ where
  toFun v := ZMod.stdAddChar (dotProduct u v)
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' v w := by simp [dotProduct, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

private noncomputable def q31 {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) : AddMonoidAlgebra ℤ (Fin n → ZMod p) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (q7 u).toMonoidHom
    (fun _ _ => Commute.all _ _)

private theorem q45 {p : ℕ} [NeZero p] {n : ℕ}
    (u v : Fin n → ZMod p) (z : ℤ) :
    q31 u (AddMonoidAlgebra.single v z) = (z : ℂ) * q7 u v := by
  simp [q31, AddMonoidAlgebra.liftNCRingHom_single]

private theorem q64 {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) (c : AddMonoidAlgebra ℤ (Fin n → ZMod p)) :
    q31 u c = ∑ v, (c.coeff v : ℂ) * q7 u v := by
  classical
  have q79 : (∑ v, AddMonoidAlgebra.single v (c.coeff v)) = c := by
    ext w
    simp [AddMonoidAlgebra.coeff_single]
  calc
    _ = q31 u (∑ v, AddMonoidAlgebra.single v (c.coeff v)) := by rw [q79]
    _ = _ := by rw [map_sum]; simp only [q45]

private theorem q52 {p : ℕ} [NeZero p] {n : ℕ}
    (u v : Fin n → ZMod p) : q7 u v = q7 v u := by
  change ZMod.stdAddChar (dotProduct u v) = ZMod.stdAddChar (dotProduct v u)
  rw [dotProduct_comm]

private theorem q80 {p : ℕ} [NeZero p] {n : ℕ}
    (v : Fin n → ZMod p) :
    (∑ u, q7 u v) = if v = 0 then (Fintype.card (Fin n → ZMod p) : ℂ) else 0 := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hv'
      exact hv (funext hv')
    have q66 : q7 v ≠ 1 := by
      intro h
      have q108 := congrArg (fun e : AddChar (Fin n → ZMod p) ℂ => e (Pi.single i 1)) h
      have q158 : dotProduct v (Pi.single i 1) = v i := by
        classical
        unfold dotProduct
        rw [← sum_erase_add _ _ (mem_univ i), Pi.single_eq_same, mul_one]
        have hz : (∑ j ∈ univ.erase i, v j * (Pi.single i (1 : ZMod p) : Fin n → ZMod p) j) = 0 := by
          apply sum_eq_zero
          intro j hj
          have q139 := (mem_erase.mp hj).1
          simp [Pi.single_apply, q139, Ne.symm q139]
        rw [hz, zero_add]
      change ZMod.stdAddChar (dotProduct v (Pi.single i 1)) = 1 at q108
      have q155 : ZMod.stdAddChar (v i) = 1 := q158 ▸ q108
      exact hi (ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using q155))
    rw [if_neg hv]
    calc
      _ = ∑ u, q7 v u := sum_congr rfl (fun u _ => q52 u v)
      _ = 0 := AddChar.sum_eq_zero_of_ne_one q66

private theorem q14 {p : ℕ} [NeZero p] {n : ℕ}
    (c : AddMonoidAlgebra ℤ (Fin n → ZMod p)) (h : ∀ u, q31 u c = 0) : c = 0 := by
  classical
  ext t
  have q100 : (Fintype.card (Fin n → ZMod p) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin n → ZMod p) ≠ 0)
  have ht : (c.coeff t : ℂ) * (Fintype.card (Fin n → ZMod p) : ℂ) = 0 := calc
    _ = ∑ v, (c.coeff v : ℂ) * (∑ u, q7 u (v - t)) := by
      simp [q80, sub_eq_zero, mul_ite]
    _ = ∑ u, q31 u c * q7 u (-t) := by
      simp only [q64, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]
    _ = 0 := by simp [h]
  have hz := (mul_eq_zero.mp ht).resolve_right q100
  have hz' : c.coeff t = 0 := by exact_mod_cast hz
  simpa using hz'

/-- If the hyperplanes perpendicular to the q8 q78 the whole space,
the product of their group-ring differences vanishes over the integers. -/
theorem q28 {p : ℕ} [NeZero p] {n : ℕ}
    {ι : Type*} [Fintype ι] (v : ι → Fin n → ZMod p)
    (q78 : ∀ u : Fin n → ZMod p, ∃ i, dotProduct u (v i) = 0) :
    (∏ i, (1 - AddMonoidAlgebra.single (v i) 1 : AddMonoidAlgebra ℤ (Fin n → ZMod p))) = 0 := by
  classical
  apply q14
  intro u
  obtain ⟨i, hi⟩ := q78 u
  rw [map_prod]
  apply prod_eq_zero (mem_univ i)
  rw [map_sub, map_one, q45, Int.cast_one, one_mul]
  change 1 - ZMod.stdAddChar (dotProduct u (v i)) = 0
  rw [hi, AddChar.map_zero_eq_one, sub_self]

/-- The corresponding group-ring product also vanishes in characteristic p. -/
theorem q19 {p : ℕ} [NeZero p] {n : ℕ}
    {ι : Type*} [Fintype ι] (v : ι → Fin n → ZMod p)
    (q78 : ∀ u : Fin n → ZMod p, ∃ i, dotProduct u (v i) = 0) :
    (∏ i, (1 - AddMonoidAlgebra.single (v i) 1 : AddMonoidAlgebra (ZMod p) (Fin n → ZMod p))) = 0 := by
  let f := AddMonoidAlgebra.mapRingHom (Fin n → ZMod p) (Int.castRingHom (ZMod p))
  have h := congrArg f (q28 v q78)
  simpa [f, map_prod, map_sub] using h

end JaegerGroupRing




open scoped BigOperators
open Finset

namespace JaegerGroupSupport

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Fintype G]

/-- Right multiplication by a basis term translates coefficients. -/
theorem q16 (f : AddMonoidAlgebra R G) (b w : G) :
    (f * AddMonoidAlgebra.single b 1).coeff w = f.coeff (w - b) := by
  classical
  have q79 : (∑ v, AddMonoidAlgebra.single v (f.coeff v)) = f := by
    ext v
    simp [AddMonoidAlgebra.coeff_single]
  calc
    _ = ((∑ v, AddMonoidAlgebra.single v (f.coeff v)) *
        AddMonoidAlgebra.single b 1).coeff w :=
      congrArg (fun c : AddMonoidAlgebra R G => (c * AddMonoidAlgebra.single b 1).coeff w)
        q79.symm
    _ = _ := by
      rw [sum_mul]
      simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ← eq_sub_iff_add_eq]

private theorem q23 :
    (1 : AddMonoidAlgebra R G) = AddMonoidAlgebra.single 0 1 :=
  (map_one (AddMonoidAlgebra.singleZeroRingHom : R →+* AddMonoidAlgebra R G)).symm

/-- A nonzero coefficient is the sum of a subset of the indices of the factors. -/
theorem q10 {ι : Type*} (v : ι → G) (s : Finset ι)
    (w : G) (hw : (∏ i ∈ s, (1 - AddMonoidAlgebra.single (v i) 1 :
      AddMonoidAlgebra R G)).coeff w ≠ 0) :
    ∃ t ⊆ s, w = ∑ i ∈ t, v i := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_⟩
    by_contra h
    have q138 : w ≠ 0 := by simpa using h
    apply hw
    rw [prod_empty, q23, AddMonoidAlgebra.coeff_single]
    simp [q138, Ne.symm q138]
  | @insert i s hi ih =>
    let f : AddMonoidAlgebra R G := ∏ j ∈ s, (1 - AddMonoidAlgebra.single (v j) 1)
    rw [prod_insert hi] at hw
    change ((1 - AddMonoidAlgebra.single (v i) 1) * f).coeff w ≠ 0 at hw
    rw [sub_mul, one_mul, mul_comm (AddMonoidAlgebra.single (v i) 1) f,
      AddMonoidAlgebra.coeff_sub] at hw
    change f.coeff w - (f * AddMonoidAlgebra.single (v i) 1).coeff w ≠ 0 at hw
    rw [q16] at hw
    by_cases hn : f.coeff w = 0
    · have hn' : f.coeff (w - v i) ≠ 0 := by
        intro h
        exact hw (by rw [hn, h, sub_self])
      obtain ⟨t, ht, q60⟩ := ih (w - v i) hn'
      refine ⟨insert i t, insert_subset_insert i ht, ?_⟩
      rw [sum_insert (fun q143 => hi (ht q143)), ← q60]
      abel
    · obtain ⟨t, ht, q60⟩ := ih w hn
      exact ⟨t, ht.trans (subset_insert i s), q60⟩

/-- A vanishing product with a binomial factor makes its other factor invariant
under translation by the binomial's exponent. -/
theorem q5 (f : AddMonoidAlgebra R G) (b : G)
    (h : f * (1 - AddMonoidAlgebra.single b 1) = 0) (w : G) :
    f.coeff w = f.coeff (w - b) := by
  have hw := congrArg (fun c : AddMonoidAlgebra R G => c.coeff w) h
  change (f * (1 - AddMonoidAlgebra.single b 1)).coeff w = 0 at hw
  rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub] at hw
  change f.coeff w - (f * AddMonoidAlgebra.single b 1).coeff w = 0 at hw
  rwa [q16, sub_eq_zero] at hw

theorem q9 (f : AddMonoidAlgebra R G) (b : G)
    (h : f * (1 - AddMonoidAlgebra.single b 1) = 0)
    (hs : ∀ w, f.coeff w ≠ 0 → f.coeff (w - b) = 0) :
    f = 0 := by
  ext w
  by_contra hw
  have q142 : f.coeff w ≠ 0 := by simpa using hw
  exact q142 ((q5 f b h w).trans (hs w q142))

/-- Replacing an exponent by a natural multiple yields a divisible binomial. -/
theorem q41 (v : G) (m : ℕ) :
    (1 - AddMonoidAlgebra.single v 1 : AddMonoidAlgebra R G) ∣
      1 - AddMonoidAlgebra.single (m • v) 1 := by
  have q70 (k : ℕ) :
      (AddMonoidAlgebra.single v 1 : AddMonoidAlgebra R G) ^ k =
        AddMonoidAlgebra.single (k • v) 1 := by
    induction k with
    | zero => simpa using (q23 : (1 : AddMonoidAlgebra R G) = _)
    | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul,
        add_comm]
  simpa only [one_pow, q70] using
    (sub_dvd_pow_sub_pow (1 : AddMonoidAlgebra R G) (AddMonoidAlgebra.single v 1) m)

end JaegerGroupSupport




open scoped BigOperators
open Finset
open JaegerGroupSupport

namespace JaegerRowElimination

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


private noncomputable def q1 (v : (Fin n → ZMod p)) : (AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)) :=
  1 - AddMonoidAlgebra.single v 1

private theorem q20 (v : (Fin n → ZMod p)) (c : ZMod p) :
    q1 v ∣ q1 (c • v) := by
  have hm : c.val • v = c • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hd := q41 (R := ZMod p) v c.val
  simpa only [q1, hm] using hd

private theorem q37 {v : (Fin n → ZMod p)} {c : ZMod p} (hc : c ≠ 0) :
    q1 (c • v) ∣ q1 v := by
  have hd := q20 (c • v) c⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hd

private noncomputable def q30 (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (c : Fin n ⊕ Fin n) : (Fin n → ZMod p) :=
  Sum.elim (fun i => e (Pi.single i 1)) (fun i => a (Pi.single i 1)) c

private noncomputable def q24 (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (q3 q4 : (Fin n → ZMod p)) (c : Fin n ⊕ Fin n) : (Fin n → ZMod p) :=
  Sum.elim (fun i => e (Pi.single i (q3 i))) (fun i => a (Pi.single i (q4 i))) c

private noncomputable def q77 (q3 q4 : (Fin n → ZMod p)) : Fin n ⊕ Fin n → ZMod p :=
  Sum.elim q3 q4

private theorem q35 (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (q3 q4 : (Fin n → ZMod p)) (c : Fin n ⊕ Fin n) :
    q24 e a q3 q4 c = q77 q3 q4 c • q30 e a c := by
  classical
  have hs (i : Fin n) (r : ZMod p) :
      (Pi.single i r : (Fin n → ZMod p)) = r • (Pi.single i 1 : (Fin n → ZMod p)) := by
    funext j
    by_cases q86 : i = j
    · subst j
      simp
    · simp [Pi.single_apply, q86, Ne.symm q86]
  cases c with
  | inl i =>
    change e (Pi.single i (q3 i)) = q3 i • e (Pi.single i 1)
    rw [← e.map_smul, ← hs i (q3 i)]
  | inr i =>
    change a (Pi.single i (q4 i)) = q4 i • a (Pi.single i 1)
    rw [← a.map_smul, ← hs i (q4 i)]

private noncomputable def q43 (q3 : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) : (Fin n → ZMod p) :=
  fun i => if Sum.inl i ∈ t then q3 i else 0

private noncomputable def q44 (q4 : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) : (Fin n → ZMod p) :=
  fun i => if Sum.inr i ∈ t then q4 i else 0

private theorem q49 (q3 : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) :
    (∑ i : Fin n, if Sum.inl i ∈ t then Pi.single i (q3 i) else (0 : (Fin n → ZMod p))) =
      q43 q3 t := by
  classical
  funext j
  simp only [Finset.sum_apply, q43]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hz : (∑ i ∈ univ.erase j,
      ((if Sum.inl i ∈ t then Pi.single i (q3 i) else (0 : (Fin n → ZMod p))) j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have q86 := (mem_erase.mp hi).1
    split <;> simp [Pi.single_apply, q86, Ne.symm q86]
  rw [hz, zero_add]
  split <;> simp

private theorem q48 (q4 : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) :
    (∑ i : Fin n, if Sum.inr i ∈ t then Pi.single i (q4 i) else (0 : (Fin n → ZMod p))) =
      q44 q4 t := by
  classical
  funext j
  simp only [Finset.sum_apply, q44]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hz : (∑ i ∈ univ.erase j,
      ((if Sum.inr i ∈ t then Pi.single i (q4 i) else (0 : (Fin n → ZMod p))) j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have q86 := (mem_erase.mp hi).1
    split <;> simp [Pi.single_apply, q86, Ne.symm q86]
  rw [hz, zero_add]
  split <;> simp

private theorem q71 (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (q3 q4 : (Fin n → ZMod p))
    (t : Finset (Fin n ⊕ Fin n)) :
    (∑ c ∈ t, q24 e a q3 q4 c) = e (q43 q3 t) + a (q44 q4 t) := by
  classical
  have q92 : univ.filter (fun c => c ∈ t) = t := by ext c; simp
  calc
    _ = ∑ c, if c ∈ t then q24 e a q3 q4 c else 0 := by rw [← sum_filter, q92]
    _ = e (q43 q3 t) + a (q44 q4 t) := by
      rw [Fintype.sum_sum_type, ← q49, ← q48, map_sum, map_sum]
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp [q24, *]

private theorem q13 {B : Finset (ZMod p)} {x d : ZMod p}
    (hx : x ∈ B) (hp : x + d ∈ B) (hm : x - d ∈ B) (α β : Prop)
    [Decidable α] [Decidable β] :
    x + ((if α then d else 0) - (if β then d else 0)) ∈ B := by
  by_cases ha : α <;> by_cases hb : β
  · simpa [ha, hb] using hx
  · simpa [ha, hb] using hp
  · simpa [ha, hb, sub_eq_add_neg] using hm
  · simpa [ha, hb] using hx

private noncomputable def q6 (a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (B : Fin n → Finset (ZMod p)) (u : (Fin n → ZMod p)) : Finset (Fin n) :=
  univ.filter (fun i => a.symm u i ∈ B i)

/-- Two q84 boxes with midpoint sets allow one factor indexed by the
second basis to be deleted from a vanishing product. -/
theorem q17
    (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (A B : Fin n → Finset (ZMod p))
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ i, (B i).Nonempty)
    (mA : ∀ i x, x ∈ A i → ∃ d ≠ 0, x + d ∈ A i ∧ x - d ∈ A i)
    (mB : ∀ i x, x ∈ B i → ∃ d ≠ 0, x + d ∈ B i ∧ x - d ∈ B i)
    (q84 : ∀ u : (Fin n → ZMod p), (∀ i, e.symm u i ∈ A i) → ∃ j, a.symm u j ∉ B j)
    (q67 : (∏ c, q1 (q30 e a c)) = 0) :
    ∃ j, (∏ c ∈ univ.erase (Sum.inr j), q1 (q30 e a c)) = 0 := by
  classical
  let q115 : Finset (Fin n → ZMod p) := univ.filter (fun u => ∀ i, e.symm u i ∈ A i)
  have q59 : q115.Nonempty := by
    choose x hx using hA
    exact ⟨e x, by simp [q115, hx]⟩
  obtain ⟨u, hu, q129⟩ := exists_max_image q115 (fun u => (q6 a B u).card) q59
  have q135 : ∀ i, e.symm u i ∈ A i := by simpa [q115] using hu
  obtain ⟨j, hj⟩ := q84 u q135
  refine ⟨j, ?_⟩
  choose q3 q96 q90 q93 using fun i => mA i _ (q135 i)
  have q62 (i : Fin n) :
      ∃ d : ZMod p, d ≠ 0 ∧
        (a.symm u i ∈ B i → a.symm u i + d ∈ B i ∧ a.symm u i - d ∈ B i) ∧
        (i = j → a.symm u i + d ∈ B i) := by
    by_cases hi : a.symm u i ∈ B i
    · obtain ⟨d, hd, hp, hm⟩ := mB i _ hi
      exact ⟨d, hd, fun _ => ⟨hp, hm⟩, fun e => (hj (e ▸ hi)).elim⟩
    · obtain ⟨b, hb⟩ := hB i
      refine ⟨b - a.symm u i, sub_ne_zero.mpr (fun h => hi (h ▸ hb)),
        fun h => (hi h).elim, fun _ => ?_⟩
      simpa only [add_sub_cancel] using hb
  choose q4 q98 q57 q89 using q62
  have q91 (c : Fin n ⊕ Fin n) :
      q1 (q30 e a c) ∣ q1 (q24 e a q3 q4 c) := by
    rw [q35]
    exact q20 _ _
  have q74 (c : Fin n ⊕ Fin n) :
      q1 (q24 e a q3 q4 c) ∣ q1 (q30 e a c) := by
    rw [q35]
    exact q37 (by cases c with
      | inl i => exact q96 i
      | inr i => exact q98 i)
  have q72 : (∏ c, q1 (q24 e a q3 q4 c)) = 0 := by
    have hd := Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin n ⊕ Fin n)))
      (fun c => q1 (q30 e a c)) (fun c => q1 (q24 e a q3 q4 c))
      (fun c _ => q91 c)
    rw [q67, zero_dvd_iff] at hd
    exact hd
  let S : Finset (Fin n ⊕ Fin n) := univ.erase (Sum.inr j)
  let q : (AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)) := ∏ c ∈ S, q1 (q24 e a q3 q4 c)
  let b : (Fin n → ZMod p) := a (Pi.single j (q4 j))
  have q145 : q * q1 b = 0 := by
    rw [← prod_erase_mul _ _ (mem_univ (Sum.inr j))] at q72
    exact q72
  have hq : q = 0 := by
    apply q9 q b q145
    intro w hw
    by_contra hw'
    have q68 (x : (Fin n → ZMod p)) (hx : q.coeff x ≠ 0) :
        ∃ t ⊆ S, x = e (q43 q3 t) + a (q44 q4 t) := by
      obtain ⟨t, ht, q60⟩ := q10
        (q24 e a q3 q4) S x hx
      exact ⟨t, ht, q60.trans (q71 e a q3 q4 t)⟩
    obtain ⟨t, ht, q149⟩ := q68 w hw
    obtain ⟨t', q153, q132⟩ := q68 (w - b) hw'
    let u' : (Fin n → ZMod p) := u + (e (q43 q3 t) - e (q43 q3 t'))
    have hu'e : e.symm u' = e.symm u + (q43 q3 t - q43 q3 t') := by simp [u']
    have hu'a : a.symm u' = a.symm u + (q44 q4 t' - q44 q4 t + Pi.single j (q4 j)) := by
      have hr : e (q43 q3 t) - e (q43 q3 t') =
          a (q44 q4 t') - a (q44 q4 t) + b := by
        have q87 := congrArg (fun x : (Fin n → ZMod p) => x + b) q132
        rw [sub_add_cancel, q149] at q87
        calc
          _ = (e (q43 q3 t) + a (q44 q4 t)) - e (q43 q3 t') -
              a (q44 q4 t) := by abel
          _ = _ := by rw [q87]; abel
      simp [u', hr, b]
    have hu'A : ∀ i, e.symm u' i ∈ A i := by
      intro i
      rw [hu'e]
      exact q13 (q135 i) (q90 i) (q93 i) _ _
    have q110 : q6 a B u ⊆ q6 a B u' := by
      intro i hi
      simp only [q6, mem_filter, mem_univ, true_and] at hi ⊢
      have q86 : i ≠ j := fun h => hj (h ▸ hi)
      rw [hu'a]
      have q105 := q13 hi ((q57 i hi).1) ((q57 i hi).2)
        (Sum.inr i ∈ t') (Sum.inr i ∈ t)
      simpa [q44, Pi.single_apply, q86, Ne.symm q86] using q105
    have q114 : j ∈ q6 a B u' := by
      simp only [q6, mem_filter, mem_univ, true_and]
      have q157 : Sum.inr j ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
      have q154 : Sum.inr j ∉ t' := fun h => (mem_erase.mp (q153 h)).1 rfl
      simpa [hu'a, q44, q157, q154] using q89 j rfl
    have q88 : q6 a B u ⊂ q6 a B u' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨q110, ?_⟩
      intro h
      rw [← h] at q114
      exact hj ((mem_filter.mp q114).2)
    have hmax' := q129 u' (by simp [q115, hu'A])
    exact (not_lt_of_ge hmax') (card_lt_card q88)
  have hd := Finset.prod_dvd_prod_of_dvd (s := S)
    (fun c => q1 (q24 e a q3 q4 c)) (fun c => q1 (q30 e a c))
    (fun c _ => q74 c)
  change q ∣ (∏ c ∈ S, q1 (q30 e a c)) at hd
  rwa [hq, zero_dvd_iff] at hd

end JaegerRowElimination




open scoped BigOperators
open Finset
open JaegerGroupSupport

namespace JaegerGroupProjection

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


/-- Dropping one standard coordinate. -/
def q2 (i : Fin (n + 1)) : (Fin (n + 1) → ZMod p) →+ (Fin n → ZMod p) where
  toFun x j := x (i.succAbove j)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem q22 (i : Fin (n + 1)) (t : ZMod p) (x : (Fin n → ZMod p)) :
    q2 i (i.insertNth t x) = x := by
  funext j
  simp [q2]

private def q63 (i : Fin (n + 1)) : ZMod p × (Fin n → ZMod p) ≃ (Fin (n + 1) → ZMod p) where
  toFun x := i.insertNth x.1 x.2
  invFun x := (x i, q2 i x)
  left_inv x := by ext <;> simp [q2]
  right_inv x := by
    change i.insertNth (x i) (i.removeNth x) = x
    rw [Fin.insertNth_removeNth, Function.update_eq_self]

private theorem q34 (f : (AddMonoidAlgebra (ZMod p) (Fin (n + 1) → ZMod p))) (i : Fin (n + 1))
    (h : f * (1 - AddMonoidAlgebra.single (Pi.single i 1 : (Fin (n + 1) → ZMod p)) 1) = 0)
    (t : ZMod p) (x : (Fin n → ZMod p)) : f.coeff (i.insertNth t x) = f.coeff (i.insertNth 0 x) := by
  classical
  let b : (Fin (n + 1) → ZMod p) := Pi.single i 1
  have q120 (v : (Fin (n + 1) → ZMod p)) : f.coeff v = f.coeff (v - b) :=
    q5 f b h v
  have q83 (k : ℕ) (v : (Fin (n + 1) → ZMod p)) : f.coeff v = f.coeff (v - k • b) := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      calc
        _ = f.coeff (v - b) := q120 v
        _ = f.coeff (v - b - k • b) := ih (v - b)
        _ = _ := by rw [succ_nsmul]; abel
  have q125 : t.val • b = t • b := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have he : i.insertNth t x - t • b = i.insertNth 0 x := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [b]
    · simp [b, Pi.single_apply, Fin.succAbove_ne]
  simpa only [q125, he] using q83 t.val (i.insertNth t x)

/-- If multiplication by a standard-coordinate binomial kills an element,
its projection to the remaining coordinates is zero in characteristic p. -/
theorem q18 (f : (AddMonoidAlgebra (ZMod p) (Fin (n + 1) → ZMod p))) (i : Fin (n + 1))
    (h : f * (1 - AddMonoidAlgebra.single (Pi.single i 1 : (Fin (n + 1) → ZMod p)) 1) = 0) :
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) (q2 (p := p) i) f = 0 := by
  classical
  let q36 := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (q2 (p := p) i)
  have q79 : (∑ w, AddMonoidAlgebra.single w (f.coeff w)) = f := by
    ext w
    simp [AddMonoidAlgebra.coeff_single]
  have q60 :
      (∑ w, q36 (AddMonoidAlgebra.single w (f.coeff w))) =
        ∑ z : ZMod p × (Fin n → ZMod p), q36 (AddMonoidAlgebra.single
          (i.insertNth z.1 z.2) (f.coeff (i.insertNth z.1 z.2))) := by
    exact ((q63 i).sum_comp (fun w => q36 (AddMonoidAlgebra.single w (f.coeff w)))).symm
  change q36 f = 0
  rw [← q79, map_sum, q60, Fintype.sum_prod_type]
  simp only [q34 f i h]
  have q109 (t : ZMod p) (x : (Fin n → ZMod p)) :
      q36 (AddMonoidAlgebra.single (i.insertNth t x) (f.coeff (i.insertNth 0 x))) =
        AddMonoidAlgebra.single x (f.coeff (i.insertNth 0 x)) := by
    simp [q36, q22]
  simp only [q109, sum_const, card_univ, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end JaegerGroupProjection




open scoped BigOperators
open Finset
open JaegerDilation JaegerMidpoints JaegerGroupRing JaegerGroupProjection
open JaegerRowElimination

namespace JaegerLargePrime

variable {p : ℕ} [Fact p.Prime]

private noncomputable def q55 {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
  A.transpose.toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ (by simpa using hA))

private theorem q46 {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) (i : Fin n) :
    q55 A hA (Pi.single i 1) = A i := by
  change (A.transpose.toLinearEquiv' _ : Module.End (ZMod p) (Fin n → ZMod p))
    (Pi.single i 1) = A i
  rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

private noncomputable def q8 {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    Fin n ⊕ Fin n → Fin n → ZMod p :=
  Sum.elim (fun i => Pi.single i 1) (fun i => A i)

private theorem q27 {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) (c : Fin n ⊕ Fin n) :
    q30 (LinearEquiv.refl (ZMod p) (Fin n → ZMod p)) (q55 A hA) c = q8 A c := by
  cases c with
  | inl i => rfl
  | inr i => exact q46 A hA i

private theorem q26 (S : Finset (ZMod p))
    (q50 : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z) :
    ∀ x ∈ S, ∃ d ≠ 0, x + d ∈ S ∧ x - d ∈ S := by
  intro x hx
  obtain ⟨y, hy, z, hz, q66, he⟩ := q50 x hx
  refine ⟨y - x, sub_ne_zero.mpr ?_, ?_, ?_⟩
  · intro h
    exact q66 (by linear_combination he + 2 * h)
  · simpa only [add_sub_cancel] using hy
  · rwa [show x - (y - x) = z by linear_combination he]

private theorem q40 {n : ℕ} (hn : 0 < n) (hp : 61 < p) (q85 : p ≠ 79)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det)
    (q67 : (∏ c, q1 (q8 A c)) = 0) :
    ∃ j, (∏ c ∈ univ.erase (Sum.inr j), q1 (q8 A c)) = 0 := by
  classical
  let a := q55 A hA
  let e := LinearEquiv.refl (ZMod p) (Fin n → ZMod p)
  obtain ⟨S, hS, h0, q65, q50⟩ := q21 (Fact.out : p.Prime) hp q85
  have q94 : ((∏ _ : Fin n, S.card) * (∏ _ : Fin n, S.card)) <
      (Fintype.card (ZMod p) - 1) ^ Fintype.card (Fin n) := by
    simp only [prod_const, card_univ, Fintype.card_fin, ZMod.card, ← mul_pow]
    exact Nat.pow_lt_pow_left (by simpa only [pow_two] using q65) (by omega)
  obtain ⟨q39, q99, q127⟩ :=
    q29 (fun _ => S) (fun _ => S) a.symm (fun _ => h0) q94
  let B : Fin n → Finset (ZMod p) := fun i => S.image (fun s => q39 i * s)
  have hB (i : Fin n) : (B i).Nonempty := hS.image _
  have q118 (i : Fin n) (x : ZMod p) (hx : x ∈ B i) :
      ∃ d ≠ 0, x + d ∈ B i ∧ x - d ∈ B i := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨d, hd, q107, q101⟩ := q26 S q50 y hy
    refine ⟨q39 i * d, mul_ne_zero (q99 i) hd, ?_, ?_⟩
    · exact mem_image.mpr ⟨y + d, q107, by rw [mul_add]⟩
    · exact mem_image.mpr ⟨y - d, q101, by rw [mul_sub]⟩
  have q106 (u : Fin n → ZMod p) (hu : ∀ i, e.symm u i ∈ S) :
      ∃ i, a.symm u i ∉ B i := by
    by_contra! hall
    have q131 (i : Fin n) : ∃ s ∈ S, q39 i * s = a.symm u i := mem_image.mp (hall i)
    choose x hx q87 using q131
    exact q127 u x hu hx (funext fun i => (q87 i).symm)
  have hz : (∏ c, q1 (q30 e a c)) = 0 := by
    simpa only [e, a, q27] using q67
  obtain ⟨j, hj⟩ := q17 e a (fun _ => S) B (fun _ => hS) hB
    (fun _ => q26 S q50) q118 q106 hz
  exact ⟨j, by simpa only [e, a, q27] using hj⟩

private def q15 {n : ℕ} (i j : Fin (n + 1)) :
    (Fin n ⊕ Fin n) ↪ (Fin (n + 1) ⊕ Fin (n + 1)) where
  toFun := Sum.map i.succAbove j.succAbove
  inj' := Sum.map_injective.mpr ⟨Fin.succAbove_right_injective, Fin.succAbove_right_injective⟩

private theorem q47 {n : ℕ} (i j : Fin (n + 1)) :
    (univ.map (q15 i j)) = (univ.erase (Sum.inr j)).erase (Sum.inl i) := by
  classical
  ext c
  cases c with
  | inl a =>
    refine Fin.succAboveCases i ?_ (fun k => ?_) a
    · simp [q15, Fin.succAbove_ne]
    · exact iff_of_true (mem_map.mpr ⟨Sum.inl k, mem_univ _, rfl⟩)
        (by simp [Fin.succAbove_ne])
  | inr a =>
    refine Fin.succAboveCases j ?_ (fun k => ?_) a
    · simp [q15, Fin.succAbove_ne]
    · exact iff_of_true (mem_map.mpr ⟨Sum.inr k, mem_univ _, rfl⟩)
        (by simp [Fin.succAbove_ne])

private theorem q32 {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    q2 i (Pi.single (i.succAbove k) (1 : ZMod p)) = Pi.single k 1 := by
  classical
  funext a
  by_cases ha : a = k
  · subst a
    simp [q2]
  · have q66 : i.succAbove a ≠ i.succAbove k :=
      fun h => ha (Fin.succAbove_right_injective h)
    simp [q2, Pi.single_apply, ha, Ne.symm ha, q66, Ne.symm q66]

private theorem q56 {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (i j : Fin (n + 1))
    (h : (∏ c ∈ univ.erase (Sum.inr j), q1 (q8 A c)) = 0) :
    (∏ c, q1 (q8 (A.submatrix j.succAbove i.succAbove) c)) = 0 := by
  classical
  let S : Finset (Fin (n + 1) ⊕ Fin (n + 1)) := univ.erase (Sum.inr j)
  let f := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (q2 (p := p) i)
  have hi : Sum.inl i ∈ S := by simp [S]
  have hz : (∏ c ∈ S.erase (Sum.inl i), q1 (q8 A c)) *
      (1 - AddMonoidAlgebra.single (Pi.single i 1 : Fin (n + 1) → ZMod p) 1) = 0 := by
    change _ * q1 (q8 A (Sum.inl i)) = 0
    rwa [prod_erase_mul _ _ hi]
  have hp := q18 _ i hz
  change f (∏ c ∈ S.erase (Sum.inl i), q1 (q8 A c)) = 0 at hp
  rw [map_prod, show S.erase (Sum.inl i) = univ.map (q15 i j) by
    exact (q47 i j).symm, prod_map] at hp
  have hf (v : Fin (n + 1) → ZMod p) : f (q1 v) = q1 (q2 i v) := by
    simp only [q1, map_sub, map_one]
    simp [f]
  simp only [hf] at hp
  have q124 (c : Fin n ⊕ Fin n) :
      q2 i (q8 A (q15 i j c)) =
        q8 (A.submatrix j.succAbove i.succAbove) c := by
    cases c with
    | inl k => exact q32 i k
    | inr k => rfl
  simpa only [q124] using hp

/-- The group-algebra product of the coordinate and row binomials is nonzero. -/
private theorem q33 (hp : 61 < p) (q85 : p ≠ 79) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det) :
    (∏ c, q1 (q8 A c)) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro q67
    obtain ⟨j, hj⟩ := q40 (Nat.succ_pos _) hp q85 A hA q67
    have q131 : ∃ i : Fin (n + 1), (A.submatrix j.succAbove i.succAbove).det ≠ 0 := by
      by_contra! h
      have hz : A.det = 0 := by rw [Matrix.det_succ_row A j]; simp [h]
      exact hA.ne_zero hz
    obtain ⟨i, hi⟩ := q131
    exact ih _ (isUnit_iff_ne_zero.mpr hi) (q56 A i j hj)

/-- Alon–Jaeger–Tarsi over the large prime fields of Nagy and Pach. -/
theorem q69 (hp : 61 < p) (q85 : p ≠ 79) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det) :
    ∃ x : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) := by
  classical
  by_contra! h
  have q97 (x : Fin n → ZMod p) : ∃ c, dotProduct x (q8 A c) = 0 := by
    by_cases hx : ∀ i, x i ≠ 0
    · obtain ⟨i, hi⟩ := h x hx
      exact ⟨Sum.inr i, by simpa [q8, Matrix.mulVec, dotProduct_comm] using hi⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      refine ⟨Sum.inl i, ?_⟩
      change dotProduct x (Pi.single i 1) = 0
      rw [dotProduct_comm, single_dotProduct, one_mul, not_not.mp hi]
  exact q33 hp q85 n A hA (q19 (q8 A) q97)

end JaegerLargePrime


theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1.H1 := by
  intro p q128 q116 q85 n A hA
  obtain ⟨x, hx, q150⟩ := JaegerLargePrime.q69 q116 q85 A hA
  exact ⟨x, A.mulVec x, hx, q150, rfl⟩
