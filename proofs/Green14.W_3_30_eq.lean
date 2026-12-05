import FormalConjectures.GreensOpenProblems.«14»
import Mathlib.Combinatorics.HalesJewett

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-! Certificate formalization for the bounds of Ahmed, Kullmann and Snevily,
https://arxiv.org/abs/1102.5433, Appendix A.
We insert one blue point at position 1 (one-based), shifting the suffix one place.
The stronger bound is reported by Chowdhury, Codel and Heule (2023).
The finite-existence and certificate bridge below are adapted from Dominic
Dabish’s Apache-2.0 Green14 proofs, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf
of https://github.com/DomTheDeveloper/formal-conjectures. Credit: @Deldor14. -/

open Set
open scoped Classical

namespace Green14

/-- For positive progression lengths, some finite interval forces either a
color-0 progression of length `k` or a color-1 progression of length `r`.

This is deliberately only an existence theorem; its bound is the enormous
Hales--Jewett bound and is not intended for computation. -/
theorem q1 (k r : ℕ) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  let m := max k r
  obtain ⟨ι,instι,hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  let _ : Fintype ι := instι
  let N := Fintype.card ι*(m-1)+1
  let z2 (v : ι → Fin m) : Icc 1 N :=
    ⟨1+∑ i, (v i : ℕ), by
      have z7 : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, (m-1) :=
        Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt
      rw [show (∑ _i : ι, (m-1)) = Fintype.card ι*(m-1) by simp] at z7
      dsimp [N]
      constructor <;> omega⟩
  refine ⟨N, fun z3 => ?_⟩
  obtain ⟨z1,color,mono⟩ := hι (fun v => z3 (z2 v))
  let d : ℕ := ∑ i, if z1.idxFun i=none then 1 else 0
  let b : ℕ := ∑ i, ((z1.idxFun i).map Fin.val).getD 0
  have z10 : 0<d := by
    obtain ⟨i,hi⟩ := z1.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,by simp [hi]⟩
  have z6 (x : Fin m) : ∑ i, (z1 x i : ℕ) = b+(x:ℕ)*d := by
    dsimp only [b,d]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : z1.idxFun i <;> simp [Combinatorics.Line.coe_apply,h]
  have z4 (q : ℕ) (hq : q ≤ m) : ∃ s : Finset (Icc 1 N),
      ({(z : ℕ) | z ∈ s}).IsAPOfLength q ∧ ∀ z ∈ s, z3 z=color := by
    let z5 (i : Fin q) := z2 (z1 (Fin.castLE hq i))
    let z0 (i : Fin q) := 1+b+i.val*d
    have val (i : Fin q) : (z5 i : ℕ)=z0 i := by
      change 1+(∑ j, (z1 (Fin.castLE hq i) j : ℕ))=1+b+i.val*d
      rw [z6]
      simp [Nat.add_assoc]
    have z9 : Function.Injective z0 := by
      intro i j z8
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right z10 (by simpa [z0] using z8))
    let s := Finset.univ.image z5
    have es : ({(z : ℕ) | z ∈ s} : Set ℕ)=Set.range z0 := by
      ext z
      simp [s, ← val, Set.mem_range]
    refine ⟨s,?_,?_⟩
    · rw [es]
      refine ⟨1+b,d,?_,?_⟩
      · rw [ENat.card_coe_set_eq,←Set.image_univ,z9.encard_image]
        simp
      · ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨i.val,by exact_mod_cast i.isLt,by simp [z0]⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [z0]⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact mono (Fin.castLE hq i)
  fin_cases color
  · exact Or.inl (z4 k (le_max_left k r))
  · exact Or.inr (z4 r (le_max_right k r))



/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
private def q2 (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => q2 m d j &&& (m >>> ((j+1)*d))

private theorem q3 {m d a j : ℕ} (h : ∀ i ≤ j, m.testBit (a + i*d)) :
    (q2 m d j).testBit a := by
  induction j with
  | zero => simpa [q2] using h 0 le_rfl
  | succ j ih =>
    simp only [q2, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

private def q4 (N k m : ℕ) : Bool :=
  (List.range ((N-1)/(k-1))).all fun d => q2 m (d+1) (k-1) == 0

/-- If every progression of length `k` in `{0, ..., N-1}` misses the bits of `m`, then no
progression of length `k` in `{1, ..., M}`, `M ≤ N`, has color `c` when color `c` lies inside `m`. -/
theorem q5 {M N k m : ℕ} {f : ℕ → Fin 2} {c : Fin 2} (hMN : M ≤ N) (hk : 2 ≤ k)
    (hc : q4 N k m) (hm : ∀ i < N, f i = c → m.testBit i) :
    ¬ ∃ s : Finset (Icc 1 M), {(x : ℕ) | x ∈ s}.IsAPOfLength k ∧ ∀ x ∈ s, f (x - 1) = c := by
  rintro ⟨s, ⟨a, d, h1, h2⟩, hs⟩
  have mem (i) (hi : i < k) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
    simpa using h2.ge ⟨i, by exact_mod_cast hi, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1
    (by rw [← ENat.card_coe_set_eq, h1]; exact_mod_cast hk)
  rw [h2] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hxy (by simp [h])
  obtain ⟨x, -, e0⟩ := mem 0 (by omega)
  obtain ⟨y, -, el⟩ := mem (k-1) (by omega)
  have := x.2.1
  have := y.2.2
  have := q3 (m := m) (a := a-1) (j := k-1) (d := d) fun i hi => by
    obtain ⟨x, hx, e⟩ := mem i (by omega)
    have := x.2.2
    have := Nat.mul_le_mul_right d hi
    exact hm _ (by omega) (by convert hs x hx using 2; omega)
  have z11 := (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).2
    (show d*(k-1) ≤ N-1 by rw [Nat.mul_comm]; omega)
  have hz := List.all_eq_true.1 hc (d-1) (List.mem_range.2 (by omega))
  simp [Nat.sub_add_cancel hd] at hz
  simp [hz] at this

end Green14

private def q6 : ℕ := 0x10020000002200100061000080000085000000400028008a01200006410100000008100000100202000480160400000020a00300008400004400080080000140065008000010880800000040800000a010100060003020020081010000800400000a014040000008000010000800000
private def f (i : ℕ) : Fin 2 := if q6.testBit i then 0 else 1

open Green14 in
theorem OMA.solution : type_of% @Green14.W_3_30_eq := by
  have : 904 ≤ W 3 30 :=
    le_csInf (q1 3 30) fun M hM => not_lt.1 fun z0 => by
      rcases hM fun x => f (x - 1) with h | h
      · exact q5 (N := 903) (m := q6) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact q5 (N := 903) (m := (2^903-1) ^^^ q6) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega
