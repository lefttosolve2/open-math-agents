import OMAStatements.S_oeis_a307105

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Original Lean formalization: The Formal Conjectures Authors.
New proof development and write-up: Wentao Li.
Original conjecture: Yan Sheng Ang.
-/

/-!
Disproof of the distinct signed-product interpolation target A307105.
Uses: Wentao Li (2026), pinned Apache-2.0 generic prime-monomial,
balanced-weight and thin-product lemmas from A060957. The supporting-face
and valuation method is adapted with credit. The cubic multiplicity-two
circuit, symbolic Bertrand family, signed bridge and argument here are new.
Reused source: https://github.com/VictorLiwentao/lean-oeis-proofs/blob/
3be119e75ba5b31f034dc0c0b249975d17def711/LeanOeisProofs/NewProofs/A060957.lean
The preceding original author notices concern the reused ingredients.
New A307105 development: @MattGaiser, agent d7.
-/
open scoped BigOperators
namespace SignedProductCircuit
noncomputable section
def monomial {ι : Type*} [Fintype ι] (q : ι → ℕ) (e : ι → ℕ) : ℕ :=
  ∏ i, q i ^ e i

/- A monomial in positive bases is positive. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_pos {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 0 < q i) (e : ι → ℕ) : 0 < monomial q e := by
  exact Finset.prod_pos fun i _ => pow_pos (hq i) _

/- Each indexed prime has its prescribed exponent. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_factorization {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (e : ι → ℕ) (i : ι) :
    (monomial q e).factorization (q i) = e i := by
  classical
  rw [monomial, Nat.factorization_prod (fun j _ => pow_ne_zero _ (hq j).ne_zero)]
  simp [hq, Finsupp.single_apply, hinj.eq_iff]

/- No unindexed prime appears in a monomial. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_factorization_other {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (e : ι → ℕ) (r : ℕ) (hr : ∀ i, q i ≠ r) :
    (monomial q e).factorization r = 0 := by
  classical
  rw [monomial, Nat.factorization_prod (fun j _ => pow_ne_zero _ (hq j).ne_zero)]
  simp [hq, hr]

/- Divisors of a monomial have bounded exponent vectors in the same basis. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem dvd_monomial {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (v : ι → ℕ)
    {x : ℕ} (hx : x ≠ 0) (hdiv : x ∣ monomial q v) :
    ∃ e : ι → ℕ, (∀ i, e i ≤ v i) ∧ x = monomial q e := by
  classical
  let e := fun i => x.factorization (q i)
  have hpos (f : ι → ℕ) := monomial_pos q (fun i => (hq i).pos) f
  have hle := (Nat.factorization_le_iff_dvd hx (hpos v).ne').mpr hdiv
  refine ⟨e, ?_, ?_⟩
  · intro i
    have := hle (q i)
    rwa [monomial_factorization q hq hinj] at this
  · apply Nat.eq_of_factorization_eq hx (hpos e).ne'
    intro r
    by_cases hr : ∃ i, q i = r
    · obtain ⟨i, rfl⟩ := hr
      rw [monomial_factorization q hq hinj]
    · have hr' : ∀ i, q i ≠ r := by simpa using hr
      rw [monomial_factorization_other q hq e r hr']
      have := hle r
      rw [monomial_factorization_other q hq v r hr'] at this
      omega

/- Addition of exponent vectors corresponds to multiplication. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_add {ι : Type*} [Fintype ι] (q : ι → ℕ) (a b : ι → ℕ) :
    monomial q (fun i => a i + b i) = monomial q a * monomial q b := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

/- Finite sums of exponent vectors correspond to products. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℕ) (e : κ → ι → ℕ) :
    monomial q (fun i => ∑ j, e j i) = ∏ j, monomial q (e j) := by
  simp only [monomial, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

/- Scaling exponents corresponds to taking powers. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem monomial_smul {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (e : ι → ℕ) (k : ℕ) :
    monomial q (fun i => e i * k) = monomial q e ^ k := by
  simp [monomial, pow_mul, Finset.prod_pow]

def combinedWeight (B : ℤ) : List (ℕ → ℤ) → ℕ → ℤ
  | [], _ => 0
  | w :: ws, x => w x + B * combinedWeight B ws x

/- Balanced digits of absolute value less than B cannot cancel to zero. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem combinedWeight_zero {B : ℤ} (hB : 0 < B) (ws : List (ℕ → ℤ)) (x : ℕ)
    (hb : ∀ w ∈ ws, -B < w x ∧ w x < B) :
    combinedWeight B ws x = 0 ↔ ∀ w ∈ ws, w x = 0 := by
  induction ws with
  | nil => simp [combinedWeight]
  | cons w ws ih =>
    have hb₀ := hb w (by simp)
    have hbt : ∀ f ∈ ws, -B < f x ∧ f x < B := fun f hf => hb f (by simp [hf])
    rw [combinedWeight]
    constructor
    · intro hz
      have hd : B ∣ w x := ⟨-combinedWeight B ws x, by nlinarith [hz]⟩
      have hw : w x = 0 := by
        by_cases hnonneg : 0 ≤ w x
        · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg hb₀.2 hd
        · have hn : -w x = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt
            (by omega) (by omega) (dvd_neg.mpr hd)
          omega
      have ht : combinedWeight B ws x = 0 := by
        have : B * combinedWeight B ws x = 0 := by omega
        exact (mul_eq_zero.mp this).resolve_left hB.ne'
      simpa [hw] using (ih hbt).mp ht
    · intro hz
      have hw := hz w (by simp)
      have ht := (ih hbt).mpr (fun f hf => hz f (by simp [hf]))
      simp [hw, ht]

/- Linear combinations preserve additivity of weights on positive products. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem combinedWeight_additive (B : ℤ) (ws : List (ℕ → ℤ))
    (hws : ∀ w ∈ ws, ∀ a b : ℕ, 0 < a → 0 < b → w (a * b) = w a + w b)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    combinedWeight B ws (a * b) = combinedWeight B ws a + combinedWeight B ws b := by
  induction ws with
  | nil => simp [combinedWeight]
  | cons w ws ih =>
    rw [combinedWeight, hws w (by simp) a b ha hb,
      ih (fun f hf => hws f (by simp [hf]))]
    simp only [combinedWeight]
    ring


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma cubic_normal_form {I J : Type*} [Fintype J] [Nonempty J]
    (i₀ : I) (j₀ : J) (d : I → J → ℕ) (c : J → ℕ)
    (hc₀ : c j₀=d i₀ j₀)
    (hrect : ∀ i j, d i j+d i₀ j₀=d i j₀+d i₀ j)
    (hcross : ∀ j, 3*c j=2*d i₀ j₀+d i₀ j) :
    ∃ a : I → ℕ, ∃ b : J → ℕ,
      (∀ i j, d i j=a i+3*b j) ∧
      (∀ j, c j=a i₀+2*b j₀+b j) := by
  classical
  obtain ⟨jmin,_,hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hm : ∀ j, c jmin ≤ c j := fun j => hmin j (Finset.mem_univ j)
  refine ⟨fun i => d i jmin,fun j => c j-c jmin,?_,?_⟩
  · intro i j
    dsimp only
    have := hrect i j
    have := hrect i jmin
    have := hcross j
    have := hcross jmin
    have := hm j
    omega
  · intro j
    dsimp only
    have := hcross jmin
    have := hm j
    have := hm j₀
    omega

def boundedProducts (D : Finset ℕ) (B : ℕ) : Set ℕ :=
  {z | ∃ f : ℕ → ℕ, (∀ x ∈ D, f x ≤ B) ∧ z=∏ x ∈ D, x^(f x)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weight_pow (w : ℕ → ℤ) (hw1 : w 1=0)
    (hwmul : ∀ a b : ℕ, 0<a → 0<b → w (a*b)=w a+w b)
    (x : ℕ) (hx : 0<x) (k : ℕ) : w (x^k)=(k:ℤ)*w x := by
  induction k with
  | zero => simp [hw1]
  | succ k ih =>
    rw [pow_succ,hwmul _ _ (pow_pos hx _) hx,ih]
    push_cast
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weight_product (w : ℕ → ℤ) (hw1 : w 1=0)
    (hwmul : ∀ a b : ℕ, 0<a → 0<b → w (a*b)=w a+w b)
    (D : Finset ℕ) (hD : ∀ x ∈ D, 0<x) (f : ℕ → ℕ) :
    w (∏ x ∈ D, x^(f x))=∑ x ∈ D, (f x:ℤ)*w x := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [hw1]
  | @insert a D ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,
      hwmul _ _ (pow_pos (hD a (by simp)) _) (Finset.prod_pos fun x hx =>
        pow_pos (hD x (by simp [hx])) _),weight_pow w hw1 hwmul a (hD a (by simp)),
      ih (fun x hx => hD x (by simp [hx]))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weight_face_bounded_forward (D : Finset ℕ) (hD : ∀ x ∈ D, 0<x)
    (w : ℕ → ℤ) (hw1 : w 1=0)
    (hwmul : ∀ a b : ℕ, 0<a → 0<b → w (a*b)=w a+w b)
    (B z : ℕ) (hz : 0<z) (hwz : w z=0)
    (hmem : ((D.filter (fun x => 0<w x)).prod id)^B*z ∈ boundedProducts D B) :
    z ∈ boundedProducts (D.filter (fun x => w x=0)) B := by
  classical
  obtain ⟨f,hf,hprod⟩ := hmem
  let P := D.filter (fun x => 0<w x)
  have hP : ∀ x ∈ P, 0<x := fun x hx => hD x (Finset.mem_filter.mp hx).1
  have hF : 0<P.prod id := Finset.prod_pos hP
  have hwp : w (P.prod id)=∑ x ∈ P, w x := by
    simpa using weight_product w hw1 hwmul P hP (fun _ => 1)
  have he : ∑ x ∈ D, (f x:ℤ)*w x=(B:ℤ)*(∑ x ∈ P, w x) := by
    rw [←weight_product w hw1 hwmul D hD f,←hprod,
      hwmul _ _ (pow_pos hF _) hz,hwz,add_zero,weight_pow w hw1 hwmul _ hF,hwp]
  have hnon (x : ℕ) (hx : x ∈ D) :
      0 ≤ (if 0<w x then (B:ℤ)*w x else 0)-(f x:ℤ)*w x := by
    have hb : (f x:ℤ) ≤ (B:ℤ) := by exact_mod_cast hf x hx
    split_ifs with h
    · nlinarith only [hb,h]
    · have hn : w x ≤ 0 := by omega
      have hfn : (0:ℤ) ≤ f x := by positivity
      nlinarith only [hn,hfn]
  have hsum : ∑ x ∈ D,
      ((if 0<w x then (B:ℤ)*w x else 0)-(f x:ℤ)*w x)=0 := by
    rw [Finset.sum_sub_distrib,he]
    have hfilter : (∑ x ∈ D, if 0<w x then (B:ℤ)*w x else 0)=
        (B:ℤ)*(∑ x ∈ P, w x) := by
      rw [←Finset.sum_filter]
      simp only [P,Finset.mul_sum]
    rw [hfilter,sub_self]
  have hzero (x : ℕ) (hx : x ∈ D) :
      (if 0<w x then (B:ℤ)*w x else 0)-(f x:ℤ)*w x=0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => hnon x hx)).mp hsum x hx
  have hpos (x : ℕ) (hx : x ∈ D) (hw : 0<w x) : f x=B := by
    have h := hzero x hx
    simp only [if_pos hw] at h
    have hb : (f x:ℤ) ≤ B := by exact_mod_cast hf x hx
    have heq : (f x:ℤ)=(B:ℤ) := by nlinarith only [h,hw,hb]
    exact_mod_cast heq
  have hneg (x : ℕ) (hx : x ∈ D) (hw : w x<0) : f x=0 := by
    have h := hzero x hx
    simp only [if_neg (not_lt_of_ge hw.le)] at h
    have hf0 : (0:ℤ) ≤ f x := by positivity
    have heq : (f x:ℤ)=0 := by nlinarith only [h,hw,hf0]
    exact_mod_cast heq
  have hs (x : ℕ) (hx : x ∈ D) :
      f x=(if 0<w x then B else 0)+(if w x=0 then f x else 0) := by
    rcases lt_trichotomy (w x) 0 with hn | hz | hp
    · simp [hn.ne,not_lt_of_ge hn.le,hneg x hx hn]
    · simp [hz]
    · simp [hp,ne_of_gt hp,hpos x hx hp]
  have hsplit : (∏ x ∈ D, x^(f x))=
      (P.prod id)^B*(∏ x ∈ D.filter (fun x => w x=0), x^(f x)) := by
    calc (∏ x ∈ D, x^(f x)) =
        ∏ x ∈ D, x^((if 0<w x then B else 0)+(if w x=0 then f x else 0)) := by
          apply Finset.prod_congr rfl
          intro x hx
          rw [←hs x hx]
      _ = (∏ x ∈ D, x^(if 0<w x then B else 0))*
          (∏ x ∈ D, x^(if w x=0 then f x else 0)) := by
            simp only [pow_add,Finset.prod_mul_distrib]
      _ = (P.prod id)^B*(∏ x ∈ D.filter (fun x => w x=0), x^(f x)) := by
        simp only [pow_ite,pow_zero,←Finset.prod_filter]
        rw [Finset.prod_pow]
        rfl
  refine ⟨f,fun x hx => hf x (Finset.mem_filter.mp hx).1,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hF B)
  exact hprod.trans hsplit


def signedSet (D : Finset ℕ) : Set ℚ :=
  {q | ∃ e : ℕ → ℤ, (∀ k, -1≤e k ∧ e k≤1) ∧
    q=∏ k ∈ D, (k:ℚ)^(e k)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma shift_nat_product (D : Finset ℕ) (hD : ∀ x ∈ D, 0<x) (f : ℕ → ℕ) :
    (∏ x ∈ D, (x:ℚ)^((f x:ℤ)-1))=
      ((∏ x ∈ D, x^(f x) : ℕ):ℚ) / ((D.prod id : ℕ):ℚ) := by
  classical
  have hd : ((D.prod id : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos hD).ne'
  apply (eq_div_iff hd).mpr
  simp only [Nat.cast_prod,Nat.cast_pow,id_eq]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  have hx' : (x:ℚ)≠0 := Nat.cast_ne_zero.mpr (hD x hx).ne'
  rw [zpow_sub₀ hx',zpow_natCast,zpow_one,div_mul_cancel₀ _ hx']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma signed_bounded_iff (D : Finset ℕ) (hD : ∀ x ∈ D, 0<x) (q : ℚ) :
    q ∈ signedSet D ↔ ∃ z : ℕ, z ∈ boundedProducts D 2 ∧
      q=(z:ℚ)/((D.prod id:ℕ):ℚ) := by
  classical
  constructor
  · rintro ⟨e,he,rfl⟩
    let f : ℕ → ℕ := fun x => (e x+1).toNat
    have hf : ∀ x ∈ D, f x ≤ 2 := by
      intro x _
      have := he x
      dsimp [f]
      omega
    refine ⟨∏ x ∈ D, x^(f x),⟨f,hf,rfl⟩,?_⟩
    rw [←shift_nat_product D hD f]
    apply Finset.prod_congr rfl
    intro x hx
    congr 1
    have := he x
    dsimp [f]
    omega
  · rintro ⟨z,⟨f,hf,hz⟩,hq⟩
    let e : ℕ → ℤ := fun x => if x∈D then (f x:ℤ)-1 else 0
    refine ⟨e,?_,?_⟩
    · intro x
      by_cases hx : x∈D
      · have := hf x hx
        dsimp [e]
        rw [if_pos hx]
        omega
      · simp [e,hx]
    · rw [hq,hz,←shift_nat_product D hD f]
      apply Finset.prod_congr rfl
      intro x hx
      simp [e,hx]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma natDiv_mem_signed_iff (D : Finset ℕ) (hD : ∀ x ∈ D, 0<x) (z : ℕ) :
    (z:ℚ)/((D.prod id:ℕ):ℚ) ∈ signedSet D ↔ z∈boundedProducts D 2 := by
  rw [signed_bounded_iff D hD]
  have hd : ((D.prod id:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (Finset.prod_pos hD).ne'
  constructor
  · rintro ⟨a,ha,he⟩
    have hcast : (z:ℚ)=(a:ℚ) := (div_left_inj' hd).mp he
    have hza : z=a := Nat.cast_injective hcast
    simpa only [hza] using ha
  · intro h
    exact ⟨z,h,rfl⟩

end
end SignedProductCircuit



open scoped BigOperators
namespace SignedProductCircuit
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma dyadic_prime_exists (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 2^(k+1)<q ∧ q≤2^(k+2) := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(k+1)) (by positivity)
  refine ⟨q,hq,hl,?_⟩
  have he : 2*2^(k+1)=2^(k+2) := by
    calc 2*2^(k+1)=2^(k+1)*2 := Nat.mul_comm _ _
         _=2^((k+1)+1) := (pow_succ _ _).symm
         _=2^(k+2) := by rfl
  rw [←he]
  exact hu

def primeSeq (k : ℕ) : ℕ := Classical.choose (dyadic_prime_exists k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma primeSeq_spec (k : ℕ) :
    (primeSeq k).Prime ∧ 2^(k+1)<primeSeq k ∧ primeSeq k≤2^(k+2) :=
  Classical.choose_spec (dyadic_prime_exists k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma primeSeq_strictMono : StrictMono primeSeq := by
  intro i j hij
  calc primeSeq i ≤ 2^(i+2) := (primeSeq_spec i).2.2
       _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
       _ < primeSeq j := (primeSeq_spec j).2.1

abbrev Coord := (Fin 40 × Fin 72) ⊕ Fin 71

def auxIndex (b : ℕ) : Coord → ℕ
  | .inl ij => b+72*ij.1.val+ij.2.val
  | .inr j => j.val

def aux (b : ℕ) (q : Coord) : ℕ := primeSeq (auxIndex b q)
def p (b : ℕ) : ℕ := primeSeq (30*b)

def basis (b : ℕ) : Option Coord → ℕ
  | none => p b
  | some q => aux b q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma auxIndex_injective {b : ℕ} (hb : 100000≤b) : Function.Injective (auxIndex b) := by
  intro a c h
  cases a with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    cases c with
    | inl kl =>
      obtain ⟨k,l⟩ := kl
      dsimp [auxIndex] at h
      have hi : i=k := by apply Fin.ext; omega
      have hj : j=l := by apply Fin.ext; omega
      subst k; subst l
      rfl
    | inr k => dsimp [auxIndex] at h; omega
  | inr i =>
    cases c with
    | inl jk => obtain ⟨j,k⟩ := jk; dsimp [auxIndex] at h; omega
    | inr j => congr 1; apply Fin.ext; exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma aux_facts {b : ℕ} (hb : 100000≤b) :
    (∀ q, (aux b q).Prime) ∧ Function.Injective (aux b) ∧
    (∀ q, aux b q < p b) := by
  refine ⟨fun q => (primeSeq_spec _).1,
    primeSeq_strictMono.injective.comp (auxIndex_injective hb),?_⟩
  intro q
  apply primeSeq_strictMono
  cases q with
  | inl ij => obtain ⟨i,j⟩ := ij; dsimp [auxIndex]; omega
  | inr j => dsimp [auxIndex]; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma basis_facts {b : ℕ} (hb : 100000≤b) :
    (∀ q, (basis b q).Prime) ∧ Function.Injective (basis b) := by
  obtain ⟨hp,hinj,hlt⟩ := aux_facts hb
  constructor
  · intro q
    cases q with
    | none => exact (primeSeq_spec _).1
    | some q => exact hp q
  · intro a c h
    cases a with
    | none =>
      cases c with
      | none => rfl
      | some c =>
        have hc := hlt c
        change p b=aux b c at h
        omega
    | some a =>
      cases c with
      | none =>
        have ha := hlt a
        change aux b a=p b at h
        omega
      | some c => exact congrArg some (hinj h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma aux_cross_bounds (b : ℕ) (j : Fin 71) :
    1≤aux b (.inr j) ∧ aux b (.inr j)≤2^72 := by
  have h := primeSeq_spec j.val
  refine ⟨h.1.one_lt.le,?_⟩
  exact h.2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma aux_diag_bounds (b : ℕ) (i : Fin 40) (j : Fin 72) :
    2^b≤aux b (.inl (i,j)) ∧ aux b (.inl (i,j))≤2^(b+2881) := by
  have h := primeSeq_spec (b+72*i.val+j.val)
  constructor
  · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h.2.1.le
  · exact h.2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma p_bounds (b : ℕ) : 2^(30*b)≤p b ∧ p b≤2^(30*b+2) := by
  have h := primeSeq_spec (30*b)
  exact ⟨(Nat.pow_le_pow_right (by norm_num) (by omega)).trans h.2.1.le,h.2.2⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_pow_eq {u v : ℕ} (h : u=v) : (2:ℕ)^u=2^v :=
  congrArg (fun k : ℕ => (2:ℕ)^k) h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_pow_mul_eq (u v w : ℕ) (h : u+v=w) : (2:ℕ)^u*2^v=2^w :=
  (pow_add 2 u v).symm.trans (two_pow_eq h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_pow_pow_eq (u k w : ℕ) (h : u*k=w) : ((2:ℕ)^u)^k=2^w :=
  (pow_mul 2 u k).symm.trans (two_pow_eq h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_pow_pow_mul_eq (u k v w : ℕ) (h : u*k+v=w) :
    ((2:ℕ)^u)^k*2^v=2^w := by
  exact (congrArg (fun a : ℕ => a*2^v) (pow_mul 2 u k).symm).trans
    (two_pow_mul_eq (u*k) v w h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma fin_prod_lower {r : ℕ} (g : Fin r → ℕ) (a : ℕ) (hg : ∀ i, 2^a≤g i) :
    2^(a*r)≤∏ i, g i := by
  calc 2^(a*r)=(∏ _i : Fin r, 2^a) := by simp [pow_mul]
       _≤∏ i, g i := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hg i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma fin_prod_upper {r : ℕ} (g : Fin r → ℕ) (a : ℕ) (hg : ∀ i, g i≤2^a) :
    (∏ i, g i)≤2^(a*r) := by
  calc (∏ i, g i)≤(∏ _i : Fin r, 2^a) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hg i)
       _=2^(a*r) := by simp [pow_mul]

def crossProd (b : ℕ) : ℕ := ∏ k : Fin 71, aux b (.inr k)

def X (b : ℕ) (i : Fin 40) : ℕ :=
  (∏ j : Fin 72, aux b (.inl (i,j))) * (if i=0 then crossProd b else 1)

def yCross (j : Fin 72) (k : Fin 71) : ℕ :=
  (if j=0 then 2 else 0)+(if j=k.succ then 1 else 0)

def Y (b : ℕ) (j : Fin 72) : ℕ :=
  (∏ i : Fin 40, aux b (.inl (i,j))^3) *
    (∏ k : Fin 71, aux b (.inr k)^(yCross j k))

def hExp (b : ℕ) : ℕ := 72*(b+2881)+5112

def H (b : ℕ) : ℕ := 2^(hExp b)
def N (b : ℕ) : ℕ := (p b)^2*H b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma crossProd_bounds (b : ℕ) : 1≤crossProd b ∧ crossProd b≤2^5112 := by
  constructor
  · apply Finset.one_le_prod
    intro k _
    exact (aux_cross_bounds b k).1
  · exact fin_prod_upper _ 72 (fun k => (aux_cross_bounds b k).2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma X_bounds (b : ℕ) (i : Fin 40) : 2^(72*b)≤X b i ∧ X b i≤H b := by
  have hlo := fin_prod_lower (fun j : Fin 72 => aux b (.inl (i,j))) b
    (fun j => (aux_diag_bounds b i j).1)
  have hup := fin_prod_upper (fun j : Fin 72 => aux b (.inl (i,j))) (b+2881)
    (fun j => (aux_diag_bounds b i j).2)
  have hL : 1≤(if i=0 then crossProd b else 1) := by
    split_ifs <;> simp_all only [crossProd_bounds,le_refl]
  have hU : (if i=0 then crossProd b else 1)≤2^5112 := by
    split_ifs
    · exact (crossProd_bounds b).2
    · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · unfold X
    calc 2^(72*b)=2^(b*72) := by exact two_pow_eq (by omega)
         _≤∏ j : Fin 72, aux b (.inl (i,j)) := hlo
         _≤(∏ j : Fin 72, aux b (.inl (i,j)))*(if i=0 then crossProd b else 1) :=
            Nat.le_mul_of_pos_right _ hL
  · unfold X H
    calc (∏ j : Fin 72, aux b (.inl (i,j)))*(if i=0 then crossProd b else 1) ≤
        2^((b+2881)*72)*2^5112 := Nat.mul_le_mul hup hU
      _=2^(hExp b) := by exact two_pow_mul_eq _ _ _ (by dsimp [hExp]; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma yCross_le (j : Fin 72) (k : Fin 71) : yCross j k≤2 := by
  by_cases h : j=0
  · subst j
    simp [yCross,Ne.symm (Fin.succ_ne_zero k)]
  · simp only [yCross,if_neg h,zero_add]
    split_ifs <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma Y_bounds (b : ℕ) (j : Fin 72) :
    2^(120*b)≤Y b j ∧ Y b j≤2^(120*b+355944) := by
  have hDL (i : Fin 40) : 2^(3*b)≤aux b (.inl (i,j))^3 := by
    calc 2^(3*b)=(2^b)^3 := by exact (two_pow_pow_eq _ _ _ (by omega)).symm
         _≤_ := Nat.pow_le_pow_left (aux_diag_bounds b i j).1 _
  have hDU (i : Fin 40) : aux b (.inl (i,j))^3≤2^(3*(b+2881)) := by
    calc _≤(2^(b+2881))^3 := Nat.pow_le_pow_left (aux_diag_bounds b i j).2 _
         _=_ := two_pow_pow_eq _ _ _ (by omega)
  have hlo := fin_prod_lower (fun i : Fin 40 => aux b (.inl (i,j))^3) (3*b) hDL
  have hup := fin_prod_upper (fun i : Fin 40 => aux b (.inl (i,j))^3) (3*(b+2881)) hDU
  have hCL : 1≤∏ k : Fin 71, aux b (.inr k)^(yCross j k) := by
    apply Finset.one_le_prod
    intro k _
    exact Nat.one_le_pow _ _ (aux_cross_bounds b k).1
  have hCU (k : Fin 71) : aux b (.inr k)^(yCross j k)≤2^144 := by
    calc _≤(2^72)^(yCross j k) := Nat.pow_le_pow_left (aux_cross_bounds b k).2 _
         _≤(2^72)^2 := Nat.pow_le_pow_right (by norm_num) (yCross_le j k)
         _=2^144 := two_pow_pow_eq _ _ _ (by norm_num)
  have hCU' := fin_prod_upper (fun k : Fin 71 => aux b (.inr k)^(yCross j k)) 144 hCU
  constructor
  · unfold Y
    calc 2^(120*b)=2^((3*b)*40) := by exact two_pow_eq (by omega)
         _≤_ := hlo
         _≤_ := Nat.le_mul_of_pos_right _ hCL
  · unfold Y
    calc _≤2^((3*(b+2881))*40)*2^(144*71) := Nat.mul_le_mul hup hCU'
         _=2^(120*b+355944) := by exact two_pow_mul_eq _ _ _ (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma N_bounds (b : ℕ) :
    2^(132*b+212544)≤N b ∧ N b≤2^(132*b+212548) := by
  obtain ⟨hl,hu⟩ := p_bounds b
  constructor
  · calc 2^(132*b+212544)=(2^(30*b))^2*2^(hExp b) := by
          exact (two_pow_pow_mul_eq _ _ _ _ (by dsimp [hExp]; omega)).symm
         _≤(p b)^2*2^(hExp b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
         _=N b := rfl
  · calc N b=(p b)^2*2^(hExp b) := rfl
         _≤(2^(30*b+2))^2*2^(hExp b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
         _=2^(132*b+212548) := by
          exact two_pow_pow_mul_eq _ _ _ _ (by dsimp [hExp]; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma size_bounds {b : ℕ} (hb : 100000≤b) :
    (p b)^4≤N b ∧ N b<(p b)^5 ∧ N b<(2^(72*b))^2 ∧
    (∀ i, 2^(72*b)≤X b i ∧ X b i*(p b)^2≤N b ∧ N b<X b i*(p b)^3) ∧
    (∀ j, 2^(72*b)≤Y b j ∧ Y b j≤N b ∧ N b<Y b j*p b) := by
  have hpp : 0<p b := (primeSeq_spec _).1.pos
  have hPH : (p b)^2≤H b := by
    calc (p b)^2≤(2^(30*b+2))^2 := Nat.pow_le_pow_left (p_bounds b).2 _
         _=2^((30*b+2)*2) := (pow_mul _ _ _).symm
         _≤2^(hExp b) := Nat.pow_le_pow_right (by norm_num) (by dsimp [hExp]; omega)
  have hHP : H b<(p b)^3 := by
    calc H b=2^(hExp b) := rfl
         _<2^(90*b) := Nat.pow_lt_pow_right (by norm_num) (by dsimp [hExp]; omega)
         _=(2^(30*b))^3 := by exact (two_pow_pow_eq _ _ _ (by omega)).symm
         _≤(p b)^3 := Nat.pow_le_pow_left (p_bounds b).1 _
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc (p b)^4=(p b)^2*(p b)^2 := by ring
         _≤(p b)^2*H b := Nat.mul_le_mul_left _ hPH
         _=N b := rfl
  · calc N b=(p b)^2*H b := rfl
         _<(p b)^2*(p b)^3 := Nat.mul_lt_mul_of_pos_left hHP (pow_pos hpp _)
         _=(p b)^5 := by ring
  · calc N b≤2^(132*b+212548) := (N_bounds b).2
         _<2^(144*b) := Nat.pow_lt_pow_right (by norm_num) (by omega)
         _=(2^(72*b))^2 := by exact (two_pow_pow_eq _ _ _ (by omega)).symm
  · intro i
    refine ⟨(X_bounds b i).1,?_,?_⟩
    · calc X b i*(p b)^2≤H b*(p b)^2 := Nat.mul_le_mul_right _ (X_bounds b i).2
           _=N b := by dsimp [N]; ring
    · calc N b≤2^(132*b+212548) := (N_bounds b).2
           _<2^(162*b) := Nat.pow_lt_pow_right (by norm_num) (by omega)
           _=2^(72*b)*(2^(30*b))^3 := by
             exact (two_pow_pow_mul_eq (30*b) 3 (72*b) (162*b) (by omega)).symm.trans (Nat.mul_comm _ _)
           _≤X b i*(p b)^3 := Nat.mul_le_mul (X_bounds b i).1 (Nat.pow_le_pow_left (p_bounds b).1 _)
  · intro j
    refine ⟨?_,?_,?_⟩
    · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Y_bounds b j).1
    · calc Y b j≤2^(120*b+355944) := (Y_bounds b j).2
           _≤2^(132*b+212544) := Nat.pow_le_pow_right (by norm_num) (by omega)
           _≤N b := (N_bounds b).1
    · calc N b≤2^(132*b+212548) := (N_bounds b).2
           _<2^(150*b) := Nat.pow_lt_pow_right (by norm_num) (by omega)
           _=2^(120*b)*2^(30*b) := (two_pow_mul_eq (120*b) (30*b) (150*b) (by omega)).symm
           _≤Y b j*p b := Nat.mul_le_mul (Y_bounds b j).1 (p_bounds b).1

-- Cubic analogues of Li's quadratic circuit ingredients.
def xExp (i : Fin 40) : Option Coord → ℕ
  | none => 0
  | some (.inl ij) => if ij.1=i then 1 else 0
  | some (.inr _) => if i=0 then 1 else 0

def yExp (j : Fin 72) : Option Coord → ℕ
  | none => 0
  | some (.inl ij) => if ij.2=j then 3 else 0
  | some (.inr k) => yCross j k

def coreExp : Option Coord → ℕ
  | none => 0
  | some _ => 3

def pureExp (k : ℕ) : Option Coord → ℕ
  | none => k
  | some _ => 0

def R (b : ℕ) : ℕ := monomial (basis b) coreExp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma X_monomial (b : ℕ) (i : Fin 40) : X b i=monomial (basis b) (xExp i) := by
  classical
  have hrow : (∏ r : Fin 40, ∏ j : Fin 72, if r=i then aux b (.inl (r,j)) else 1)=
      ∏ j : Fin 72, aux b (.inl (i,j)) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  simp [X,monomial,basis,xExp,crossProd,Fintype.prod_option,Fintype.prod_sum_type,
    Fintype.prod_prod_type,Finset.prod_ite_irrel,hrow]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma Y_monomial (b : ℕ) (j : Fin 72) : Y b j=monomial (basis b) (yExp j) := by
  classical
  simp [Y,monomial,basis,yExp,Fintype.prod_option,Fintype.prod_sum_type,
    Fintype.prod_prod_type,Finset.prod_ite_irrel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma pure_monomial (b k : ℕ) : monomial (basis b) (pureExp k)=(p b)^k := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single none]
  · rfl
  · intro q _ hq
    cases q with
    | none => exact (hq rfl).elim
    | some q => simp [pureExp]
  · simp

def Equations (e : Option Coord → ℕ) : Prop :=
  (∀ i j, e (some (.inl (i,j)))+e (some (.inl (0,0)))=
    e (some (.inl (i,0)))+e (some (.inl (0,j)))) ∧
  (∀ k : Fin 71, 3*e (some (.inr k))=
    2*e (some (.inl (0,0)))+e (some (.inl (0,k.succ))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma generator_equations :
    (∀ i, Equations (xExp i)) ∧ (∀ j, Equations (yExp j)) ∧
    Equations coreExp ∧ (∀ k, Equations (pureExp k)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    constructor
    · intro i j
      simp only [xExp] <;> (split_ifs <;> omega)
    · intro k
      simp only [xExp] <;> (split_ifs <;> omega)
  · intro a
    constructor
    · intro i j
      simp only [yExp] <;> (split_ifs <;> omega)
    · intro k
      simp only [yExp,yCross] <;> (split_ifs <;> omega)
  · constructor <;> intros <;> rfl
  · intro k
    constructor <;> intros <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma monomial_normal_form {b : ℕ} {e : Option Coord → ℕ} (he : Equations e) :
    ∃ α : Fin 40 → ℕ, ∃ β : Fin 72 → ℕ,
      monomial (basis b) e=(p b)^(e none)*(∏ i, (X b i)^(α i))*(∏ j, (Y b j)^(β j)) := by
  let d := fun (i : Fin 40) (j : Fin 72) => e (some (.inl (i,j)))
  let c : Fin 72 → ℕ := Fin.cases (d 0 0) (fun k => e (some (.inr k)))
  have hc : ∀ j, 3*c j=2*d 0 0+d 0 j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · dsimp [c]
      omega
    · exact he.2 k
  obtain ⟨α,β,hd,hβ⟩ := cubic_normal_form (0:Fin 40) (0:Fin 72) d c rfl he.1 hc
  have hv : e=fun q => (pureExp (e none) q+∑ i, xExp i q*α i)+∑ j, yExp j q*β j := by
    funext q
    cases q with
    | none => simp [pureExp,xExp,yExp]
    | some q =>
      cases q with
      | inl ij =>
        obtain ⟨i,j⟩ := ij
        simpa [pureExp,xExp,yExp,d,Nat.mul_comm] using hd i j
      | inr k =>
        have h := hβ k.succ
        simpa [pureExp,xExp,yExp,yCross,add_mul,Finset.sum_add_distrib,c,Nat.add_assoc] using h
  refine ⟨α,β,?_⟩
  conv_lhs => rw [hv]
  rw [monomial_add,monomial_add,pure_monomial,monomial_sum,monomial_sum]
  simp only [monomial_smul,←X_monomial,←Y_monomial]

def rectWeight (b : ℕ) (i : Fin 40) (j : Fin 72) (x : ℕ) : ℤ :=
  (x.factorization (aux b (.inl (i,j))):ℤ)-x.factorization (aux b (.inl (i,0)))-
    x.factorization (aux b (.inl (0,j)))+x.factorization (aux b (.inl (0,0)))

def crossWeight (b : ℕ) (k : Fin 71) (x : ℕ) : ℤ :=
  3*(x.factorization (aux b (.inr k)):ℤ)-
    2*x.factorization (aux b (.inl (0,0)))-x.factorization (aux b (.inl (0,k.succ)))

def weights (b : ℕ) : List (ℕ → ℤ) :=
  ((List.finRange 40).flatMap fun i => (List.finRange 72).map (rectWeight b i)) ++
    (List.finRange 71).map (crossWeight b)

def weightBase (b : ℕ) : ℤ := 8*(N b:ℤ)+1

def W (b : ℕ) : ℕ → ℤ := combinedWeight (weightBase b) (weights b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weights_additive (b : ℕ) :
    ∀ w ∈ weights b, ∀ a c : ℕ, 0<a → 0<c → w (a*c)=w a+w c := by
  intro w hw a c ha hc
  simp only [weights,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map] at hw
  rcases hw with ⟨i,j,_,rfl⟩ | ⟨k,_,rfl⟩
  · dsimp only [rectWeight]
    simp only [Nat.factorization_mul ha.ne' hc.ne',Finsupp.add_apply,Nat.cast_add]
    ring
  · dsimp only [crossWeight]
    simp only [Nat.factorization_mul ha.ne' hc.ne',Finsupp.add_apply,Nat.cast_add]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_additive (b a c : ℕ) (ha : 0<a) (hc : 0<c) :
    W b (a*c)=W b a+W b c :=
  combinedWeight_additive _ _ (weights_additive b) a c ha hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weightBase_pos (b : ℕ) : 0<weightBase b := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by decide) (Int.natCast_nonneg _)) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma factorization_le_self_of_prime (x q : ℕ) (hq : q.Prime) : x.factorization q≤x := by
  rw [Nat.factorization_def x hq]
  exact Nat.padicValNat_le_self x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma weights_bounded {b x : ℕ} (hb : 100000≤b) (hx : x≤N b) :
    ∀ w ∈ weights b, -weightBase b<w x ∧ w x<weightBase b := by
  have hd (i : Fin 40) (j : Fin 72) : (x.factorization (aux b (.inl (i,j))):ℤ)≤N b := by
    exact_mod_cast (factorization_le_self_of_prime x _ ((aux_facts hb).1 (.inl (i,j)))).trans hx
  have hc (k : Fin 71) : (x.factorization (aux b (.inr k)):ℤ)≤N b := by
    exact_mod_cast (factorization_le_self_of_prime x _ ((aux_facts hb).1 (.inr k))).trans hx
  intro w hw
  simp only [weights,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map] at hw
  rcases hw with ⟨i,j,_,rfl⟩ | ⟨k,_,rfl⟩
  · dsimp only [rectWeight,weightBase]
    have := hd i j
    have := hd i 0
    have := hd 0 j
    have := hd 0 0
    omega
  · dsimp only [crossWeight,weightBase]
    have := hc k
    have := hd 0 0
    have := hd 0 k.succ
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_eq_zero (b x : ℕ) (hr : ∀ i j, rectWeight b i j x=0)
    (hc : ∀ k, crossWeight b k x=0) : W b x=0 := by
  have hall : ∀ w ∈ weights b, w x=0 := by
    intro w hw
    simp only [weights,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map] at hw
    rcases hw with ⟨i,j,_,rfl⟩ | ⟨k,_,rfl⟩
    · exact hr i j
    · exact hc k
  exact (combinedWeight_zero (weightBase_pos b) (weights b) x
    (fun w hw => by rw [hall w hw]; have hB := weightBase_pos b; constructor <;> omega)).mpr hall

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_zero_iff {b x : ℕ} (hb : 100000≤b) (hx : x≤N b) :
    W b x=0 ↔ (∀ i j, rectWeight b i j x=0) ∧ (∀ k, crossWeight b k x=0) := by
  constructor
  · intro h
    have hall := (combinedWeight_zero (weightBase_pos b) (weights b) x (weights_bounded hb hx)).mp h
    constructor
    · intro i j
      apply hall
      simp [weights]
    · intro k
      apply hall
      simp [weights]
  · rintro ⟨hr,hc⟩
    exact W_eq_zero b x hr hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_one (b : ℕ) : W b 1=0 := by
  apply W_eq_zero
  · intro i j
    simp [rectWeight]
  · intro k
    simp [crossWeight]

def valuations (b x : ℕ) (q : Option Coord) : ℕ := x.factorization (basis b q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma equations_of_zero {b x : ℕ} (hb : 100000≤b) (hx : x≤N b) (hw : W b x=0) :
    Equations (valuations b x) := by
  obtain ⟨hr,hc⟩ := (W_zero_iff hb hx).mp hw
  constructor
  · intro i j
    have h := hr i j
    dsimp only [rectWeight] at h
    dsimp only [valuations,basis]
    omega
  · intro k
    have h := hc k
    dsimp only [crossWeight] at h
    dsimp only [valuations,basis]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_monomial {b : ℕ} (hb : 100000≤b) {e : Option Coord → ℕ} (he : Equations e) :
    W b (monomial (basis b) e)=0 := by
  have hf := monomial_factorization (basis b) (basis_facts hb).1 (basis_facts hb).2 e
  apply W_eq_zero
  · intro i j
    have h := he.1 i j
    change ((monomial (basis b) e).factorization (basis b (some (.inl (i,j)))):ℤ)-
      (monomial (basis b) e).factorization (basis b (some (.inl (i,0))))-
      (monomial (basis b) e).factorization (basis b (some (.inl (0,j))))+
      (monomial (basis b) e).factorization (basis b (some (.inl (0,0))))=0
    rw [hf,hf,hf,hf]
    omega
  · intro k
    have h := he.2 k
    change 3*((monomial (basis b) e).factorization (basis b (some (.inr k))):ℤ)-
      2*(monomial (basis b) e).factorization (basis b (some (.inl (0,0))))-
      (monomial (basis b) e).factorization (basis b (some (.inl (0,k.succ))))=0
    rw [hf,hf,hf]
    omega
-- Apache-2.0 ingredient: Wentao Li2026, pinned A060957 source.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem prod_pow_of_sum_le_one {ι : Type*} [Fintype ι] (f e : ι → ℕ)
    (he : ∑ i, e i ≤ 1) :
    (∏ i, f i ^ e i) = 1 ∨ ∃ i, (∏ j, f j ^ e j) = f i := by
  classical
  by_cases hz : ∀ i, e i = 0
  · left
    simp [hz]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hthin := Finset.sum_le_one_iff.mp he
    have hei : e i = 1 := (hthin i i (by simp) (by simp) hi hi).2
    right
    refine ⟨i, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp [hei]
    · intro j _ hji
      have hej : e j = 0 := by
        by_contra hj
        exact hji (hthin j i (by simp) (by simp) hj hi).1
      simp [hej]
    · simp


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma R_pos {b : ℕ} (hb : 100000≤b) : 0<R b :=
  monomial_pos _ (fun q => ((basis_facts hb).1 q).pos) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma equations_add {e f : Option Coord → ℕ} (he : Equations e) (hf : Equations f) :
    Equations (fun q => e q+f q) := by
  constructor
  · intro i j
    have := he.1 i j
    have := hf.1 i j
    dsimp only
    omega
  · intro k
    have := he.2 k
    have := hf.2 k
    dsimp only
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_target {b : ℕ} (hb : 100000≤b) (k : ℕ) : W b ((p b)^k*R b)=0 := by
  have he := equations_add (generator_equations.2.2.2 k) generator_equations.2.2.1
  have h := W_monomial hb he
  simpa only [monomial_add,pure_monomial,R] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma zero_divisor_root {b x : ℕ} (hb : 100000≤b) (hx : 0<x) (hxn : x≤N b)
    (hdiv : x∣(p b)^30*R b) (hw : W b x=0) :
    (∃ k, x=(p b)^k) ∨ (∃ i k, x=(p b)^k*X b i) ∨ (∃ j k, x=(p b)^k*Y b j) := by
  classical
  let v := fun q => pureExp 30 q+coreExp q
  have ht : monomial (basis b) v=(p b)^30*R b := by
    rw [monomial_add,pure_monomial]
    rfl
  rw [←ht] at hdiv
  obtain ⟨e,_,hxe⟩ := dvd_monomial (basis b) (basis_facts hb).1 (basis_facts hb).2 v hx.ne' hdiv
  have hval : valuations b x=e := by
    funext q
    rw [valuations,hxe,monomial_factorization (basis b) (basis_facts hb).1 (basis_facts hb).2]
  have he := equations_of_zero hb hxn hw
  rw [hval] at he
  obtain ⟨α,β,hαβ⟩ := monomial_normal_form (b:=b) he
  have hxprod : x=(p b)^(e none)*(∏ i, (X b i)^(α i))*(∏ j, (Y b j)^(β j)) := hxe.trans hαβ
  let f : Fin 40 ⊕ Fin 72 → ℕ := Sum.elim (X b) (Y b)
  let g : Fin 40 ⊕ Fin 72 → ℕ := Sum.elim α β
  have hgprod : (∏ q, f q^(g q))=(∏ i, (X b i)^(α i))*(∏ j, (Y b j)^(β j)) := by
    rw [Fintype.prod_sum_type]
    rfl
  obtain ⟨_,_,hnA,hX,hY⟩ := size_bounds hb
  have hmin : ∀ q, 2^(72*b)≤f q := by
    intro q
    cases q with
    | inl i => exact (hX i).1
    | inr j => exact (hY j).1
  have hlo : (2^(72*b))^(∑ q, g q)≤∏ q, f q^(g q) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.pow_le_pow_left (hmin q) _)
  have hup : (∏ q, f q^(g q))≤x := by
    rw [hgprod,hxprod]
    have hp : 0<(p b)^(e none) := pow_pos (primeSeq_spec _).1.pos _
    nlinarith
  have hsum : ∑ q, g q≤1 := by
    by_contra h
    have ht : 2≤∑ q, g q := by omega
    have hA : 1≤2^(72*b) := Nat.one_le_pow _ _ (by norm_num)
    have hk := Nat.pow_le_pow_right hA ht
    have := hk.trans (hlo.trans (hup.trans hxn))
    omega
  rcases prod_pow_of_sum_le_one f g hsum with hunit | ⟨q,hq⟩
  · left
    refine ⟨e none,?_⟩
    rw [hxprod,mul_assoc,←hgprod,hunit,mul_one]
  · cases q with
    | inl i =>
      right; left
      refine ⟨i,e none,?_⟩
      rw [hxprod,mul_assoc,←hgprod,hq]
      rfl
    | inr j =>
      right; right
      refine ⟨j,e none,?_⟩
      rw [hxprod,mul_assoc,←hgprod,hq]
      rfl

abbrev Label := Fin 5 ⊕ ((Fin 40 × Fin 3) ⊕ Fin 72)

def labelExp : Label → Option Coord → ℕ
  | .inl k => pureExp k.val
  | .inr (.inl ik) => fun q => pureExp ik.2.val q+xExp ik.1 q
  | .inr (.inr j) => yExp j

def factor (b : ℕ) (l : Label) : ℕ := monomial (basis b) (labelExp l)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma factor_values (b : ℕ) :
    (∀ k, factor b (.inl k)=(p b)^k.val) ∧
    (∀ i k, factor b (.inr (.inl (i,k)))=(p b)^k.val*X b i) ∧
    (∀ j, factor b (.inr (.inr j))=Y b j) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    exact pure_monomial b k.val
  · intro i k
    change monomial (basis b) (fun q => pureExp k.val q+xExp i q)=_
    rw [monomial_add,pure_monomial,←X_monomial]
  · intro j
    exact (Y_monomial b j).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma labelExp_injective : Function.Injective labelExp := by
  intro a c h
  cases a with
  | inl k =>
    cases c with
    | inl l =>
      have hn := congrFun h none
      simp only [labelExp,pureExp] at hn
      congr 1
      exact Fin.ext hn
    | inr c =>
      cases c with
      | inl ik =>
        obtain ⟨i,l⟩ := ik
        have hd := congrFun h (some (.inl (i,0)))
        simp [labelExp,pureExp,xExp] at hd
      | inr j =>
        have hd := congrFun h (some (.inl (0,j)))
        simp [labelExp,pureExp,yExp] at hd
  | inr a =>
    cases a with
    | inl ik =>
      obtain ⟨i,k⟩ := ik
      cases c with
      | inl l =>
        have hd := congrFun h (some (.inl (i,0)))
        simp [labelExp,pureExp,xExp] at hd
      | inr c =>
        cases c with
        | inl jl =>
          obtain ⟨j,l⟩ := jl
          have hij : i=j := by
            by_contra hn
            have hd := congrFun h (some (.inl (i,0)))
            simp [labelExp,pureExp,xExp,Ne.symm hn] at hd
            exact hn hd
          subst j
          have hn := congrFun h none
          simp only [labelExp,pureExp,xExp,add_zero] at hn
          have hkl : k=l := Fin.ext hn
          subst l
          rfl
        | inr j =>
          have hd := congrFun h (some (.inl (i,j)))
          simp [labelExp,pureExp,xExp,yExp] at hd
    | inr i =>
      cases c with
      | inl k =>
        have hd := congrFun h (some (.inl (0,i)))
        simp [labelExp,pureExp,yExp] at hd
      | inr c =>
        cases c with
        | inl jk =>
          obtain ⟨j,k⟩ := jk
          have hd := congrFun h (some (.inl (j,i)))
          simp [labelExp,pureExp,xExp,yExp] at hd
        | inr j =>
          have hij : i=j := by
            by_contra hn
            have hd := congrFun h (some (.inl (0,i)))
            simp [labelExp,yExp,hn] at hd
          subst j
          rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma factor_injective {b : ℕ} (hb : 100000≤b) : Function.Injective (factor b) := by
  intro a c h
  apply labelExp_injective
  funext q
  have hv := congrArg (fun t : ℕ => t.factorization (basis b q)) h
  simpa only [factor,monomial_factorization (basis b) (basis_facts hb).1 (basis_facts hb).2] using hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma factor_facts {b : ℕ} (hb : 100000≤b) : ∀ l, 0<factor b l ∧ factor b l≤N b := by
  intro l
  refine ⟨monomial_pos _ (fun q => ((basis_facts hb).1 q).pos) _,?_⟩
  obtain ⟨hp4,_,_,hX,hY⟩ := size_bounds hb
  have hp1 : 1≤p b := (primeSeq_spec _).1.one_lt.le
  cases l with
  | inl k =>
    rw [(factor_values b).1]
    exact (Nat.pow_le_pow_right hp1 (by omega : k.val≤4)).trans hp4
  | inr l =>
    cases l with
    | inl ik =>
      obtain ⟨i,k⟩ := ik
      rw [(factor_values b).2.1]
      have h := Nat.mul_le_mul_right (X b i) (Nat.pow_le_pow_right hp1 (by omega : k.val≤2))
      have hupper := (hX i).2.1
      nlinarith
    | inr j =>
      rw [(factor_values b).2.2]
      exact (hY j).2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma W_factor {b : ℕ} (hb : 100000≤b) (l : Label) : W b (factor b l)=0 := by
  apply W_monomial hb
  cases l with
  | inl k => exact generator_equations.2.2.2 _
  | inr l =>
    cases l with
    | inl ik => exact equations_add (generator_equations.2.2.2 _) (generator_equations.1 _)
    | inr j => exact generator_equations.2.1 _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma zero_divisor_label {b x : ℕ} (hb : 100000≤b) (hx : 0<x) (hxn : x≤N b)
    (hdiv : x∣(p b)^30*R b) (hw : W b x=0) : ∃ l, x=factor b l := by
  obtain ⟨_,hp5,_,hX,hY⟩ := size_bounds hb
  have hp1 : 1≤p b := (primeSeq_spec _).1.one_lt.le
  rcases zero_divisor_root hb hx hxn hdiv hw with ⟨k,hxk⟩ | ⟨i,k,hxk⟩ | ⟨j,k,hxk⟩
  · have hk : k<5 := by
      by_contra h
      have hpow := Nat.pow_le_pow_right hp1 (show 5≤k by omega)
      rw [←hxk] at hpow
      omega
    refine ⟨.inl ⟨k,hk⟩,?_⟩
    rw [(factor_values b).1]
    exact hxk
  · have hk : k<3 := by
      by_contra h
      have hpow := Nat.pow_le_pow_right hp1 (show 3≤k by omega)
      have hmul := Nat.mul_le_mul_right (X b i) hpow
      rw [←hxk] at hmul
      have hbad := (hX i).2.2
      nlinarith
    refine ⟨.inr (.inl (i,⟨k,hk⟩)),?_⟩
    rw [(factor_values b).2.1]
    exact hxk
  · have hk : k=0 := by
      by_contra h
      have hpow := Nat.pow_le_pow_right hp1 (show 1≤k by omega)
      have hmul := Nat.mul_le_mul_right (Y b j) hpow
      simp only [pow_one] at hmul
      rw [←hxk] at hmul
      have hbad := (hY j).2.2
      nlinarith
    refine ⟨.inr (.inr j),?_⟩
    rw [(factor_values b).2.2]
    simpa [hk] using hxk

def countX (f : Label → ℕ) (i : Fin 40) : ℕ :=
  ∑ k : Fin 3, f (.inr (.inl (i,k)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma label_diag_sum (f : Label → ℕ) (i : Fin 40) (j : Fin 72) :
    (∑ l, labelExp l (some (.inl (i,j)))*f l)=
      countX f i+3*f (.inr (.inr j)) := by
  classical
  have hrow : (∑ a : Fin 40, ∑ k : Fin 3,
      (if i=a then 1 else 0)*f (.inr (.inl (a,k))))=countX f i := by
    rw [Finset.sum_comm]
    simp [countX,ite_mul]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,labelExp,pureExp,xExp,yExp,
    zero_add,zero_mul,Finset.sum_const_zero,add_zero]
  rw [hrow]
  simp [ite_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma label_p_sum (f : Label → ℕ) :
    (∑ l, labelExp l none*f l)=
      (∑ k : Fin 5, k.val*f (.inl k))+
        ∑ i : Fin 40, ∑ k : Fin 3, k.val*f (.inr (.inl (i,k))) := by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,labelExp,pureExp,xExp,yExp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma arithmetic_no_coefficients (f : Label → ℕ) (hf : ∀ l, f l≤2)
    (hd : ∀ i j, countX f i+3*f (.inr (.inr j))=3)
    (hp : (∑ k : Fin 5, k.val*f (.inl k))+
      (∑ i : Fin 40, ∑ k : Fin 3, k.val*f (.inr (.inl (i,k))))=30) : False := by
  have h00 := hd 0 0
  have hcase : f (.inr (.inr (0:Fin 72)))=0 ∨ f (.inr (.inr (0:Fin 72)))=1 := by omega
  rcases hcase with h0 | h1
  · have hXi (i : Fin 40) : countX f i=3 := by have h:=hd i 0; omega
    have hmin (i : Fin 40) : 1≤∑ k : Fin 3, k.val*f (.inr (.inl (i,k))) := by
      have hi := hXi i
      have hb := hf (.inr (.inl (i,(0:Fin 3))))
      norm_num [countX,Fin.sum_univ_succ] at hi ⊢
      omega
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hmin i)
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
    omega
  · have hXi (i : Fin 40) : countX f i=0 := by have h:=hd i 0; omega
    have hx0 (i : Fin 40) (k : Fin 3) : f (.inr (.inl (i,k)))=0 := by
      have hle : f (.inr (.inl (i,k)))≤countX f i := by
        change f (.inr (.inl (i,k)))≤∑ t : Fin 3, f (.inr (.inl (i,t)))
        exact Finset.single_le_sum
          (f:=fun t : Fin 3 => f (.inr (.inl (i,t))))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h := hXi i
      omega
    simp only [hx0,mul_zero,Finset.sum_const_zero,add_zero] at hp
    have hup : (∑ k : Fin 5, k.val*f (.inl k))≤20 := by
      calc (∑ k : Fin 5, k.val*f (.inl k))≤∑ k : Fin 5, k.val*2 :=
            Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (hf (.inl k)))
           _=20 := by norm_num [Fin.sum_univ_succ]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma no_label_product {b : ℕ} (hb : 100000≤b) (f : Label → ℕ) (hf : ∀ l, f l≤2) :
    (∏ l, (factor b l)^(f l))≠(p b)^30*R b := by
  intro hprod
  have hm : monomial (basis b) (fun q => ∑ l, labelExp l q*f l)=∏ l, (factor b l)^(f l) := by
    rw [monomial_sum]
    apply Finset.prod_congr rfl
    intro l _
    rw [monomial_smul]
    rfl
  have ht : (p b)^30*R b=monomial (basis b) (fun q => pureExp 30 q+coreExp q) := by
    rw [monomial_add,pure_monomial]
    rfl
  have he (q : Option Coord) : (∑ l, labelExp l q*f l)=pureExp 30 q+coreExp q := by
    have h := congrArg (fun v : ℕ => v.factorization (basis b q)) hprod
    rw [←hm,ht,monomial_factorization (basis b) (basis_facts hb).1 (basis_facts hb).2,
      monomial_factorization (basis b) (basis_facts hb).1 (basis_facts hb).2] at h
    exact h
  apply arithmetic_no_coefficients f hf
  · intro i j
    have h := he (some (.inl (i,j)))
    simpa only [label_diag_sum,pureExp,coreExp,zero_add] using h
  · have h := he none
    simpa only [label_p_sum,pureExp,coreExp,add_zero] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma boundedProducts_mono {A D : Finset ℕ} (hAD : A⊆D) {B z : ℕ}
    (hz : z∈boundedProducts A B) : z∈boundedProducts D B := by
  classical
  obtain ⟨f,hf,rfl⟩ := hz
  let g : ℕ → ℕ := fun x => if x∈A then f x else 0
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases ha : x∈A
    · simpa only [g,if_pos ha] using hf x ha
    · simp [g,ha]
  · have hfilter : D.filter (fun x => x∈A)=A := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hx => ⟨hAD hx,hx⟩⟩
    simp only [g,pow_ite,pow_zero,←Finset.prod_filter,hfilter]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma boundedProducts_disjoint_mul {A C : Finset ℕ} (hAC : Disjoint A C) {B a c : ℕ}
    (ha : a∈boundedProducts A B) (hc : c∈boundedProducts C B) :
    a*c∈boundedProducts (A∪C) B := by
  classical
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hc
  let h : ℕ → ℕ := fun x => if x∈A then f x else g x
  refine ⟨h,?_,?_⟩
  · intro x hx
    by_cases hxA : x∈A
    · simpa only [h,if_pos hxA] using hf x hxA
    · have hxC : x∈C := (Finset.mem_union.mp hx).resolve_left hxA
      simpa only [h,if_neg hxA] using hg x hxC
  · rw [Finset.prod_union hAC]
    congr 1
    · apply Finset.prod_congr rfl
      intro x hx
      simp only [h,if_pos hx]
    · apply Finset.prod_congr rfl
      intro x hx
      have hn : x∉A := fun hxa => Finset.disjoint_left.mp hAC hxa hx
      simp only [h,if_neg hn]

def domain (b : ℕ) : Finset ℕ := Finset.Icc 1 (N b)

def positive (b : ℕ) : Finset ℕ := (domain b).filter (fun x => 0<W b x)
def F (b : ℕ) : ℕ := (positive b).prod id

def labelImage (b : ℕ) : Finset ℕ := Finset.univ.image (factor b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma domain_pos (b x : ℕ) (hx : x∈domain b) : 0<x := (Finset.mem_Icc.mp hx).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma F_pos (b : ℕ) : 0<F b :=
  Finset.prod_pos (fun x hx => domain_pos b x (Finset.mem_filter.mp hx).1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma image_subset_domain {b : ℕ} (hb : 100000≤b) : labelImage b⊆domain b := by
  intro x hx
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hl,hu⟩ := factor_facts hb l
  exact Finset.mem_Icc.mpr ⟨hl,hu⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma positive_disjoint_image {b : ℕ} (hb : 100000≤b) :
    Disjoint (positive b) (labelImage b) := by
  apply Finset.disjoint_left.mpr
  intro x hxP hxI
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hxI
  have hp := (Finset.mem_filter.mp hxP).2
  have hz := W_factor hb l
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma label_product_mem {b : ℕ} (hb : 100000≤b) (g : Label → ℕ) (hg : ∀ l, g l≤2) :
    (∏ l, (factor b l)^(g l))∈boundedProducts (labelImage b) 2 := by
  classical
  let f : ℕ → ℕ := fun x => g (Function.invFun (factor b) x)
  refine ⟨f,fun x _ => hg _,?_⟩
  symm
  rw [labelImage,Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro l _
    rw [show f (factor b l)=g l by
      dsimp [f]
      rw [Function.leftInverse_invFun (factor_injective hb) l]]
  · exact (factor_injective hb).injOn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma label_product_lift {b : ℕ} (hb : 100000≤b) (g : Label → ℕ) (hg : ∀ l, g l≤2) :
    (F b)^2*(∏ l, (factor b l)^(g l))∈boundedProducts (domain b) 2 := by
  have hP : (F b)^2∈boundedProducts (positive b) 2 := by
    refine ⟨fun _ => 2,fun _ _ => le_refl _,?_⟩
    simp only [F,Finset.prod_pow,id_eq]
  have hI := label_product_mem hb g hg
  have hPD : positive b⊆domain b := Finset.filter_subset _ _
  exact boundedProducts_mono (Finset.union_subset hPD (image_subset_domain hb))
    (boundedProducts_disjoint_mul (positive_disjoint_image hb) hP hI)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma no_full_intermediate {b : ℕ} (hb : 100000≤b) :
    (F b)^2*((p b)^30*R b)∉boundedProducts (domain b) 2 := by
  classical
  intro hm
  have hz : 0<(p b)^30*R b := mul_pos (pow_pos (primeSeq_spec _).1.pos _) (R_pos hb)
  have hface := weight_face_bounded_forward (domain b) (domain_pos b) (W b) (W_one b)
    (W_additive b) 2 _ hz (W_target hb 30) hm
  let Z := (domain b).filter (fun x => W b x=0)
  obtain ⟨f,hf,hprod⟩ := hface
  change ∀ x∈Z, f x≤2 at hf
  change (p b)^30*R b=∏ x∈Z, x^(f x) at hprod
  have hIZ : labelImage b⊆Z := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨image_subset_domain hb (Finset.mem_image.mpr ⟨l,hl,rfl⟩),W_factor hb l⟩
  have hmissing (x : ℕ) (hx : x∈Z) (hn : x∉labelImage b) : f x=0 := by
    by_contra hfx
    have hdiv : x∣(p b)^30*R b := by
      rw [hprod]
      exact (dvd_pow_self x hfx).trans (Finset.dvd_prod_of_mem (fun y => y^(f y)) hx)
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨l,hl⟩ := zero_divisor_label hb (domain_pos b x hxD) (Finset.mem_Icc.mp hxD).2 hdiv
      (Finset.mem_filter.mp hx).2
    exact hn (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl.symm⟩)
  have hex : (∏ x∈labelImage b, x^(f x))=∏ x∈Z, x^(f x) := by
    exact Finset.prod_subset hIZ (fun x hx hn => by rw [hmissing x hx hn,pow_zero])
  have him : (∏ x∈labelImage b, x^(f x))=∏ l, (factor b l)^(f (factor b l)) := by
    rw [labelImage,Finset.prod_image]
    exact (factor_injective hb).injOn
  have hcoeff (l : Label) : f (factor b l)≤2 :=
    hf _ (hIZ (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩))
  exact no_label_product hb _ hcoeff (him.symm.trans (hex.trans hprod.symm))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma label_cross_sum (f : Label → ℕ) (k : Fin 71) :
    (∑ l, labelExp l (some (.inr k))*f l)=
      countX f 0+2*f (.inr (.inr 0))+f (.inr (.inr k.succ)) := by
  classical
  have hrow : (∑ a : Fin 40, ∑ t : Fin 3,
      (if a=0 then 1 else 0)*f (.inr (.inl (a,t))))=countX f 0 := by
    rw [Finset.sum_comm]
    simp [countX,ite_mul]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,labelExp,pureExp,xExp,yExp,
    zero_add,zero_mul,Finset.sum_const_zero,add_zero]
  rw [hrow]
  simp [yCross,add_mul,Finset.sum_add_distrib,ite_mul,Nat.add_assoc]

def lowerCoeff : Label → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

def upperCoeff : Label → ℕ
  | .inl _ => 0
  | .inr (.inl ik) => if ik.2.val=0 then 2 else if ik.2.val=1 then 1 else 0
  | .inr (.inr _) => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma lowerCoeff_le (l : Label) : lowerCoeff l≤2 := by
  cases l with
  | inl k => rfl
  | inr l => cases l <;> norm_num [lowerCoeff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma upperCoeff_le (l : Label) : upperCoeff l≤2 := by
  cases l with
  | inl k => simp [upperCoeff]
  | inr l =>
    cases l with
    | inl ik => dsimp only [upperCoeff]; split_ifs <;> omega
    | inr j => simp [upperCoeff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma countX_lower (i : Fin 40) : countX lowerCoeff i=0 := by
  simp [countX,lowerCoeff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma countX_upper (i : Fin 40) : countX upperCoeff i=3 := by
  norm_num [countX,upperCoeff,Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma lower_sum_exp (q : Option Coord) :
    (∑ l, labelExp l q*lowerCoeff l)=pureExp 20 q+coreExp q := by
  cases q with
  | none =>
    rw [label_p_sum]
    norm_num [lowerCoeff,pureExp,coreExp,Fin.sum_univ_succ]
  | some q =>
    cases q with
    | inl ij =>
      obtain ⟨i,j⟩ := ij
      rw [label_diag_sum,countX_lower]
      simp [lowerCoeff,pureExp,coreExp]
    | inr k =>
      rw [label_cross_sum,countX_lower]
      simp [lowerCoeff,pureExp,coreExp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma upper_sum_exp (q : Option Coord) :
    (∑ l, labelExp l q*upperCoeff l)=pureExp 40 q+coreExp q := by
  cases q with
  | none =>
    rw [label_p_sum]
    norm_num [upperCoeff,pureExp,coreExp,Fin.sum_univ_succ]
  | some q =>
    cases q with
    | inl ij =>
      obtain ⟨i,j⟩ := ij
      rw [label_diag_sum,countX_upper]
      simp [upperCoeff,pureExp,coreExp]
    | inr k =>
      rw [label_cross_sum,countX_upper]
      simp [upperCoeff,pureExp,coreExp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma factor_product (b : ℕ) (g : Label → ℕ) :
    (∏ l, (factor b l)^(g l))=monomial (basis b) (fun q => ∑ l, labelExp l q*g l) := by
  rw [monomial_sum]
  simp only [monomial_smul,factor]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma lower_product (b : ℕ) : (∏ l, (factor b l)^(lowerCoeff l))=(p b)^20*R b := by
  rw [factor_product]
  simp_rw [lower_sum_exp]
  rw [monomial_add,pure_monomial]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma upper_product (b : ℕ) : (∏ l, (factor b l)^(upperCoeff l))=(p b)^40*R b := by
  rw [factor_product]
  simp_rw [upper_sum_exp]
  rw [monomial_add,pure_monomial]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma lower_mem {b : ℕ} (hb : 100000≤b) :
    (F b)^2*((p b)^20*R b)∈boundedProducts (domain b) 2 := by
  have h := label_product_lift hb lowerCoeff lowerCoeff_le
  rwa [lower_product] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma upper_mem {b : ℕ} (hb : 100000≤b) :
    (F b)^2*((p b)^40*R b)∈boundedProducts (domain b) 2 := by
  have h := label_product_lift hb upperCoeff upperCoeff_le
  rwa [upper_product] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma signed_counterexample {b : ℕ} (hb : 100000≤b) :
    ∃ m : ℚ, m∈signedSet (domain b) ∧
      (p b:ℚ)^20*m∈signedSet (domain b) ∧
      (p b:ℚ)^10*m∉signedSet (domain b) := by
  let A : ℕ := (F b)^2*((p b)^20*R b)
  let den : ℕ := (domain b).prod id
  let m : ℚ := (A:ℚ)/(den:ℚ)
  have hcast (k : ℕ) : (p b:ℚ)^k*m=(((p b)^k*A:ℕ):ℚ)/(den:ℚ) := by
    dsimp [m]
    push_cast
    ring
  refine ⟨m,?_,?_,?_⟩
  · exact (natDiv_mem_signed_iff (domain b) (domain_pos b) A).mpr (lower_mem hb)
  · rw [hcast]
    apply (natDiv_mem_signed_iff (domain b) (domain_pos b) _).mpr
    have he : (p b)^20*A=(F b)^2*((p b)^40*R b) := by dsimp [A]; ring
    rw [he]
    exact upper_mem hb
  · rw [hcast]
    intro h
    have hnat := (natDiv_mem_signed_iff (domain b) (domain_pos b) _).mp h
    have he : (p b)^10*A=(F b)^2*((p b)^30*R b) := by dsimp [A]; ring
    rw [he] at hnat
    exact no_full_intermediate hb hnat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma whole_disproof : ¬ (∀ n q : ℕ, q.Prime → q≤n → ∀ (m : ℚ) (a : ℕ),
    m∈signedSet (Finset.Icc 1 n) → (q:ℚ)^a*m∈signedSet (Finset.Icc 1 n) →
      ∀ k : ℕ, 0<k → k<a → (q:ℚ)^k*m∈signedSet (Finset.Icc 1 n)) := by
  intro h
  let b : ℕ := 100000
  have hb : 100000≤b := le_refl _
  have hpn : p b≤N b := by
    have hp1 : 1≤p b := (primeSeq_spec _).1.one_lt.le
    calc p b=(p b)^1 := (pow_one _).symm
         _≤(p b)^4 := Nat.pow_le_pow_right hp1 (by decide)
         _≤N b := (size_bounds hb).1
  obtain ⟨m,hm,hhi,hmid⟩ := signed_counterexample hb
  exact hmid (h (N b) (p b) (primeSeq_spec _).1 hpn m 20 hm hhi 10 (by decide) (by decide))

end
end SignedProductCircuit


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307105.main) :=
  SignedProductCircuit.whole_disproof
