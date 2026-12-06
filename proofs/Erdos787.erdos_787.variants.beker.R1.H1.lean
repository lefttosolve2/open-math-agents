import OMAReductions.R_Erdos787_erdos_787_variants_beker_R1
import Mathlib

/-!
# A disjoint-dilate subset with small doubling

This proves the extraction step of Beker’s Erdős–Moser bound. Count pairs with
sum in the forbidden set by their 2-adic valuations. A doubling chain gives an
injective code on each valuation layer. Counting the k-subsets that contain a
forbidden pair then gives a large disjoint-dilate subset. A second pair count
and Cauchy–Schwarz supply additive energy there. Balog–Szemerédi–Gowers and
Plünnecke's inequality give the required doubling estimate.

The quantitative Balog–Szemerédi–Gowers lemmas below come from gdyan2022's
Sanders proof in this repository, commit 7b055793b, Part 3A.
-/


open Finset
open scoped Pointwise

namespace BekerDilate

private lemma val_shift (x : ℤ) (hx : x ≠ 0) (j : ℕ) :
    padicValInt 2 ((2 : ℤ)^j * x) = j + padicValInt 2 x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul (pow_ne_zero _ (by norm_num)) hx]
  have hc : (2 : ℤ)^j = ((2^j : ℕ) : ℤ) := by norm_cast
  rw [hc, padicValInt.of_nat, padicValNat.prime_pow]

private lemma val_sum {x y : ℤ} (hx : x ≠ 0) (_hy : y ≠ 0)
    (h : padicValInt 2 x < padicValInt 2 y) :
    padicValInt 2 (x+y) = padicValInt 2 x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i := padicValInt 2 x
  have high : (2:ℤ)^(i+1) ∣ y := (padicValInt_dvd_iff _ _).mpr (Or.inr h)
  have low : ¬(2:ℤ)^(i+1) ∣ x := fun hd =>
    (Nat.not_succ_le_self i) ((padicValInt_dvd_iff _ _).mp hd |>.resolve_left hx)
  have fails : ¬(2:ℤ)^(i+1) ∣ x+y := fun hh => low (by simpa using dvd_sub hh high)
  have sum_nz : x+y ≠ 0 := by rintro z; apply fails; simp [z]
  have both : (2:ℤ)^i ∣ x+y :=
    dvd_add (padicValInt_dvd x) ((pow_dvd_pow 2 (Nat.le_succ i)).trans high)
  have lower := (padicValInt_dvd_iff _ _).mp both |>.resolve_left sum_nz
  have upper : ¬i+1 ≤ padicValInt 2 (x+y) := fun hh => fails ((padicValInt_dvd_iff _ _).mpr (Or.inr hh))
  exact Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge upper)) lower

/-- Within each valuation layer, following doubles to the last point of a chain
embeds that layer in the boundary of X. -/
private lemma endpoint_map {A X : Finset ℤ} (hAX : A ⊆ X) (hzero : 0 ∉ A) :
    ∃ f : ℤ → ℤ, (∀ a ∈ A, f a ∈ X ∧ 2*f a ∉ X) ∧
      ∀ x ∈ A, ∀ y ∈ A, padicValInt 2 x = padicValInt 2 y → f x = f y → x = y := by
  classical
  have ends (x : ℤ) (hx : x ∈ A) : ∃ j : ℕ, (2:ℤ)^j*x ∈ X ∧ 2*((2:ℤ)^j*x) ∉ X := by
    have hn : x ≠ 0 := by rintro rfl; exact hzero hx
    by_contra! cont
    have allj (j : ℕ) : (2:ℤ)^j*x ∈ X := by
      induction j with
      | zero => simpa using hAX hx
      | succ j ih => simpa only [pow_succ',mul_assoc] using cont j ih
    let M := X.sup (padicValInt 2)
    have impossible : padicValInt 2 ((2:ℤ)^(M+1)*x) ≤ M := le_sup (f := padicValInt 2) (allj (M+1))
    rw [val_shift _ hn] at impossible
    omega
  let t (x : ℤ) := if h : x ∈ A then (ends x h).choose else 0
  let f (x : ℤ) := (2:ℤ)^(t x)*x
  refine ⟨f,?_,?_⟩
  · intro x hx
    simpa only [f,t,dif_pos hx] using (ends x hx).choose_spec
  · intro x hx y hy heq h
    have nx : x ≠ 0 := by rintro rfl; exact hzero hx
    have ny : y ≠ 0 := by rintro rfl; exact hzero hy
    change (2:ℤ)^(t x)*x = (2:ℤ)^(t y)*y at h
    have v := congrArg (padicValInt 2) h
    rw [val_shift x nx, val_shift y ny, heq] at v
    have j : t x = t y := by omega
    rw [j] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

/-- Quantitative form of the disjoint-dilate estimate. Zero is omitted from A
because its iterated doubles never leave a set that contains it. -/
theorem restricted_pairs_le_boundary {A X : Finset ℤ} (Y : Finset ℤ) (hAX : A ⊆ X) (hzero : 0 ∉ A) :
    ((A ×ˢ A).filter (fun p => p.1+p.2 ∈ Y)).card ≤ (A.card + 2*Y.card) * (X.filter (fun x => 2*x ∉ X)).card := by
  classical
  obtain ⟨f,hf,hi⟩ := endpoint_map hAX hzero
  let V := padicValInt 2
  let tag (p : ℤ × ℤ) : ℤ ⊕ (ℤ ⊕ ℤ) :=
    if V p.1 = V p.2 then .inl p.1 else if V p.1 < V p.2 then .inr (.inl (p.1+p.2)) else .inr (.inr (p.1+p.2))
  let key (p : ℤ × ℤ) := if V p.1 < V p.2 then f p.1 else f p.2
  let C := (A.disjSum (Y.disjSum Y)) ×ˢ (X.filter fun x => 2*x ∉ X)
  have image_ok (p : ℤ × ℤ) (hp : p ∈ (A ×ˢ A).filter (fun p => p.1+p.2 ∈ Y)) : (tag p,key p) ∈ C := by
    obtain ⟨hp,hsum⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨?_,?_⟩
    · change tag p ∈ A.disjSum (Y.disjSum Y)
      by_cases e : V p.1 = V p.2
      · simpa [tag,e] using ha
      · by_cases l : V p.1 < V p.2 <;> simpa [tag,e,l] using hsum
    · unfold key
      split
      · exact mem_filter.mpr (hf _ ha)
      · exact mem_filter.mpr (hf _ hb)
  have inj : Set.InjOn (fun p : ℤ × ℤ => (tag p,key p)) (↑((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1+p.2 ∈ Y))) := by
    intro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hcd).1
    have nz {z : ℤ} (hz : z ∈ A) : z ≠ 0 := by rintro rfl; exact hzero hz
    obtain ⟨ht,hk⟩ := Prod.mk.inj eq
    dsimp only [tag,key] at ht hk
    by_cases e : V a = V b
    · by_cases e' : V c = V d
      · simp only [e, e', if_true, lt_irrefl, if_false, Sum.inl.injEq] at ht hk
        have hbd := hi b hb d hd (by change V b = V d; rw [← e,ht,e']) hk
        exact Prod.ext ht hbd
      · simp [e,e'] at ht
        split at ht <;> contradiction
    · by_cases e' : V c = V d
      · simp [e,e'] at ht
        split at ht <;> contradiction
      · by_cases l : V a < V b <;> by_cases l' : V c < V d <;>
          simp only [e,e',l,l',if_true,if_false,Sum.inr.injEq,Sum.inl.injEq, reduceCtorEq] at ht hk
        · have vs : V a = V c := (val_sum (nz ha) (nz hb) l).symm.trans (ht ▸ val_sum (nz hc) (nz hd) l')
          have ac := hi a ha c hc vs hk
          exact Prod.ext ac (by omega)
        · have lb : V b < V a := by omega
          have ld : V d < V c := by omega
          have vs : V b = V d := calc
            _ = V (b+a) := (val_sum (nz hb) (nz ha) lb).symm
            _ = V (d+c) := by congr 1; omega
            _ = _ := val_sum (nz hd) (nz hc) ld
          have bd := hi b hb d hd vs hk
          exact Prod.ext (by omega) bd
  have count := Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (tag p,key p)) image_ok inj
  simpa [C,card_product,card_disjSum,pow_two,two_mul, Nat.add_assoc] using count

end BekerDilate


open Finset
namespace BekerDilate
/-- Double count k-subsets covered by a forbidden unordered pair. The bound uses
ordered pairs, and remains valid when diagonal pairs are included in P. -/
theorem pair_density {A Y : Finset ℤ} {k : ℕ} (hk : 2 ≤ k) (hn : k ≤ A.card)
    (hit : ∀ S ⊆ A, S.card = k → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a+b ∈ Y) :
    A.card^2 ≤ 4 * k^2 * ((A ×ˢ A).filter (fun p => p.1+p.2 ∈ Y)).card := by
  classical
  let P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1+p.2 ∈ Y)
  let F (p : ℤ × ℤ) := (A.powersetCard k).filter ({p.1,p.2} ⊆ ·)
  have cover : A.powersetCard k ⊆ P.biUnion F := by
    intro S hS
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
    obtain ⟨a,ha,b,hb,ne,h⟩ := hit S sub card
    apply mem_biUnion.mpr
    refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨sub ha,sub hb⟩,ne,h⟩,?_⟩
    exact mem_filter.mpr ⟨hS,insert_subset ha (singleton_subset_iff.mpr hb)⟩
  have bound (p : ℤ × ℤ) (hp : p ∈ P) : (F p).card ≤ (A.card-2).choose (k-2) := by
    obtain ⟨hm,ne,_⟩ := mem_filter.mp hp
    have card : ({p.1,p.2} : Finset ℤ).card = 2 := by simp [ne]
    have sub : ({p.1,p.2} : Finset ℤ) ⊆ A := insert_subset (mem_product.mp hm).1 (singleton_subset_iff.mpr (mem_product.mp hm).2)
    dsimp only [F]
    rw [card_filter_powersetCard_subset _ _ k sub (by omega),card]
  have hh := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ bound)
  rw [card_powersetCard] at hh
  have comb : A.card.choose 2 ≤ P.card*k.choose 2 := by
    apply Nat.le_of_mul_le_mul_right (c := (A.card-2).choose (k-2))
    · rw [← Nat.choose_mul (n:=A.card) hk]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (k.choose 2) hh
    · exact Nat.choose_pos (by omega)
  have half (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
    simpa using Nat.choose_succ_right_eq n 1
  have powb : A.card^2 ≤ 4 * A.card.choose 2 := by
    have h' := half A.card
    have hs : A.card-1+1 = A.card := by omega
    nlinarith [show 1 ≤ A.card-1 by omega, Nat.mul_le_mul_left A.card (show 1 ≤ A.card-1 by omega),
      congrArg (A.card * ·) hs]
  have pk : k.choose 2 ≤ k^2 := by
    have := half k
    nlinarith [Nat.mul_le_mul_left k (show k-1 ≤ k by omega)]
  have psub : P ⊆ (A ×ˢ A).filter (fun p => p.1+p.2 ∈ Y) := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  calc A.card^2 ≤ _ := powb
       _ ≤ 4 * (P.card * k.choose 2) := Nat.mul_le_mul_left 4 comb
       _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul (card_le_card psub) pk)
end BekerDilate

namespace BekerDilate
open Finset Filter
open scoped Pointwise Combinatorics.Additive
/-
The next three lemmas are reused from gdyan2022's checked proof of the Sanders
variant in this repository (commit 7b055793b, Part 3A). They supply the explicit
Balog–Szemerédi–Gowers constants used in the energy argument below.
-/


private lemma addEnergy_eq_sum_sq_rep (A : Finset ℤ) :
    E[A] = ∑ s ∈ A + A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 := by
  classical
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have h1 : E[A] = (Finset.sigma (A + A) (fun s => rep s ×ˢ rep s)).card := by
    refine Finset.card_bij
      (fun q _ => ⟨q.1.1 + q.2.1, ((q.1.1, q.2.1), (q.1.2, q.2.2))⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqP, hqEq⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp h1
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp h2
      refine Finset.mem_sigma.mpr ⟨Finset.add_mem_add ha1 hb1, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, hqEq.symm⟩
    · intro q₁ _ q₂ _ h
      have hfst : ((q₁.1.1, q₁.2.1), (q₁.1.2, q₁.2.2)) = ((q₂.1.1, q₂.2.1), (q₂.1.2, q₂.2.2)) := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.1.1) hfst
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.1.2) hfst
      have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.1) hfst
      have h22 : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.2) hfst
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    · rintro ⟨s, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩ hm
      obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1A, heq1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2A, heq2⟩ := Finset.mem_filter.mp hp2
      obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hp1A
      obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hp2A
      refine ⟨((a1, a2), (b1, b2)), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, Finset.mem_product.mpr ⟨hb1, hb2⟩⟩,
          heq1.trans heq2.symm⟩
      · exact Sigma.ext heq1 (heq_of_eq rfl)
  rw [h1, Finset.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_product, sq]

private lemma bsg_paths_diff_bound {A Spop NL0 : Finset ℤ} {δ γ : ℝ}
    (hA : A.Nonempty) (hδ : 0 < δ) (hγ : 0 < γ)
    (hNL0_ge : (δ / 2) * (A.card : ℝ) ≤ (NL0.card : ℝ))
    (hY0_le : ∑ a ∈ NL0,
      ((NL0.filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2) :
    ∃ A' ⊆ NL0, A'.Nonempty ∧
      (δ / 4) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (A.card : ℝ) ^ 3) ≤ (Spop.card : ℝ) ^ 4 := by
  classical
  let n : ℕ := A.card
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => a + b ∈ Spop)
  let bad : ℤ → ℤ → Prop := fun a1 a2 => ((NR a1 ∩ NR a2).card : ℝ) < γ * (n : ℝ)
  have hbad_symm : ∀ a1 a2, bad a1 a2 ↔ bad a2 a1 := fun a1 a2 => by simp only [bad, Finset.inter_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hNL0_pos : (0 : ℝ) < (NL0.card : ℝ) := by nlinarith
  let A' : Finset ℤ := NL0.filter (fun a => ((NL0.filter (fun a' => bad a a')).card : ℝ) ≤
    (1 / 4) * (NL0.card : ℝ))
  have hA'_sub_NL : A' ⊆ NL0 := Finset.filter_subset _ _
  have hA'_card : (1 / 2) * (NL0.card : ℝ) ≤ (A'.card : ℝ) := by
    let badV : Finset ℤ := NL0 \ A'
    have hbadV_sum : (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ)) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := by
      calc (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ))
          = ∑ _a ∈ badV, ((1 / 4) * (NL0.card : ℝ)) := by simp
        _ ≤ ∑ a ∈ badV, ((NL0.filter (fun a' => bad a a')).card : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨haNL, haNot⟩ := Finset.mem_sdiff.mp ha
            by_contra hlt; push Not at hlt
            exact haNot (Finset.mem_filter.mpr ⟨haNL, hlt.le⟩)
        _ ≤ ∑ a ∈ NL0, ((NL0.filter (fun a' => bad a a')).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := hY0_le
    have hbadV_le : (badV.card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by nlinarith
    have hpart : (A'.card : ℝ) + (badV.card : ℝ) = (NL0.card : ℝ) := by
      have hcard : badV.card + A'.card = NL0.card := Finset.card_sdiff_add_card_eq_card hA'_sub_NL
      exact_mod_cast (show A'.card + badV.card = NL0.card by omega)
    linarith
  have hA'_ge_n : (δ / 4) * (n : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (A'.card : ℝ) := by nlinarith
    exact_mod_cast this)
  let Q4 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (Spop ×ˢ Spop) ×ˢ (Spop ×ˢ Spop)
  let fib : ℤ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun d => Q4.filter (fun q => q.1.1 - q.1.2 + q.2.1 - q.2.2 = d)
  have hfib_lb : ∀ d ∈ A' - A', (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ ((fib d).card : ℝ) := by
    intro d hd
    obtain ⟨a1, ha1, a2, ha2, hda⟩ := Finset.mem_sub.mp hd
    let good3 : Finset ℤ := NL0.filter (fun a3 => ¬ bad a1 a3 ∧ ¬ bad a3 a2)
    have hgood3_card : (1 / 2) * (NL0.card : ℝ) ≤ (good3.card : ℝ) := by
      let B1 : Finset ℤ := NL0.filter (fun a3 => bad a1 a3)
      let B2 : Finset ℤ := NL0.filter (fun a3 => bad a2 a3)
      have hB1 : (B1.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha1).2
      have hB2 : (B2.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha2).2
      have hsub : NL0 \ good3 ⊆ B1 ∪ B2 := by
        intro a3 ha3
        obtain ⟨ha3NL, ha3not⟩ := Finset.mem_sdiff.mp ha3
        simp only [good3, Finset.mem_filter, not_and, not_not] at ha3not
        by_cases h1 : bad a1 a3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3NL, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3NL, (hbad_symm a3 a2).mp (ha3not ha3NL h1)⟩)
      have hdiff_le : ((NL0 \ good3).card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by
        have hnat : (NL0 \ good3).card ≤ B1.card + B2.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
        have hR : ((NL0 \ good3).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hpart : (good3.card : ℝ) + ((NL0 \ good3).card : ℝ) = (NL0.card : ℝ) := by
        have hcard : (NL0 \ good3).card + good3.card = NL0.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ NL0)
        exact_mod_cast (show good3.card + (NL0 \ good3).card = NL0.card by omega)
      linarith
    let paths : Finset (Σ _ : ℤ, ℤ × ℤ) :=
      Finset.sigma good3 (fun a3 => (NR a1 ∩ NR a3) ×ˢ (NR a3 ∩ NR a2))
    have hpaths_card : (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ (paths.card : ℝ) := by
      have hpeq : (paths.card : ℝ) =
          ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
        rw [Finset.card_sigma]; push_cast
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.card_product]; push_cast; rfl
      rw [hpeq]
      calc (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3
          ≤ (good3.card : ℝ) * (γ * (n : ℝ) * (γ * (n : ℝ))) := by
            have hg : (δ / 4) * (n : ℝ) ≤ (good3.card : ℝ) := by linarith
            have h1 : (δ / 4) * (n : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) ≤ (good3.card : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg γ) (sq_nonneg _))
            linarith
        _ = ∑ _a3 ∈ good3, ((γ * (n : ℝ)) * (γ * (n : ℝ))) := by simp
        _ ≤ ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
            refine Finset.sum_le_sum fun a3 ha3 => ?_
            obtain ⟨_, hnb1, hnb2⟩ := Finset.mem_filter.mp ha3
            have h1 : γ * (n : ℝ) ≤ ((NR a1 ∩ NR a3).card : ℝ) := not_lt.mp hnb1
            have h2 : γ * (n : ℝ) ≤ ((NR a3 ∩ NR a2).card : ℝ) := not_lt.mp hnb2
            exact mul_le_mul h1 h2 (mul_nonneg hγ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hinj : paths.card ≤ (fib d).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2))) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        obtain ⟨_, hp⟩ := Finset.mem_sigma.mp ht
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
        obtain ⟨h11, h13⟩ := Finset.mem_inter.mp hb1
        obtain ⟨h32, h22⟩ := Finset.mem_inter.mp hb2
        have hs1 : a1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h11).2
        have hs2 : t.1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h13).2
        have hs3 : t.1 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h32).2
        have hs4 : a2 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h22).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩, ?_⟩
        dsimp only; omega
      · intro t1 _ t2 _ h
        dsimp only at h
        have e1 : a1 + t1.2.1 = a1 + t2.2.1 := congrArg (fun q => q.1.1) h
        have e2 : t1.1 + t1.2.1 = t2.1 + t2.2.1 := congrArg (fun q => q.1.2) h
        have e4 : a2 + t1.2.2 = a2 + t2.2.2 := congrArg (fun q => q.2.2) h
        have hb1 : t1.2.1 = t2.2.1 := by omega
        have ha3 : t1.1 = t2.1 := by omega
        have hb2 : t1.2.2 = t2.2.2 := by omega
        cases t1; cases t2
        dsimp only at ha3 hb1 hb2
        subst ha3
        congr 1
        exact Prod.ext hb1 hb2
    exact hpaths_card.trans (by exact_mod_cast hinj)
  have hsum_fib : ∑ d ∈ A' - A', ((fib d).card : ℝ) ≤ (Spop.card : ℝ) ^ 4 := by
    have hdisj : ((A' - A' : Finset ℤ) : Set ℤ).PairwiseDisjoint fib := by
      intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (A' - A').biUnion fib ⊆ Q4 := by
      intro q hq
      obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqf).1
    have hnat : ∑ d ∈ A' - A', (fib d).card ≤ Q4.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hQ4 : Q4.card = Spop.card ^ 4 := by
      simp only [Q4, Finset.card_product]; ring
    rw [hQ4] at hnat
    exact_mod_cast hnat
  refine ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, ?_⟩
  calc ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3)
      = ∑ _d ∈ A' - A', ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) := by simp
    _ ≤ ∑ d ∈ A' - A', ((fib d).card : ℝ) := Finset.sum_le_sum hfib_lb
    _ ≤ (Spop.card : ℝ) ^ 4 := hsum_fib

private lemma balog_szemeredi_gowers {A : Finset ℤ} {c : ℝ}
    (hA : A.Nonempty) (hc0 : 0 < c) (hE : c * (A.card : ℝ) ^ 3 ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
  classical
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hrep_le : ∀ s, (rep s).card ≤ n := by
    intro s
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      exact Prod.ext h (by omega)
  have hsum_rep : ∑ s ∈ A + A, (rep s).card = n ^ 2 := by
    have h1 : (A ×ˢ A).card = ∑ s ∈ A + A, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, rep, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          exact ⟨p.1 + p.2, Finset.add_mem_add ha hb, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [← h1, Finset.card_product, sq]
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  let Spop : Finset ℤ := (A + A).filter (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ))
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 := by
    rw [addEnergy_eq_sum_sq_rep]; push_cast; rfl
  have hnonpop : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 := by
    calc ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2
        ≤ ∑ s ∈ (A + A) \ Spop, (δ * (n : ℝ)) * ((rep s).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hsA, hsnot⟩ := Finset.mem_sdiff.mp hs
          have hlt : ((rep s).card : ℝ) < δ * (n : ℝ) := by
            by_contra hge
            push Not at hge
            exact hsnot (Finset.mem_filter.mpr ⟨hsA, hge⟩)
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = δ * (n : ℝ) * ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ δ * (n : ℝ) * ∑ s ∈ A + A, ((rep s).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
      _ = δ * (n : ℝ) ^ 3 := by
          have : ∑ s ∈ A + A, ((rep s).card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
          rw [this]; ring
  have hpop_sq : δ * (n : ℝ) ^ 3 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 := by
    have hsplit : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 + ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 =
        ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 :=
      Finset.sum_sdiff (Finset.filter_subset (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ)) (A + A))
    dsimp only [δ] at hnonpop ⊢
    linarith
  have hpop_sum : δ * (n : ℝ) ^ 2 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrep_le s) (Nat.cast_nonneg _)
    nlinarith
  have hSpop_card : (Spop.card : ℝ) * δ ≤ (n : ℝ) := by
    have h1 : (Spop.card : ℝ) * (δ * (n : ℝ)) ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      calc (Spop.card : ℝ) * (δ * (n : ℝ)) = ∑ _s ∈ Spop, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ ∑ s ∈ A + A, ((rep s).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
    nlinarith
  let G : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ Spop)
  have hG_card : δ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have hG_eq : G.card = ∑ s ∈ Spop, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [G, rep, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hs⟩; exact ⟨p.1 + p.2, hs, hp, rfl⟩
        · rintro ⟨s, hs, hp, hpeq⟩; exact ⟨hp, hpeq ▸ hs⟩
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hG_eqR : (G.card : ℝ) = ∑ s ∈ Spop, ((rep s).card : ℝ) := by exact_mod_cast hG_eq
    linarith
  let NL : ℤ → Finset ℤ := fun b => A.filter (fun a => (a, b) ∈ G)
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => (a, b) ∈ G)
  have hsum_NL : ∑ b ∈ A, ((NL b).card : ℝ) = (G.card : ℝ) := by
    have hnat : G.card = ∑ b ∈ A, (NL b).card := by
      simp only [G, NL, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_filter, Finset.mem_product, ha, hb]
    exact_mod_cast hnat.symm
  have hsum_NL_sq : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
          2 * (n : ℝ) * ∑ a ∈ A, ((NL a).card : ℝ) ^ 2 - 2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
        have hsq : ∀ a b : ℤ, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
            ((NL a).card : ℝ) ^ 2 - 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) + ((NL b).card : ℝ) ^ 2 :=
          fun _ _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcross : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
            2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
          have : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
              2 * ∑ a ∈ A, ((NL a).card : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [this, ← Finset.sum_mul, sq]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [n]
        ring
      linarith
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      calc (δ * (n : ℝ) ^ 2) ^ 2 ≤ (G.card : ℝ) ^ 2 := by gcongr
        _ = (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 := by rw [hsum_NL]
        _ ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := hcs
    nlinarith
  let γ : ℝ := δ ^ 2 / 16
  have hγ_pos : 0 < γ := by positivity
  let bad : ℤ → ℤ → Prop := fun a a' => (((NR a ∩ NR a').card : ℝ)) < γ * (n : ℝ)
  have hbad_symm : ∀ a a', bad a a' ↔ bad a' a := fun a a' => by
    simp only [bad, Finset.inter_comm]
  let Y : ℤ → ℕ := fun b => ((NL b ×ˢ NL b).filter (fun p => bad p.1 p.2)).card
  have hsum_Y : ∑ b ∈ A, (Y b : ℝ) ≤ γ * (n : ℝ) ^ 3 := by
    have hswap : ∑ b ∈ A, Y b = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (NR p.1 ∩ NR p.2).card := by
      have h1 : ∀ b ∈ A, Y b = ∑ p ∈ A ×ˢ A, if bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G then 1 else 0 := by
        intro b _
        have heq : (NL b ×ˢ NL b).filter (fun p => bad p.1 p.2) =
            (A ×ˢ A).filter (fun p => bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext ⟨a1, a2⟩
          simp only [NL, Finset.mem_filter, Finset.mem_product]
          tauto
        dsimp only [Y]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : bad p.1 p.2
      · simp only [hb, true_and, ↓reduceIte]
        have heq2 : NR p.1 ∩ NR p.2 = A.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext b
          simp only [NR, Finset.mem_inter, Finset.mem_filter]
          tauto
        rw [heq2, Finset.card_filter]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hswapR : ∑ b ∈ A, (Y b : ℝ) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (γ * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) * (γ * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * (γ * (n : ℝ)) := by
          have hγn : 0 ≤ γ * (n : ℝ) := mul_nonneg (by dsimp only [γ]; positivity) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hγn
      _ = γ * (n : ℝ) ^ 3 := by
          rw [Finset.card_product]; push_cast; ring
  have hex_b0 : ∃ b0 ∈ A, (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 - (Y b0 : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ A, ((1 / 8) * ((NL b).card : ℝ) ^ 2 - (Y b : ℝ)) <
        ∑ _b ∈ A, ((1 / 16) * δ ^ 2 * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hA hall
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp only [γ] at hsum_Y
    linarith
  obtain ⟨b0, hb0A, hb0⟩ := hex_b0
  have hNL0_sq : (1 / 2) * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (Y b0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hNL0_ge : (δ / 2) * (n : ℝ) ≤ ((NL b0).card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (NL b0).card]
  have hNL0_pos : (0 : ℝ) < ((NL b0).card : ℝ) := by nlinarith
  have hY0_le : (Y b0 : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (sq_nonneg _)
    linarith
  have hY_sum : ∑ a ∈ NL b0,
      (((NL b0).filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have hY_eq : Y b0 = ∑ a ∈ NL b0, ((NL b0).filter (fun a' => bad a a')).card := by
      simp only [Y, Finset.card_filter, Finset.sum_product]
    have hY_eqR : (Y b0 : ℝ) = ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) := by
      exact_mod_cast hY_eq
    have hNR_eq : ∀ a ∈ NL b0, NR a = A.filter (fun b => a + b ∈ Spop) := fun a ha => by
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      ext b; simp [NR, G, haA, Finset.mem_filter, Finset.mem_product]
    have hbad_eq : ∀ a ∈ NL b0, ∀ a' ∈ NL b0, bad a a' ↔
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ) := fun a ha a' ha' => by simp only [bad, hNR_eq a ha, hNR_eq a' ha', n]
    have hcongr : ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) =
        ∑ a ∈ NL b0, (((NL b0).filter (fun a' =>
          (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
            γ * (A.card : ℝ))).card : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 2; ext a'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mpr h2⟩⟩
    linarith
  obtain ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, hdiff_bound⟩ :=
    bsg_paths_diff_bound hA hδ_pos hγ_pos hNL0_ge hY_sum
  have hA'_sub_A : A' ⊆ A := hA'_sub_NL.trans (Finset.filter_subset _ _)
  have hSpop4 : (Spop.card : ℝ) ^ 4 * δ ^ 4 ≤ (n : ℝ) ^ 4 := by
    calc (Spop.card : ℝ) ^ 4 * δ ^ 4 = ((Spop.card : ℝ) * δ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hSpop_card 4
  have hfinal_diff : ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
    have h1 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hdiff_bound (pow_nonneg hδ_pos.le 4)
      have hlhs : ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) * δ ^ 4 =
          ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 := by
        dsimp only [γ]; ring
      linarith
    have h2 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) ≤ (n : ℝ) := by
      have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
        linarith
      exact le_of_mul_le_mul_right this hpos3
    have h3 : ((A' - A').card : ℝ) * (δ ^ 10 / 4096) ≤ (A'.card : ℝ) := by
      calc ((A' - A').card : ℝ) * (δ ^ 10 / 4096)
          = (δ / 4) * (((A' - A').card : ℝ) * (δ ^ 9 / 1024)) := by ring
        _ ≤ (δ / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left h2 (div_nonneg hδ_pos.le (by norm_num))
        _ ≤ (A'.card : ℝ) := hA'_ge_n
    have heq : δ ^ 10 / 4096 = c ^ 10 / 4194304 := by dsimp only [δ]; ring
    rw [heq] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 10)]
    linarith
  refine ⟨A', hA'_sub_A, hA'_ne, ?_, hfinal_diff⟩
  dsimp only [δ] at hA'_ge_n
  linarith



end BekerDilate

namespace BekerDilate
open Finset Filter Real
open scoped Pointwise Combinatorics.Additive Topology

private lemma abundant_boundary {X Y : Finset ℤ} {k : ℕ}
    (hk : 2 ≤ k) (large : 160*k^3 ≤ X.card) (sub : X ⊆ Y)
    (close : (Y \ X).card * (160*k^2) ≤ X.card) (double : Y.card ≤ 2*X.card)
    (hit : ∀ S ⊆ X, S.card = k → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a+b ∈ Y) :
    ∃ T ⊆ X, k ≤ T.card ∧ X.card ≤ 160*k^2*T.card ∧ Disjoint (T.image (2 * ·)) Y := by
  classical
  let A := X.erase 0
  let E := Y.filter fun x => 2*x ∉ Y
  let T := E ∩ X
  have hAX : A ⊆ X := erase_subset _ _
  have hax : A.card ≤ X.card := card_le_card hAX
  have half : X.card ≤ 2*A.card := by
    have small : X.card ≤ A.card+1 := by
      by_cases h : 0 ∈ X
      · dsimp [A]; rw [card_erase_of_mem h]; have := card_pos.mpr ⟨0,h⟩; omega
      · simp [A,erase_eq_of_notMem h]
    have b : 2 ≤ X.card := by nlinarith [Nat.one_le_pow 3 k (by omega)]
    omega
  have hka : k ≤ A.card := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) k]
  let P := (A ×ˢ A).filter (fun p => p.1+p.2 ∈ Y)
  have lo : A.card^2 ≤ 4*k^2*P.card := pair_density hk hka (fun S h => hit S (h.trans hAX))
  have ub : P.card ≤ (A.card+2*Y.card)*E.card :=
    restricted_pairs_le_boundary Y (hAX.trans sub) (notMem_erase _ _)
  have cnt : X.card^2 ≤ 80*k^2 * E.card * X.card := calc
    X.card^2 ≤ (2*A.card)^2 := Nat.pow_le_pow_left half _
    _ ≤ 4*(4*k^2*P.card) := by nlinarith only [lo]
    _ ≤ 4*(4*k^2*((A.card+2*Y.card)*E.card)) := by gcongr
    _ ≤ 4*(4*k^2*((X.card+2*(2*X.card))*E.card)) := by gcongr
    _ = _ := by ring
  rw [sq] at cnt
  have nx : 0 < X.card := by nlinarith [Nat.one_le_pow 3 k (by omega)]
  have ec := Nat.le_of_mul_le_mul_right cnt nx
  have eT : E.card ≤ T.card + (Y \ X).card := by
    have h : E ⊆ T ∪ (Y \ X) := by
      intro z hz
      by_cases hzX : z ∈ X
      · exact mem_union_left _ (mem_inter.mpr ⟨hz,hzX⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,hzX⟩)
    exact (card_le_card h).trans (card_union_le _ _)
  have te : X.card ≤ 160*k^2*T.card := by
    have hh := Nat.mul_le_mul_left (80*k^2) eT
    nlinarith only [ec,hh,close]
  have tk : k ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left (c:=160*k^2)
    · calc 160*k^2*k = 160*k^3 := by ring
           _ ≤ _ := large.trans te
    · positivity
  refine ⟨T,inter_subset_right,tk,te,?_⟩
  apply disjoint_left.mpr
  rintro _ hz hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp (mem_inter.mp hx).1).2 hy

private lemma energy_core {X Y T : Finset ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hTX : T ⊆ X) (ht : k ≤ T.card) (hn : X.card ≤ 160*k^2*T.card) (hy : Y.card ≤ 2*X.card)
    (hit : ∀ S ⊆ X, S.card = k → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a+b ∈ Y) :
    T.card^3 ≤ 5120*k^6 * E[T] := by
  let P := (T ×ˢ T).filter (fun p => p.1+p.2 ∈ Y)
  have lo : T.card^2 ≤ 4*k^2*P.card := pair_density hk ht (fun S h => hit S (h.trans hTX))
  have energy : P.card^2 ≤ Y.card * E[T] := card_sq_le_card_mul_addEnergy T T Y
  apply Nat.le_of_mul_le_mul_right (c:=T.card)
  · calc T.card^3*T.card = (T.card^2)^2 := by ring
         _ ≤ (4*k^2*P.card)^2 := Nat.pow_le_pow_left lo _
         _ = 16*k^4*P.card^2 := by ring
         _ ≤ 16*k^4*(Y.card * E[T]) := by gcongr
         _ ≤ 16*k^4*((2*(160*k^2*T.card))*E[T]) := by gcongr; exact hy.trans (Nat.mul_le_mul_left 2 hn)
         _ = _ := by ring
  · omega

private lemma doubling_of_difference (A : Finset ℤ) (ha : A.Nonempty) (K : ℝ)
    (diff : ((A-A).card : ℝ) ≤ K*(A.card:ℝ)) :
    ((A+A).card : ℝ) ≤ K^2*(A.card:ℝ) := by
  have p := Finset.pluennecke_ruzsa_inequality_nsmul_sub ha A 2
  rw [two_nsmul] at p
  have pn : (0 : ℚ≥0) < A.card := Nat.cast_pos.mpr ha.card_pos
  have cross : (A+A).card*A.card ≤ (A-A).card^2 := by
    have q : ((A+A).card : ℚ≥0)*(A.card:ℚ≥0) ≤ ((A-A).card:ℚ≥0)^2 := by
      apply (le_div_iff₀ pn).mp
      refine p.trans_eq ?_
      field_simp
    exact_mod_cast q
  have pr : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have q : ((A+A).card : ℝ) ≤ (((A-A).card:ℝ)/(A.card:ℝ))^2*(A.card:ℝ) := by
    rw [show (((A-A).card:ℝ)/(A.card:ℝ))^2*(A.card:ℝ) = ((A-A).card:ℝ)^2/A.card by field_simp]
    apply (le_div_iff₀ pr).mpr
    exact_mod_cast cross
  have ratio := (div_le_iff₀ (Nat.cast_pos.mpr ha.card_pos : (0:ℝ)<A.card)).mpr diff
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 2) (by positivity))

end BekerDilate

namespace BekerDilate
open Real Filter Finset
open scoped Pointwise Combinatorics.Additive Topology

theorem extract_core :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ X Y : Finset ℤ, X ⊆ Y → Real.exp (k : ℝ) ≤ X.card →
        (Y.card : ℝ) ≤ (1 + ((k:ℝ)^29)⁻¹) * X.card →
        (∀ S : Finset ℤ, S ⊆ X → S.card = k → ¬ Disjoint S.restrictedSumset Y) →
        ∃ B : Finset ℤ, B ⊆ X ∧ B.Nonempty ∧
          (X.card : ℝ) ≤ C₁ * (k:ℝ)^29 * B.card ∧
          ((B+B).card : ℝ) ≤ C₂ * (k:ℝ)^181 * B.card ∧
          Disjoint (B.image (2 * ·)) Y := by
  classical
  refine ⟨160*8*5120, (4194304*5120^10)^2,by positivity,by positivity,?_⟩
  have eventuallyLarge : ∀ᶠ k : ℕ in atTop, 160*(k:ℝ)^3 ≤ exp (k:ℝ) := by
    have h := ((tendsto_exp_div_rpow_atTop 3).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (160:ℝ)
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with k hh hk
    change 160 ≤ exp (k:ℝ)/(k:ℝ)^(3:ℝ) at hh
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,rpow_natCast] at hh
    exact (le_div_iff₀ (by positivity)).mp hh
  filter_upwards [eventuallyLarge,eventually_ge_atTop (160:ℕ)] with k growth hk
  intro X Y sub hX hY nofree
  have kr : (160:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have ko : (1:ℝ) ≤ k := by linarith
  have kn : 2 ≤ k := by omega
  have large : 160*k^3 ≤ X.card := by exact_mod_cast growth.trans hX
  have diff : (((Y \ X).card:ℝ)) + X.card = Y.card := by
    exact_mod_cast (show (Y \ X).card + X.card = Y.card by
      rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)])
  have diffBound : (((Y \ X).card:ℝ)) * (k:ℝ)^29 ≤ X.card := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [div_eq_mul_inv]
    linarith [show (1+((k:ℝ)^29)⁻¹)*(X.card:ℝ) = X.card + X.card*((k:ℝ)^29)⁻¹ by ring]
  have kbound : 160*(k:ℝ)^2 ≤ (k:ℝ)^29 := calc
    _ ≤ (k:ℝ)*(k:ℝ)^2 := by gcongr
    _ = (k:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ ko (by decide)
  have close : (Y \ X).card*(160*k^2) ≤ X.card := by
    exact_mod_cast (mul_le_mul_of_nonneg_left kbound (Nat.cast_nonneg (Y \ X).card)).trans diffBound
  have double : Y.card ≤ 2*X.card := by
    have inv : ((k:ℝ)^29)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ko)
    have hy : (Y.card:ℝ) ≤ 2*(X.card:ℝ) := hY.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast hy
  have hit (S : Finset ℤ) (hs : S ⊆ X) (card : S.card=k) :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a+b ∈ Y := by
    have h := nofree S hs card
    rw [Erdos787.disjoint_restrictedSumset_iff] at h
    push Not at h
    exact h
  obtain ⟨T,hTX,ht,hsize,havoid⟩ := abundant_boundary kn large sub close double hit
  have hEn := energy_core kn hTX ht hsize double hit
  let D : ℝ := 5120*(k:ℝ)^6
  have dp : 0 < D := by dsimp [D]; positivity
  have hEn' : (T.card:ℝ)^3 ≤ D*(E[T]:ℝ) := by dsimp [D]; exact_mod_cast hEn
  have normE : D⁻¹*(T.card:ℝ)^3 ≤ E[T] := by
    rw [← div_eq_inv_mul,div_le_iff₀ dp]
    linarith only [show D*(E[T]:ℝ) = E[T]*D by ring,hEn']
  have tne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨B,hBT,hB,bsize,bdiff⟩ := balog_szemeredi_gowers tne (inv_pos.mpr dp) normE
  have tb : (T.card:ℝ) ≤ 8*D*(B.card:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left bsize (show 0 ≤ 8*D by positivity)
    field_simp [dp.ne'] at hh
    linarith
  have nx : (X.card:ℝ) ≤ 160*(k:ℝ)^2*(T.card:ℝ) := by exact_mod_cast hsize
  refine ⟨B,hBT.trans hTX,hB,?_,?_,havoid.mono_left (image_subset_image hBT)⟩
  · calc (X.card:ℝ) ≤ _ := nx
         _ ≤ 160*(k:ℝ)^2*(8*D*(B.card:ℝ)) := by gcongr
         _ = (160*8*5120)*(k:ℝ)^8*B.card := by dsimp [D]; ring
         _ ≤ _ := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ko (by decide : (8:ℕ) ≤ 29)) (by positivity)) (by positivity)
  · have bd : ((B-B).card:ℝ) ≤ (4194304*D^10)*(B.card:ℝ) := by
      simpa [div_eq_mul_inv] using bdiff
    have dbl := doubling_of_difference B hB _ bd
    calc ((B+B).card:ℝ) ≤ _ := dbl
         _ = (4194304*5120^10)^2*(k:ℝ)^120*B.card := by dsimp [D]; ring
         _ ≤ _ := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ko (by decide : (120:ℕ) ≤ 181)) (by positivity)) (by positivity)
end BekerDilate

theorem OMA.solution : OMA.R_Erdos787_erdos_787_variants_beker_R1.H1 := BekerDilate.extract_core
