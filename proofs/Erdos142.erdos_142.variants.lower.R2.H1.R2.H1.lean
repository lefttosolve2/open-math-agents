import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2

/-!
Divergence gives arbitrarily late slices of normalized cardinality above the
convergent square-series benchmark. Encode each slice by its dependent pair
(index, member); a choice of representation for each point is injective because
decoding recovers the point. Then apply finite shift covering as in #5279.
-/
namespace Dot142Blocks
open Finset

noncomputable def slices (A : Set ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (4^j)).filter (fun b => 4*4^j+b ∈ A)

lemma slices_spec {A : Set ℕ} {j b : ℕ} :
    b ∈ slices A j ↔ 1 ≤ b ∧ b ≤ 4^j ∧ 4*4^j+b ∈ A := by
  classical
  simp [slices, and_assoc]

theorem reciprocalSummable (A : Set ℕ)
    (cover : ∀ x ∈ A, ∃ j : ℕ, 4*4^j < x ∧ x ≤ 5*4^j)
    (hs : Summable (fun j : ℕ => ((slices A j).card : ℝ)/(4:ℝ)^j)) :
    Summable (A.indicator (fun n : ℕ => (n:ℝ)⁻¹)) := by
  classical
  let P := (j : ℕ) × ↥(slices A j)
  let e (p : P) : ℕ := 4*4^p.1+p.2.val
  have lift (x : A) : ∃ p : P, e p = x := by
    obtain ⟨j, l, u⟩ := cover x x.property
    let b := x.val-4*4^j
    have h : 4*4^j+b=x.val := by dsimp [b]; omega
    exact ⟨⟨j, b, slices_spec.mpr ⟨by dsimp [b]; omega, by dsimp [b]; omega,
      h ▸ x.property⟩⟩, h⟩
  let pick (x : A) := (lift x).choose
  have hp (x : A) : e (pick x) = x.val := (lift x).choose_spec
  have hi : Function.Injective pick := fun x y E => Subtype.ext (by rw [← hp x, ← hp y, E])
  have hsum : Summable (fun p : P => ((4:ℝ)^p.1)⁻¹) := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [tsum_fintype, div_eq_mul_inv] using hs
  have hrec : Summable (fun p : P => (e p : ℝ)⁻¹) := by
    refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show 4^p.1 ≤ e p from by dsimp [e]; omega)
  exact summable_subtype_iff_indicator.mp ((hrec.comp_injective hi).congr (fun x => by simp [hp]))

theorem denseBlocks (A : Set ℕ)
    (cover : ∀ x ∈ A, ∃ j : ℕ, 4*4^j < x ∧ x ≤ 5*4^j)
    (diverges : ¬ Summable (A.indicator (fun n : ℕ => (n:ℝ)⁻¹))) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ 1 / ((j:ℝ)+1)^2 < ((slices A j).card:ℝ) / (4:ℝ)^j := by
  by_contra! h
  apply diverges (reciprocalSummable A cover _)
  rw [← summable_nat_add_iff J]
  have hsum := (summable_nat_add_iff (J+1)).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h (i+J) (by omega)

lemma enoughShifts (j s : ℕ)
    (h : 1 / ((j:ℝ)+1)^2 < (s:ℝ)/(4:ℝ)^j) :
    2 * ((4:ℕ)^j : ℝ) * Real.log ((4:ℕ)^j) <
      ((((⌈Real.log ((4:ℕ)^j)⌉₊ + 1)^4 : ℕ)) : ℝ) * s := by
  push_cast
  let l := Real.log ((4:ℝ)^j)
  let z := (⌈l⌉₊ : ℝ) + 1
  change 2 * (4:ℝ)^j * l < z^4 * s
  have hlj : (j:ℝ) ≤ l := by
    have h4 : 1 ≤ Real.log 4 := by
      rw [Real.log_four_eq]
      linarith [Real.log_two_gt_d9]
    rw [show l = j * Real.log 4 from Real.log_pow 4 j]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr h4)]
  have hl : 0 ≤ l := (Nat.cast_nonneg j).trans hlj
  have hz : l + 1 ≤ z := add_le_add_left (Nat.le_ceil l) 1
  have hn : (4:ℝ)^j < (s:ℝ) * ((j:ℝ)+1)^2 := by
    have := (div_lt_div_iff₀ (by positivity : 0 < ((j:ℝ)+1)^2)
      (by positivity : 0 < (4:ℝ)^j)).mp h
    linarith
  have hpol : (2*l)*((j:ℝ)+1)^2 < z^4 := calc
    _ < (l+1)^2*((j:ℝ)+1)^2 :=
      mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg l]) (by positivity)
    _ ≤ z^2*z^2 := by
      apply mul_le_mul
      · gcongr
      · gcongr
        exact (add_le_add_left hlj 1).trans hz
      · positivity
      · positivity
    _ = _ := by ring
  have hs : (0:ℝ) < s := by
    by_contra! E
    have : (s:ℝ) * ((j:ℝ)+1)^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg E (by positivity)
    have : (0:ℝ) < 4^j := by positivity
    linarith
  calc
    _ = (2*l)*(4:ℝ)^j := by ring
    _ ≤ (2*l)*((s:ℝ)*((j:ℝ)+1)^2) := mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = ((2*l)*((j:ℝ)+1)^2)*s := by ring
    _ < _ := mul_lt_mul_of_pos_right hpol hs

end Dot142Blocks

/- Use the exact fiber of shifts hitting a target. Its complement is the
factor in the union bound over independently chosen shifts. -/
namespace Dot142Cover
open Finset

private theorem small {n q s : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (h : 2 * (n : ℝ) * Real.log n < (q : ℝ)*s) : n*(2*n-s)^q < (2*n)^q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have H : (0:ℝ) < 2*n := by positivity
  let p : ℝ := s/(2*n)
  have hp : 0 ≤ 1-p := by
    rw [sub_nonneg, show p = s/(2*n) from rfl, div_le_one H]
    exact_mod_cast (show s ≤ 2*n by omega)
  have hq : Real.log n < (q:ℝ)*p := by
    simp only [p, mul_div_assoc']
    rw [lt_div_iff₀ H]
    simpa [mul_comm] using h
  have hbound : (1-p)^q < (n:ℝ)⁻¹ := calc
    _ ≤ Real.exp (-p)^q := pow_le_pow_left₀ hp (by linarith [Real.add_one_le_exp (-p)]) q
    _ = Real.exp (-(q*p)) := by rw [←Real.exp_nat_mul]; ring_nf
    _ < Real.exp (-Real.log n) := Real.exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log hn']
  have hb : (n:ℝ)*(1-p)^q < 1 := by
    rwa [← lt_div_iff₀' hn',one_div]
  have he : ((2*n-s:ℕ):ℝ) = (2*n)*(1-p) := by
    push_cast [Nat.cast_sub (show s ≤ 2*n by omega)]
    dsimp [p]
    field_simp
  exact_mod_cast (show (n:ℝ)*(((2*n-s:ℕ):ℝ)^q) < ((2*n:ℕ):ℝ)^q by
    rw [he, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_left_comm]
    exact mul_lt_of_lt_one_right (by positivity) hb)

end Dot142Cover

open Finset Dot142Cover in
private theorem coverSmall :
    ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ) →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b := by
  classical
  intro n q S hn _ hS h
  have hs : S.card ≤ n := by simpa using card_le_card hS
  let X := ↑(Icc 1 n) 
  let e (x : X) (b : S) : Fin (2*n) := ⟨x.val+n-b.val, by
    have := mem_Icc.mp x.property
    have := mem_Icc.mp (hS b.property)
    omega⟩
  let hit (x : X) := S.attach.image (e x)
  have hitCard (x : X) : (hit x).card = S.card := by
    change (S.attach.image (e x)).card = S.card
    rw [card_image_of_injective _ (fun b c E => Subtype.ext (by
      have := congrArg Fin.val E
      change x.val+n-b.val = x.val+n-c.val at this
      have := mem_Icc.mp x.property
      have := mem_Icc.mp (hS b.property)
      have := mem_Icc.mp (hS c.property)
      omega)),card_attach]
  let miss (x : X) := univ \ hit x
  let bad (x : X) := Fintype.piFinset (fun _ : Fin q => miss x)
  let U := (univ : Finset X).biUnion bad
  have c (x : X) : (bad x).card = (2*n-S.card)^q := by
    simp [bad,miss,card_sdiff_of_subset (subset_univ _),hitCard]
  have hu : U.card < (univ : Finset (Fin q → Fin (2*n))).card := calc
    _ ≤ ∑ x : X, (bad x).card := card_biUnion_le
    _ = n*(2*n-S.card)^q := by simp [c,X,Nat.card_Icc]
    _ < _ := by simpa using small hn hs h
  obtain ⟨f,-,hf⟩ := exists_mem_notMem_of_card_lt_card hu
  refine ⟨fun t => (f t).val, fun x hx => ?_⟩
  have hm : f ∉ bad ⟨x,hx⟩ := fun h => hf (mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,h⟩)
  simp only [bad,Fintype.mem_piFinset] at hm
  push Not at hm
  obtain ⟨t,ht⟩ := hm
  have H : f t ∈ hit ⟨x,hx⟩ := by simpa [miss] using ht
  obtain ⟨b,-,E⟩ := mem_image.mp H
  have he := congrArg Fin.val E
  change x+n-b.val = (f t).val at he
  have := mem_Icc.mp hx
  have := mem_Icc.mp (hS b.property)
  exact ⟨t,b.val,b.property,by
    change x+n = (f t).val+b.val
    omega⟩

open Dot142Blocks in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H1 := by
  classical
  intro A hA hsum J
  obtain ⟨j, hj, hlarge⟩ := denseBlocks A hA hsum J
  refine ⟨j,hj,?_⟩
  obtain ⟨f,hf⟩ := coverSmall (4^j) ((⌈Real.log ((4^j:ℕ):ℝ)⌉₊+1)^4)
    (slices A j) (by positivity) (by positivity)
    (fun b hb => Finset.mem_Icc.mpr ⟨(slices_spec.mp hb).1,(slices_spec.mp hb).2.1⟩)
    (by simpa only [Nat.cast_pow] using enoughShifts j _ hlarge)
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨t,b,hb,he⟩ := hf x hx
  have ⟨l,u,m⟩ := slices_spec.mp hb
  exact ⟨t,b,Finset.mem_Icc.mpr ⟨l,u⟩,m,he⟩
