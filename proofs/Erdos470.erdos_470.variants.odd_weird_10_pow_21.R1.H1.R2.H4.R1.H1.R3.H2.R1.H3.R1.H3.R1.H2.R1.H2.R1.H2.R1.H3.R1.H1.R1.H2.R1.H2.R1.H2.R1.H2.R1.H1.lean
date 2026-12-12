import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @bravehon8690
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 3, false), (7, 1, false), (23, 1, false), (29, 1, false), (41, 1, false)] 43 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (23, 1, false), (29, 1, false), (47, 1, false)] 49 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 2, false), (23, 1, false), (29, 1, false)] 61 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 2, false), (23, 1, false), (29, 1, false), (59, 1, false)] 63 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (23, 1, false), (29, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, true), (23, 1, false), (29, 1, false), (43, 1, false), (47, 1, false)] 53 4 (10 ^ 21) ∧     closes [(3, 3, false), (7, 2, false), (23, 1, false), (29, 1, false), (43, 1, false), (47, 1, false)] 63 4 (10 ^ 21)) →   closes [(3, 3, false), (7, 1, false), (23, 1, false), (29, 1, false)] 39 6 (10 ^ 21)

/- The seven closure assumptions are unnecessary for this family.
We cover the interval from 19 through n/12 by lifting divisor subset
sums one prime power at a time. Only four small excesses survive.
The finite certificate checks the first five new bases with size,
deficiency, gcd and abundancy pruning. At the sixth base it tests
two necessary divisibilities, one for exponent one and one for
higher exponents. All finite evaluations use kernel reduction.
Reference for the larger problem: Fang (2022), arXiv:2207.12906. -/
namespace TenOddFactors

open Finset

-- Interval insertion and the complement argument are adapted from
-- OddWeird13V5 in proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H4.lean.
lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : ∀ x : ℕ, a ≤ x → x ≤ b → ∃ t ⊆ D, (∑ i ∈ t, i) = x) (hstep : a + v ≤ b + 1) :
    ∀ x : ℕ, a ≤ x → x ≤ b+v → ∃ t ⊆ insert v D, (∑ i ∈ t, i) = x := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega


private theorem base_interval : ∀ x : ℕ, 19 ≤ x → 12*x ≤ 126063 →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ 126063) ∧ (∑ i ∈ t, i) = x := by
  have h0 : ∀ x : ℕ, 19 ≤ x → x ≤ 45 →
      ∃ t ⊆ ({1,3,7,9,21,23}:Finset ℕ), (∑ i ∈ t, i) = x := by
    intro x hx hy
    interval_cases x
    · exact ⟨{3,7,9}, by decide, by decide⟩
    · exact ⟨{1,3,7,9}, by decide, by decide⟩
    · exact ⟨{21}, by decide, by decide⟩
    · exact ⟨{1,21}, by decide, by decide⟩
    · exact ⟨{23}, by decide, by decide⟩
    · exact ⟨{3,21}, by decide, by decide⟩
    · exact ⟨{1,3,21}, by decide, by decide⟩
    · exact ⟨{3,23}, by decide, by decide⟩
    · exact ⟨{1,3,23}, by decide, by decide⟩
    · exact ⟨{7,21}, by decide, by decide⟩
    · exact ⟨{1,7,21}, by decide, by decide⟩
    · exact ⟨{9,21}, by decide, by decide⟩
    · exact ⟨{3,7,21}, by decide, by decide⟩
    · exact ⟨{1,3,7,21}, by decide, by decide⟩
    · exact ⟨{3,9,21}, by decide, by decide⟩
    · exact ⟨{1,3,9,21}, by decide, by decide⟩
    · exact ⟨{3,9,23}, by decide, by decide⟩
    · exact ⟨{1,3,9,23}, by decide, by decide⟩
    · exact ⟨{7,9,21}, by decide, by decide⟩
    · exact ⟨{1,7,9,21}, by decide, by decide⟩
    · exact ⟨{7,9,23}, by decide, by decide⟩
    · exact ⟨{3,7,9,21}, by decide, by decide⟩
    · exact ⟨{1,3,7,9,21}, by decide, by decide⟩
    · exact ⟨{3,7,9,23}, by decide, by decide⟩
    · exact ⟨{1,3,7,9,23}, by decide, by decide⟩
    · exact ⟨{21,23}, by decide, by decide⟩
    · exact ⟨{1,21,23}, by decide, by decide⟩
  have h1 := subsetSumIntervalInsert (v:=27) (by decide) h0 (by decide)
  have h2 := subsetSumIntervalInsert (v:=29) (by decide) h1 (by decide)
  have h3 := subsetSumIntervalInsert (v:=63) (by decide) h2 (by decide)
  have h4 := subsetSumIntervalInsert (v:=69) (by decide) h3 (by decide)
  have h5 := subsetSumIntervalInsert (v:=87) (by decide) h4 (by decide)
  have h6 := subsetSumIntervalInsert (v:=161) (by decide) h5 (by decide)
  have h7 := subsetSumIntervalInsert (v:=189) (by decide) h6 (by decide)
  have h8 := subsetSumIntervalInsert (v:=203) (by decide) h7 (by decide)
  have h9 := subsetSumIntervalInsert (v:=207) (by decide) h8 (by decide)
  have h10 := subsetSumIntervalInsert (v:=261) (by decide) h9 (by decide)
  have h11 := subsetSumIntervalInsert (v:=483) (by decide) h10 (by decide)
  have h12 := subsetSumIntervalInsert (v:=609) (by decide) h11 (by decide)
  have h13 := subsetSumIntervalInsert (v:=621) (by decide) h12 (by decide)
  have h14 := subsetSumIntervalInsert (v:=667) (by decide) h13 (by decide)
  have h15 := subsetSumIntervalInsert (v:=783) (by decide) h14 (by decide)
  have h16 := subsetSumIntervalInsert (v:=1449) (by decide) h15 (by decide)
  have h17 := subsetSumIntervalInsert (v:=1827) (by decide) h16 (by decide)
  have h18 := subsetSumIntervalInsert (v:=2001) (by decide) h17 (by decide)
  have h19 := subsetSumIntervalInsert (v:=4347) (by decide) h18 (by decide)
  intro x hx hy
  obtain ⟨t,ht,he⟩ := h19 x hx (by omega)
  have divides : ∀ d ∈ ({4347,2001,1827,1449,783,667,621,609,483,261,207,203,189,161,87,69,63,29,27,1,3,7,9,21,23}:Finset ℕ), d ∣ 126063 := by decide
  exact ⟨t,fun d hd => divides d (ht hd),he⟩

private theorem coins3 : ∀ j : ℕ, j < 3 → ∃ t : Finset ℕ,
    (∀ d ∈ t, d ∣ 126063 ∧ ¬ 3 ∣ d) ∧ (∑ i ∈ t, i) ≤ 64 ∧ (∑ i ∈ t, i) % 3 = j := by
  intro j hj
  interval_cases j
  · exact ⟨{}, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{1,7}, by decide, by decide⟩

private theorem coins7 : ∀ j : ℕ, j < 7 → ∃ t : Finset ℕ,
    (∀ d ∈ t, d ∣ 126063 ∧ ¬ 7 ∣ d) ∧ (∑ i ∈ t, i) ≤ 64 ∧ (∑ i ∈ t, i) % 7 = j := by
  intro j hj
  interval_cases j
  · exact ⟨{}, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1,3}, by decide, by decide⟩
  · exact ⟨{3,9}, by decide, by decide⟩
  · exact ⟨{1,3,9}, by decide, by decide⟩

private theorem coins23 : ∀ j : ℕ, j < 23 → ∃ t : Finset ℕ,
    (∀ d ∈ t, d ∣ 126063 ∧ ¬ 23 ∣ d) ∧ (∑ i ∈ t, i) ≤ 64 ∧ (∑ i ∈ t, i) % 23 = j := by
  intro j hj
  interval_cases j
  · exact ⟨{}, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{1,3,21}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1,3}, by decide, by decide⟩
  · exact ⟨{7,21}, by decide, by decide⟩
  · exact ⟨{1,7,21}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1,7}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{3,7}, by decide, by decide⟩
  · exact ⟨{1,3,7}, by decide, by decide⟩
  · exact ⟨{3,9}, by decide, by decide⟩
  · exact ⟨{1,3,9}, by decide, by decide⟩
  · exact ⟨{7,9,21}, by decide, by decide⟩
  · exact ⟨{1,7,9,21}, by decide, by decide⟩
  · exact ⟨{7,9}, by decide, by decide⟩
  · exact ⟨{1,7,9}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,21}, by decide, by decide⟩
  · exact ⟨{3,7,9}, by decide, by decide⟩
  · exact ⟨{1,3,7,9}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{1,21}, by decide, by decide⟩

private theorem coins29 : ∀ j : ℕ, j < 29 → ∃ t : Finset ℕ,
    (∀ d ∈ t, d ∣ 126063 ∧ ¬ 29 ∣ d) ∧ (∑ i ∈ t, i) ≤ 64 ∧ (∑ i ∈ t, i) % 29 = j := by
  intro j hj
  interval_cases j
  · exact ⟨{}, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{3,7,21}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1,3}, by decide, by decide⟩
  · exact ⟨{1,3,9,21}, by decide, by decide⟩
  · exact ⟨{3,9,23}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1,7}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{3,7}, by decide, by decide⟩
  · exact ⟨{1,3,7}, by decide, by decide⟩
  · exact ⟨{3,9}, by decide, by decide⟩
  · exact ⟨{1,3,9}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,23}, by decide, by decide⟩
  · exact ⟨{21,23}, by decide, by decide⟩
  · exact ⟨{7,9}, by decide, by decide⟩
  · exact ⟨{1,7,9}, by decide, by decide⟩
  · exact ⟨{3,21,23}, by decide, by decide⟩
  · exact ⟨{3,7,9}, by decide, by decide⟩
  · exact ⟨{1,3,7,9}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{1,21}, by decide, by decide⟩
  · exact ⟨{23}, by decide, by decide⟩
  · exact ⟨{3,21}, by decide, by decide⟩
  · exact ⟨{1,3,21}, by decide, by decide⟩
  · exact ⟨{3,23}, by decide, by decide⟩
  · exact ⟨{1,3,23}, by decide, by decide⟩
  · exact ⟨{7,21}, by decide, by decide⟩


theorem scale_interval {m p : ℕ} (hp : 0<p)
    (old : ∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x)
    (coins : ∀ j : ℕ, j < p → ∃ t : Finset ℕ,
      (∀ d ∈ t, d ∣ m ∧ ¬p ∣ d) ∧ 12*((∑ i ∈ t, i)+19*p) ≤ m ∧ (∑ i ∈ t,i)%p=j) :
    ∀ x : ℕ, 19 ≤ x → 12*x ≤ m*p →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m*p) ∧ (∑ i ∈ t, i) = x := by
  intro x hx htop
  by_cases h : 12*x ≤ m
  · obtain ⟨t,ht,he⟩ := old x hx h
    exact ⟨t,fun d hd => dvd_mul_of_dvd_left (ht d hd) _,he⟩
  obtain ⟨t,ht,hm,he⟩ := coins _ (Nat.mod_lt x hp)
  let y := ∑ i ∈ t,i
  change y%p=x%p at he
  change 12*(y+19*p) ≤ m at hm
  have hdy : p ∣ x-y := Nat.dvd_of_mod_eq_zero (by
    have e := Nat.mod_add_div x p
    have e' := Nat.mod_add_div y p
    have le : y / p ≤ x / p := Nat.div_le_div_right (by omega)
    have diff : x-y=p*(x/p-y/p) := by rw [Nat.mul_sub]; omega
    rw [diff,Nat.mul_mod_right])
  let z := (x-y)/p
  have hz : p*z=x-y := Nat.mul_div_cancel' hdy
  have bot : 19 ≤ z := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have top : 12*z ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm z,hz]; omega
  obtain ⟨u,hu,hz'⟩ := old z bot top
  have dis : Disjoint t (u.image (fun i => p*i)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd'
    exact (ht _ hd).2 (dvd_mul_right _ _)
  refine ⟨t ∪ u.image (fun i => p*i),?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with ht'|hu'
    · exact dvd_mul_of_dvd_left (ht _ ht').1 _
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
      rw [mul_comm p]
      exact mul_dvd_mul (hu v hv) dvd_rfl
  · rw [Finset.sum_union dis,Finset.sum_image (by
      intro a _ b _ eq
      exact Nat.eq_of_mul_eq_mul_left hp eq),←Finset.mul_sum,hz',hz]
    change y+(x-y)=x
    omega


private theorem powers {m p : ℕ} (hp : 0<p) (start : ∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x)
    (coins : ∀ j : ℕ, j < p → ∃ t : Finset ℕ,
      (∀ d ∈ t, d ∣ m ∧ ¬p ∣ d) ∧ 12*((∑ i ∈ t,i)+19*p) ≤ m ∧ (∑ i ∈ t,i)%p=j)
    (e : ℕ) :
    ∀ x : ℕ, 19 ≤ x → 12*x ≤ m*p^e →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m*p^e) ∧ (∑ i ∈ t, i) = x := by
  induction e with
  | zero => simpa using start
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    apply scale_interval hp ih
    intro j hj
    obtain ⟨t,ht,hm,he⟩ := coins j hj
    exact ⟨t,fun d hd => ⟨dvd_mul_of_dvd_left (ht d hd).1 _,(ht d hd).2⟩,
      hm.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)),he⟩

private theorem small_scale {m p : ℕ} (hp : 0<p) (hp' : p ≤ 29)
    (hm : 0 < m) (hd : 126063 ∣ m) (start : ∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x)
    (res : ∀ j : ℕ, j < p → ∃ t : Finset ℕ,
    (∀ d ∈ t, d ∣ 126063 ∧ ¬ p ∣ d) ∧ (∑ i ∈ t, i) ≤ 64 ∧ (∑ i ∈ t, i) % p = j) (e : ℕ) :
    ∀ x : ℕ, 19 ≤ x → 12*x ≤ m*p^e →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m*p^e) ∧ (∑ i ∈ t, i) = x := by
  apply powers hp start
  intro j hj
  obtain ⟨t,ht,hy,he⟩ := res j hj
  have ml := Nat.le_of_dvd hm hd
  exact ⟨t,fun d h => ⟨(ht d h).1.trans hd,(ht d h).2⟩,by omega,he⟩

private theorem new_prime {m p : ℕ} (hp : p.Prime) (hm : 12*(20*p+19) ≤ m)
    (hnd : ¬p ∣ m) (start : ∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x) (e : ℕ) :
    ∀ x : ℕ, 19 ≤ x → 12*x ≤ m*p^e →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m*p^e) ∧ (∑ i ∈ t, i) = x := by
  apply powers hp.pos start
  intro j hj
  let y := 19+(j+p-19%p)%p
  have hy := Nat.mod_lt (j+p-19%p) hp.pos
  have he : y%p=j := by
    have h19 := Nat.mod_lt 19 hp.pos
    calc
      _ = (19%p+(j+p-19%p))%p := by simp only [y,Nat.add_mod,Nat.mod_mod]
      _ = (j+p)%p := by congr 1; omega
      _ = j := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  obtain ⟨t,ht,hs⟩ := start y (by unfold y; omega) (by unfold y; omega)
  refine ⟨t,fun d h => ⟨ht d h,fun hh => hnd (hh.trans (ht d h))⟩,?_,by rw [hs,he]⟩
  rw [hs]; unfold y; omega

private theorem budget {m p k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 6)
    (hl : 126063*39^(6-k) ≤ m) (hb : m*p^k < 10^21) :
    12*(20*p+19) ≤ m := by
  by_contra! hf
  interval_cases k
  · have hm : 11373933198537 ≤ m := by exact hl
    have hp : 47391388327 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 11373933198537*47391388327^1)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))
  · have hm : 291639312783 ≤ m := by exact hl
    have hp : 1215163803 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 291639312783*1215163803^2)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))
  · have hm : 7477931097 ≤ m := by exact hl
    have hp : 31158046 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 7477931097*31158046^3)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))
  · have hm : 191741823 ≤ m := by exact hl
    have hp : 798924 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 191741823*798924^4)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))
  · have hm : 4916457 ≤ m := by exact hl
    have hp : 20485 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 4916457*20485^5)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))
  · have hm : 126063 ≤ m := by exact hl
    have hp : 525 ≤ p := by omega
    exact hb.not_ge (le_trans (by decide : 10^21 ≤ 126063*525^6)
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hp _)))

private theorem core {a b c d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let m := 3^a*(7^b*(23^c*(29^d)))
    126063 ≤ m ∧ 126063 ∣ m ∧ (∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hd
  have eq : 3^(3+i)*(7^(1+j)*(23^(1+v)*(29^(1+w)))) =
      126063*3^i*7^j*23^v*29^w := by simp only [pow_add]; ring
  dsimp only
  rw [eq]
  have h1 := small_scale (m:=126063) (p:=3) (by decide) (by decide) (by decide) dvd_rfl base_interval coins3 i
  have d1 : 126063 ∣ 126063*3^i := dvd_mul_right _ _
  have h2 := small_scale (p:=7) (by decide) (by decide) (by positivity) d1 h1 coins7 j
  have d2 := dvd_mul_of_dvd_left d1 (7^j)
  have h3 := small_scale (p:=23) (by decide) (by decide) (by positivity) d2 h2 coins23 v
  have d3 := dvd_mul_of_dvd_left d2 (23^v)
  have h4 := small_scale (p:=29) (by decide) (by decide) (by positivity) d3 h3 coins29 w
  have d4 := dvd_mul_of_dvd_left d3 (29^w)
  exact ⟨Nat.le_of_dvd (by positivity) d4,d4,h4⟩


private theorem prod_lower {ys : List (ℕ × ℕ)} {lo : ℕ} (h : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo)) :
    lo^ys.length ≤ (ys.map fun (p, e) => p ^ e).prod := by
  induction ys generalizing lo with
  | nil => simp
  | cons x ys ih =>
    rcases x with ⟨p,e⟩
    obtain ⟨hp,hp2,_,_,he,rest⟩ := h
    have ep : p ≤ p^e :=
      (pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he)
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (hp.trans ep)
      ((Nat.pow_le_pow_left (show lo ≤ p+2 by omega) _).trans (ih rest))

set_option maxHeartbeats 900000 in
theorem cover_tail {ys : List (ℕ × ℕ)} {lo m : ℕ}
    (h : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo)) (hlo : 39 ≤ lo)
    (hlen : ys.length ≤ 6) (floor : 126063*39^(6-ys.length) ≤ m)
    (hnd : ∀ p : ℕ, p.Prime → lo ≤ p → ¬p ∣ m)
    (start : ∀ x : ℕ, 19 ≤ x → 12*x ≤ m →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ (∑ i ∈ t, i) = x)
    (cap : m*(ys.map fun (p, e) => p ^ e).prod < 10^21) :
    let n := m*(ys.map fun (p, e) => p ^ e).prod
    (∀ x : ℕ, 19 ≤ x → 12*x ≤ n →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ (∑ i ∈ t, i) = x) ∧
    (Odd (∑ d ∈ n.divisors,d) → Odd (∑ d ∈ m.divisors,d) ∧ m*39^(2*ys.length) ≤ n) := by
  induction ys generalizing lo m with
  | nil => simp; exact start
  | cons x ys ih =>
    rcases x with ⟨p,e⟩
    obtain ⟨hp,hp2,hpr,hpo,he,rest⟩ := h
    rw [List.length_cons] at floor hlen
    have hpl : 39 ≤ p := by omega
    let r := (ys.map fun (p, e) => p ^ e).prod
    change m*(p^e*r) < 10^21 at cap
    have hl : p^(ys.length+1) ≤ p^e*r := by
      rw [pow_succ']
      exact Nat.mul_le_mul ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he))
        ((Nat.pow_le_pow_left (by omega : p ≤ p+2) _).trans (prod_lower rest))
    have gap := budget (by omega) hlen floor ((Nat.mul_le_mul_left _ hl).trans_lt cap)
    have next := new_prime hpr gap (hnd p hpr hp) start e
    have hm : 126063*39^(6-ys.length) ≤ m*p^e := by
      rw [show 6-ys.length=6-(ys.length+1)+1 by omega,pow_succ,←mul_assoc]
      exact Nat.mul_le_mul floor
        (hpl.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he)))
    have nd : ∀ q : ℕ, q.Prime → p+2 ≤ q → ¬ q ∣ m*p^e := by
      intro q hq hqp hd
      rcases hq.dvd_mul.mp hd with d|d
      · exact hnd q hq (by omega) d
      · have := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow d)
        omega
    rw [←mul_assoc] at cap
    obtain ⟨cov,odd⟩ := ih rest (by omega) (by omega) hm nd next cap
    change ((∀ x : ℕ, 19 ≤ x → 12*x ≤ m*(p^e*r) →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m*(p^e*r)) ∧ (∑ i ∈ t, i) = x)) ∧
      (Odd (∑ d ∈ (m*(p^e*r)).divisors,d) → Odd (∑ d ∈ m.divisors,d) ∧ m*39^(2*(ys.length+1)) ≤ m*(p^e*r))
    rw [←mul_assoc]
    refine ⟨cov,?_⟩
    intro ho
    obtain ⟨odd',hweight⟩ := odd ho
    have cop : m.Coprime p := Nat.coprime_comm.mp (hpr.coprime_iff_not_dvd.mpr (hnd p hpr hp))
    rw [Nat.Coprime.sum_divisors_mul (cop.pow_right e),Nat.odd_mul] at odd'
    refine ⟨odd'.1,?_⟩
    have lower : 39^2 ≤ p^e := by
      have he2 : 2 ≤ e := by
        by_contra! hn
        have h1 : e=1 := by omega
        have op := odd'.2
        rw [h1,pow_one] at op
        rw [hpr.divisors,sum_insert (by simp;omega),sum_singleton] at op
        have := Nat.odd_iff.mp op
        have := Nat.odd_iff.mp hpo
        omega
      exact (Nat.pow_le_pow_left hpl _).trans (Nat.pow_le_pow_right (by omega) he2)
    rw [mul_add,mul_one,pow_add,mul_comm _ (39^2),←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m lower)).trans hweight

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega


private theorem small_excess {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hp39 : 39 ≤ p) (hd : p ∣ n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    12*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let m := n/p
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have hmp : p*m=n := Nat.mul_div_cancel' hd
  have hs := hdef m (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp.one_lt⟩)
  unfold Nat.Deficient at hs
  have low : (∑ i ∈ m.divisors,i) < 2*m := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  let t := m.divisors.image (fun i => p*i)
  have sub : n.divisors ⊆ m.divisors ∪ t := by
    intro d h
    have dvd := (Nat.mem_divisors.mp h).1
    rw [←hmp] at dvd
    by_cases hpd : p ∣ d
    · obtain ⟨x,rfl⟩ := hpd
      exact mem_union_right _ (mem_image.mpr ⟨x,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos dvd,hm.ne'⟩,rfl⟩)
    · have co : d.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpd)
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_left dvd,hm.ne'⟩)
  have total := Finset.sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  have union := Finset.sum_union_inter (s₁:=m.divisors) (s₂:=t) (f:=fun i : ℕ => i)
  have wt : (∑ i ∈ t,i) = p * ∑ i ∈ m.divisors,i := by
    unfold t
    rw [Finset.sum_image (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_left hp.pos eq),
        Finset.mul_sum]
  have pbound : p*(∑ i ∈ m.divisors,i) ≤ 2*n := by
    rw [←hmp,mul_left_comm 2 p m]
    exact Nat.mul_le_mul_left _ low.le
  have ml : 39*m ≤ n := hmp ▸ Nat.mul_le_mul_right m hp39
  omega

private theorem gap {n : ℕ} (_hn : 0 < n) (hd : 126063 ∣ n) (hw : n.Weird)
    (even : ¬Odd (∑ d ∈ n.divisors,d))
    (cov : ∀ x : ℕ, 19 ≤ x → 12*x ≤ n →
    ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ (∑ i ∈ t, i) = x)
    (top : 12*((∑ d ∈ n.divisors,d)-2*n) ≤ n) :
    ∃ E : ℕ, (E=2 ∨ E=6 ∨ E=14 ∨ E=18) ∧ (∑ d ∈ n.divisors,d)=2*n+E := by
  let E := (∑ d ∈ n.divisors,d)-2*n
  have pos := Nat.abundant_iff_sum_divisors.mp hw.1
  have he : (∑ d ∈ n.divisors,d)=2*n+E := by unfold E; omega
  have miss : ¬ ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ n) ∧ (∑ d ∈ t,d) = E := by
    rintro ⟨t,ht,h⟩
    apply hw.2 (pseudoperfect_of_excess_subset hw.1 (t:=t) _ h)
    intro d hdt
    have := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hdt
    exact Nat.mem_properDivisors.mpr ⟨ht d hdt,by omega⟩
  have upper : E < 19 := by
    by_contra! h
    exact miss (cov E h top)
  rw [Nat.odd_iff] at even
  refine ⟨E,?_,he⟩
  by_contra! h
  apply miss
  suffices ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ 126063) ∧ (∑ d ∈ t,d) = E by
    obtain ⟨t,ht,hs⟩ := this
    exact ⟨t,fun d hdt => (ht d hdt).trans hd,hs⟩
  have cases : E=4 ∨ E=8 ∨ E=10 ∨ E=12 ∨ E=16 := by omega
  rcases cases with e|e|e|e|e <;> rw [e]
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{7,9},by decide,by decide⟩

namespace OddCertificate
def safe (m s : ℕ) : Bool :=
  let g := Nat.gcd (2*m) s
  decide (2*m ≤ s) || (18 % g != 0 && 14 % g != 0)

def test (s c w E : ℕ) : Bool :=
  (s-E)%c != 0 && (c+E)%w != 0

def last (m s lo : ℕ) : Bool :=
  let c := 2*m-s
  let w := (2*m)%c
  safe m s || decide (2*m < lo*c) ||
    (test s c w 2 && test s c w 6 && test s c w 14 && test s c w 18)

def powers (p budget : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, m, s, a => decide (10^21 ≤ m*a*budget) ||
    (f (m*a) (s*((p*a-1)/(p-1))) && powers p budget f fuel m s (a*p))

def scan (r m s : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p => decide (2*m*r ≤ (2*m-s)*p) || decide (10^21 ≤ m*p^r) ||
    ((Nat.gcd p 7420738134810 != 1 ||
       powers p (p^(r-1)) (fun a b => f a b (p+2)) 12 m s p) &&
      scan r m s f fuel (p+2))

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m, s, lo => last m s lo
  | r+1,m,s,lo => safe m s || scan (r+2) m s (search r) 900 lo

def fourth (m s : ℕ) := powers 29 (39^6) (fun a b => search 5 a b 39) 12 m s 29
def third (m s : ℕ) := powers 23 (29*39^6) fourth 12 m s 23

theorem powers_pass (p budget m s : ℕ) (hp : p.Prime)
    (f : ℕ → ℕ → Bool) (j e : ℕ) (hj : j ≤ e) (bound : m*p^e*budget < 10^21)
    {fuel : ℕ} (pass : powers p budget f fuel m s (p^j) = true) :
    f (m*p^e) (s*((p*p^e-1)/(p-1))) = true := by
  induction fuel generalizing j with
  | zero => simp [powers] at pass
  | succ fuel ih =>
    have lt : m*p^j*budget < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp.pos hj))) bound
    rw [powers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    have ok := pass.resolve_left lt.not_ge
    rcases hj.eq_or_lt with eq|le
    · subst j; exact ok.1
    · exact ih (j+1) le (by rw [pow_succ];exact ok.2)

private theorem no_small_prime {p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) :
    Nat.gcd p 7420738134810 = 1 := by
  apply Nat.Coprime.gcd_eq_one
  apply hp.coprime_iff_not_dvd.mpr
  intro dv
  change p ∣ 2*3*5*7*11*13*17*19*23*29*31*37 at dv
  simp only [hp.dvd_mul] at dv
  rcases dv with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
    have := Nat.le_of_dvd (by decide) h <;> omega

theorem scan_pass {r m s p lo : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hp39 : 39 ≤ p) (hodd : Odd p)
    (hlo : lo ≤ p) (ho : Odd lo)
    (small : (2*m-s)*p < 2*m*r) (budget : m*p^r < 10^21)
    {fuel : ℕ} (pass : scan r m s f fuel lo = true) :
    powers p (p^(r-1)) (fun a b => f a b (p+2)) 12 m s p = true := by
  induction fuel generalizing lo with
  | zero => simp [scan] at pass
  | succ fuel ih =>
    have strict := lt_of_le_of_lt (Nat.mul_le_mul_left (2*m-s) hlo) small
    have size := lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hlo r)) budget
    rw [scan,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at pass
    have step := pass.resolve_left (not_or.mpr ⟨strict.not_ge,size.not_ge⟩)
    rcases hlo.eq_or_lt with eq|lt
    · subst lo
      simpa only [no_small_prime hp hp39,bne_self_eq_false,Bool.false_or] using step.1
    · have h1 := Nat.odd_iff.mp hodd
      have h2 := Nat.odd_iff.mp ho
      exact ih (by omega) (Nat.odd_iff.mpr (by omega)) step.2


set_option maxRecDepth 4096 in
set_option maxHeartbeats 32000000 in
theorem small_pairs (a b : ℕ) (ha : 3 ≤ a) (ua : a ≤ 16) (hb : 1 ≤ b) (ub : b ≤ 8) :
    third (3^a*7^b) (((3*3^a-1)/(3-1))*((7*7^b-1)/(7-1))) = true := by
  interval_cases a <;> interval_cases b <;> decide +kernel

open Finset

theorem geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ range (e+1), p^i) = (p*p^e-1)/(p-1) := by
  have eq := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le,pow_succ'] at eq
  rw [←eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by have := hp.two_le;omega : 0 < p-1)]

def Path (n v : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,m,s,_ => n=m ∧ v=s
  | r+1,m,s,lo => s < 2*m ∧ ∃ p e : ℕ, lo ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧
    Path n v r (m*p^e) (s*((p*p^e-1)/(p-1))) (p+2)

private theorem strict_step {p m s r t w : ℕ}
    (hp : 2 ≤ p) (_ht : 0 < t) (hw : w*(p-1) ≤ p*t)
    (step : 2*(m*t)*(p+2) < s*w*(p+2) + 2*(m*t)*r) :
    2*m*p < s*p + 2*m*(r+1) := by
  by_contra! no
  have sub : p-1+1=p := by omega
  have tmp : s*w*(p-1) + 2*(m*t)*r ≤ 2*(m*t)*(p-1) := by
    nlinarith only [Nat.mul_le_mul_right t no,Nat.mul_le_mul_left s hw,
        congrArg (fun z => 2*(m*t)*z) sub]
  have bound : s*w ≤ 2*(m*t) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p-1)
    exact le_trans (Nat.le_add_right _ _) tmp
  have eq : p+2=p-1+3 := by omega
  rw [eq,mul_add,mul_add (s*w)] at step
  omega

theorem limits {n v r m s lo : ℕ} (h : Path n v r m s lo)
    (pos : 0 < lo) (ab : 2*n<v) :
    m ∣ n ∧ s ∣ v ∧ m*lo^r ≤ n ∧ 2*m*lo < s*lo+2*m*r := by
  induction r generalizing m s lo with
  | zero =>
    rw [Path] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [pow_zero,mul_one,mul_zero,add_zero]
    exact ⟨dvd_rfl,dvd_rfl,le_rfl,Nat.mul_lt_mul_of_pos_right ab pos⟩
  | succ r ih =>
    rw [Path] at h
    obtain ⟨hs,p,e,hp,pr,_,he,rest⟩ := h
    obtain ⟨hm,hd,hb,hk⟩ := ih rest (by omega)
    refine ⟨(dvd_mul_right _ _).trans hm,(dvd_mul_right _ _).trans hd,?_,?_⟩
    · rw [pow_succ',←mul_assoc]
      have he' : lo ≤ p^e := hp.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right pr.pos he))
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ he') (Nat.pow_le_pow_left (by omega) _)) hb
    · have hi := strict_step pr.two_le (pow_pos pr.pos e)
        ((Nat.div_mul_le_self _ _).trans (Nat.sub_le (p*p^e) 1)) hk
      nlinarith only [hi,Nat.mul_le_mul hs.le hp,Nat.sub_add_cancel hp,
        Nat.mul_le_mul_left (p-lo) hs.le,congrArg (fun z => s*z) (Nat.sub_add_cancel hp),
        congrArg (fun z => 2*m*z) (Nat.sub_add_cancel hp)]

theorem live {m s n E : ℕ} (hm : m ∣ n) (hs : s ∣ 2*n+E)
    (lo : s < 2*m) (he : E=2 ∨ E=6 ∨ E=14 ∨ E=18) :
    safe m s = false := by
  let g := Nat.gcd (2*m) s
  have h1 : g ∣ 2*n := (Nat.gcd_dvd_left _ _).trans (mul_dvd_mul dvd_rfl hm)
  have h2 : g ∣ 2*n+E := (Nat.gcd_dvd_right _ _).trans hs
  have div : g ∣ E := (Nat.dvd_add_right h1).mp h2
  have cases : g ∣ 18 ∨ g ∣ 14 := by
    rcases he with rfl|rfl|rfl|rfl
    · exact Or.inl (div.trans (by decide))
    · exact Or.inl (div.trans (by decide))
    · exact Or.inr div
    · exact Or.inl div
  unfold safe
  rcases cases with z|z <;> simp [g,lo.not_ge,Nat.mod_eq_zero_of_dvd z] at *

/-- For a repeated final prime, the cofactor and excess recover its
base, its geometric sum and the entire power, without an exponent search. -/
theorem repeat_recovery {b s p e E : ℕ}
    (hc : s < 2*b) (hp : 39 ≤ p) (he : 2 ≤ e) (hE : E ≤ 18)
    (h : s * (∑ i ∈ range (e+1),p^i) = 2*(b*p^e)+E) :
    let C := 2*b-s
    let W := (2*b)%C
    2*b/C = p ∧ 0 < W ∧ W ∣ C+E ∧
      1+(p-1)*((C+E)/W) = p^e := by
  intro C W
  let G := ∑ i ∈ range e,p^i
  have lo : p ≤ G := by
    have := Finset.single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ range e from mem_range.mpr he)
    rwa [pow_one] at this
  have geo : p^e + G = 1+p*G := by
    unfold G
    clear h lo he G
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith only [ih]
  have ch : C+s=2*b := Nat.sub_add_cancel hc.le
  have pos : 0 < C := Nat.sub_pos_of_lt hc
  rw [sum_range_succ] at h
  change s*(G+p^e)=2*(b*p^e)+E at h
  have key : 2*b*G=C*p*G+(C+E) := by
    have h1 := congrArg (fun z => z*(G+p^e)) ch
    have h2 := congrArg (fun z => C*z) geo
    nlinarith only [h,h1,h2]
  have lower : p*C ≤ 2*b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < G)
    rw [mul_comm p C]
    omega
  have upper : 2*b < (p+1)*C := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ G)
    have := Nat.mul_le_mul_left C lo
    nlinarith only [key,hp,hE,pos,this,show 39*C ≤ p*C from Nat.mul_le_mul_right _ hp]
  have q := Nat.div_eq_of_lt_le lower upper
  have w : W+C*p=2*b := by
    have a := Nat.mod_add_div (2*b) C
    rwa [q] at a
  have recover : W*G=C+E := by
    nlinarith only [key,congrArg (fun z => z*G) w]
  have wp : 0 < W := by
    by_contra! hw
    rw [show W=0 by omega,zero_mul] at recover
    omega
  refine ⟨q,wp,⟨G,recover.symm⟩,?_⟩
  rw [←recover,Nat.mul_div_cancel_left _ wp]
  have pp : p-1+1=p := by omega
  nlinarith only [geo,congrArg (fun z => z*G) pp]

private theorem final_test {s m p e E : ℕ} (hs : s < 2*m)
    (hp : p.Prime) (hpl : 39 ≤ p) (he : 0 < e) (hE : E ≤ 18)
    (eq : 2*(m*p^e)+E = s*((p*p^e-1)/(p-1))) :
    test s (2*m-s) (2*m%(2*m-s)) E = false := by
  rw [←geom_eq hp] at eq
  by_cases one : e=1
  · subst e
    rw [sum_range_succ,sum_range_one,pow_zero,pow_one] at eq
    have cc : 2*m-s+s=2*m := Nat.sub_add_cancel hs.le
    have ex : s-E=(2*m-s)*p := by
      have tmp : s=(2*m-s)*p+E := by nlinarith only [eq,congrArg (fun z => z*p) cc]
      omega
    simp [test,ex]
  · obtain ⟨_,_,dvd,_⟩ := repeat_recovery hs hpl (by omega : 2 ≤ e) hE eq.symm
    simp [test,Nat.mod_eq_zero_of_dvd dvd]

set_option maxHeartbeats 1000000 in
theorem complete {n E r m s lo : ℕ}
    (h : Path n (2*n+E) (r+1) m s lo)
    (hlo : 39 ≤ lo) (ho : Odd lo)
    (cap : n < 10^21) (alts : E=2 ∨ E=6 ∨ E=14 ∨ E=18)
    (ok : search r m s lo = true) : False := by
  induction r generalizing m s lo with
  | zero =>
    have hh := limits h (by omega) (by omega)
    rw [Path] at h
    obtain ⟨hs,p,e,hl,hp,_,he,sub⟩ := h
    rw [Path] at sub
    have pass := live hh.1 hh.2.1 hs alts
    have strict : ¬2*m < lo*(2*m-s) := by
      have := hh.2.2.2
      rw [Nat.mul_sub,mul_comm lo,mul_comm lo] 
      omega
    have bad := final_test hs hp (by omega) he (by omega : E ≤ 18)
      (show 2*(m*p^e)+E=s*((p*p^e-1)/(p-1)) by rw [←sub.1,sub.2])
    rw [search,last] at ok
    rcases alts with rfl|rfl|rfl|rfl <;> simp only [pass,decide_eq_false strict,
      Bool.false_or,bad,Bool.and_false,Bool.false_and,Bool.false_eq_true] at ok
  | succ r ih =>
    have hh := limits h (by omega) (by omega)
    rw [Path] at h
    obtain ⟨hs,p,e,hl,hp,po,he,sub⟩ := h
    have pass := live hh.1 hh.2.1 hs alts
    have h' : Path n (2*n+E) (r+2) m s p := by
      rw [Path]
      exact ⟨hs,p,e,le_rfl,hp,po,he,sub⟩
    have hi := limits h' hp.pos (by omega)
    have small : (2*m-s)*p < 2*m*(r+2) := by
      rw [Nat.sub_mul]
      have hmul := Nat.mul_le_mul_right p hs.le
      have := hi.2.2.2
      omega
    rw [search,pass,Bool.false_or] at ok
    have extend := scan_pass hp (by omega) po hl ho small (hi.2.2.1.trans_lt cap) ok
    have budget : m*p^e*p^(r+2-1) < 10^21 := by
      have part := (limits sub (by omega) (by omega)).2.2.1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show p ≤ p+2 by omega) (r+1))) (part.trans_lt cap)
    have powers_ok := powers_pass p (p^(r+2-1)) m s hp
      (fun a b => search r a b (p+2)) 1 e he budget (by simpa using extend)
    exact ih sub (by omega) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp po;omega)) powers_ok

theorem path_of_list {ys : List (ℕ × ℕ)} {lo m : ℕ}
    (h : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo)) (hm : 0 < m)
    (hnd : ∀ p : ℕ, p.Prime → lo ≤ p → ¬p ∣ m)
    (defi : ∀ d ∈ (m*(ys.map fun (p, e) => p ^ e).prod).properDivisors, d.Deficient) :
    let n := m*(ys.map fun (p, e) => p ^ e).prod
    Path n (∑ i ∈ n.divisors,i) ys.length m (∑ i ∈ m.divisors,i) lo := by
  induction ys generalizing lo m with
  | nil => simp [Path]
  | cons x ys ih =>
    rcases x with ⟨p,e⟩
    obtain ⟨hp,hp2,hpr,hpo,he,rest⟩ := h
    let r := (ys.map fun (p, e) => p ^ e).prod
    have ep : 1 < p^e := one_lt_pow₀ hpr.one_lt he.ne'
    have hr : 0 < r := (pow_pos (show 0 < p+2 by omega) _).trans_le (prod_lower rest)
    have more : m < m*(p^e*r) :=
      lt_mul_of_one_lt_right hm (ep.trans_le (Nat.le_mul_of_pos_right _ hr))
    change ∀ d ∈ (m*(p^e*r)).properDivisors, d.Deficient at defi
    have defm := defi m (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,more⟩)
    have low : (∑ i ∈ m.divisors,i) < 2*m := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at defm; omega
    have nd : ∀ q : ℕ, q.Prime → p+2 ≤ q → ¬ q ∣ m*p^e := by
      intro q hq hqp hd
      rcases hq.dvd_mul.mp hd with d|d
      · exact hnd q hq (by omega) d
      · have := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow d)
        omega
    rw [←mul_assoc] at defi
    have next := ih rest (by positivity) nd defi
    dsimp only at next
    have cop : m.Coprime p := Nat.coprime_comm.mp (hpr.coprime_iff_not_dvd.mpr (hnd p hpr hp))
    rw [Nat.Coprime.sum_divisors_mul (cop.pow_right e),Nat.sum_divisors_prime_pow hpr,geom_eq hpr] at next
    change Path (m*(p^e*r)) (∑ i ∈ (m*(p^e*r)).divisors,i) (ys.length+1) m
      (∑ i ∈ m.divisors,i) lo
    rw [←mul_assoc,Path]
    exact ⟨low,p,e,hp,hpr,hpo,he,next⟩

set_option maxHeartbeats 700000 in
theorem kick {a b c d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (cap : (3^a*(7^b*(23^c*29^d)))*39^6 < 10^21) :
    let m := 3^a*(7^b*(23^c*29^d))
    search 5 m (∑ i ∈ m.divisors,i) 39 = true := by
  have l7 := (pow_one 7).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 7) hb)
  have l23 := (pow_one 23).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 23) hc)
  have l29 := (pow_one 29).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 29) hd)
  have ua : a ≤ 16 := by
    by_contra! h
    have H := Nat.mul_le_mul_right (39^6) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show 17 ≤ a by omega))
      (Nat.mul_le_mul l7 (Nat.mul_le_mul l23 l29)))
    exact cap.not_ge (le_trans (by decide : 10^21 ≤ (3^17*(7*(23*29)))*39^6) H)
  have ub : b ≤ 8 := by
    by_contra! h
    have H := Nat.mul_le_mul_right (39^6) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 3) ha)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) (show 9 ≤ b by omega))
        (Nat.mul_le_mul l23 l29)))
    exact cap.not_ge (le_trans (by decide : 10^21 ≤ (3^3*(7^9*(23*29)))*39^6) H)
  have pass := small_pairs a b ha ua hb ub
  have h23 : Nat.Prime 23 := by decide
  have h29 : Nat.Prime 29 := by decide
  have cp : 3^a*7^b*23^c*(29*39^6) < 10^21 := by
    rw [←mul_assoc]
    simp only [←mul_assoc] at cap
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l29)).trans_lt cap
  have mid := powers_pass 23 (29*39^6) _ (((3*3^a-1)/(3-1))*((7*7^b-1)/(7-1))) h23 fourth 1 c hc cp (fuel:=12)
    (by simpa only [third,pow_one] using pass)
  have cq : 3^a*7^b*23^c*29^d*39^6 < 10^21 := by simpa only [mul_assoc] using cap
  have ok := powers_pass 29 (39^6) _ ((((3*3^a-1)/(3-1))*((7*7^b-1)/(7-1)))*((23*23^c-1)/(23-1))) h29 (fun x y => search 5 x y 39) 1 d hd cq (fuel:=12)
    (by simpa only [fourth,pow_one] using mid)
  have u := ((by decide : Nat.Coprime 3 7).pow_left a).pow_right b
  have v := ((((by decide : Nat.Coprime 3 23).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 23).pow_left b))).pow_right c
  have w := ((((by decide : Nat.Coprime 3 29).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 29).pow_left b)).mul_left
    ((by decide : Nat.Coprime 23 29).pow_left c)).pow_right d
  dsimp only
  simp only [←mul_assoc]
  rw [Nat.Coprime.sum_divisors_mul w,Nat.Coprime.sum_divisors_mul v,
    Nat.Coprime.sum_divisors_mul u,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),geom_eq (by decide : Nat.Prime 7),
    Nat.sum_divisors_prime_pow h23,geom_eq h23,
    Nat.sum_divisors_prime_pow h29,geom_eq h29]
  exact ok

end OddCertificate

end TenOddFactors

open TenOddFactors


set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  intro _ xs ys inp _
  obtain ⟨hx,hy,len⟩ := inp
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hx
  obtain ⟨⟨p,a⟩,xs1,⟨_,h3,ha,_⟩,hrest,rfl⟩ := hx
  obtain ⟨⟨q,b⟩,xs2,⟨_,h7,hb,_⟩,hrest,rfl⟩ := hrest
  obtain ⟨⟨r,c⟩,xs3,⟨_,h23,hc,_⟩,hrest,rfl⟩ := hrest
  obtain ⟨⟨s,d⟩,xs4,⟨_,h29,hd,_⟩,rfl,rfl⟩ := hrest
  change 3=p at h3
  change 7=q at h7
  change 23=r at h23
  change 29=s at h29
  subst p; subst q; subst r; subst s
  let m := 3^a*(7^b*(23^c*29^d))
  let n := m*(ys.map fun (p, e) => p ^ e).prod
  simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons]
  have factor : 3^a*(7^b*(23^c*(29^d*(ys.map fun (p, e) => p ^ e).prod)))=n := by
    unfold n m; simp only [mul_assoc]
  rw [factor]
  change n < 10^21 → n.Weird → (∀ u ∈ n.properDivisors, u.Deficient) → False
  intro cap hw defi
  obtain ⟨ml,md,base⟩ := core ha hb hc hd
  change 126063 ≤ m at ml
  have sh : ∀ t : ℕ, t.Prime → t ∣ m → t < 39 ∧ (t ∣ 126063 ∨ 39 ≤ t) := by
    intro t ht dvd
    unfold m at dvd
    rw [ht.dvd_mul,ht.dvd_mul,ht.dvd_mul] at dvd
    rcases dvd with h|h|h|h
    · rw [(Nat.prime_dvd_prime_iff_eq ht (by decide : Nat.Prime 3)).mp (ht.dvd_of_dvd_pow h)]
      decide
    · rw [(Nat.prime_dvd_prime_iff_eq ht (by decide : Nat.Prime 7)).mp (ht.dvd_of_dvd_pow h)]
      decide
    · rw [(Nat.prime_dvd_prime_iff_eq ht (by decide : Nat.Prime 23)).mp (ht.dvd_of_dvd_pow h)]
      decide
    · rw [(Nat.prime_dvd_prime_iff_eq ht (by decide : Nat.Prime 29)).mp (ht.dvd_of_dvd_pow h)]
      decide
  have floor : 126063*39^(6-ys.length) ≤ m := by simpa [len] using ml
  have nd : ∀ t : ℕ, t.Prime → 39 ≤ t → ¬ t ∣ m :=
    fun t ht hlt h => hlt.not_gt (sh t ht h).1
  obtain ⟨cov,par⟩ := cover_tail (ys:=ys) hy (by decide) len.le floor nd base cap
  have even : ¬ Odd (∑ i ∈ n.divisors,i) := by
    intro odd
    have ge : m*39^(2*ys.length) ≤ n := (par odd).2
    rw [len] at ge
    have gt := Nat.mul_le_mul_right (39^(2*6)) ml
    exact cap.not_ge (le_trans (by decide : 10^21 ≤ 126063*39^(2*6)) (gt.trans ge))
  have lower := prod_lower (ys:=ys) hy
  rw [len] at lower
  have core_cap : m*39^6 < 10^21 := (Nat.mul_le_mul_left m lower).trans_lt cap
  have np : 0 < n := (show 0 < m*39^6 by positivity).trans_le (Nat.mul_le_mul_left m lower)
  have one : ∃ P : ℕ, P.Prime ∧ 39 ≤ P ∧ P ∣ n := by
    cases ys with
    | nil => simp at len
    | cons x ys =>
      obtain ⟨P,e⟩ := x
      obtain ⟨hl,_,hp,_,he,_⟩ := hy
      refine ⟨P,hp,hl,?_⟩
      unfold n
      simp only [List.map_cons,List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self P he.ne') _) _
  obtain ⟨P,pp,pl,pd⟩ := one
  have low := small_excess np pp pl pd defi
  obtain ⟨E,alts,hE⟩ := gap np (dvd_mul_of_dvd_left md _) hw even cov low
  have path := OddCertificate.path_of_list (ys:=ys) hy (by omega : 0 < m) nd defi
  change OddCertificate.Path n (∑ i ∈ n.divisors,i) ys.length m (∑ i ∈ m.divisors,i) 39 at path
  rw [hE,len] at path
  have ok := OddCertificate.kick ha hb hc hd core_cap
  exact OddCertificate.complete (r:=5) path (by decide) (by decide) cap alts ok
