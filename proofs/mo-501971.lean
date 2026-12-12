import OMAStatements.S_mo_501971
import Mathlib

open OMA.S_mo_501971
open scoped BigOperators

namespace OMA.P_mo_501971

lemma fold_sum {N : Nat} (f : Fin N → Int) :
    (List.finRange N).foldl (fun a j => a + f j) 0 = ∑ j, f j := by
  have aux (l : List (Fin N)) (a : Int) :
      l.foldl (fun b j => b + f j) a = a + (l.map f).sum := by
    induction l generalizing a with
    | nil => simp
    | cons j l ih => simp [ih, add_assoc]
  rw [aux, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

lemma pair_sum {N : Nat} (f g : Fin N → ℚ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

lemma cov {N : Nat} (w x y : Fin N → ℚ) :
    2 * ((∑ i, w i * (x i * y i)) * (∑ i, w i) -
      (∑ i, w i * x i) * (∑ i, w i * y i)) =
        ∑ i, ∑ j, w i * w j * ((x i - x j) * (y i - y j)) := by
  let f : Fin N → Fin N → ℚ := fun i j => w i * (x i * y i) * w j - (w i * x i) * (w j * y j)
  have hf : (∑ i, ∑ j, f i j) =
      (∑ i, w i * (x i * y i)) * (∑ i, w i) -
        (∑ i, w i * x i) * (∑ i, w i * y i) := by
    simp only [f, Finset.sum_sub_distrib, ← pair_sum]
  rw [← hf, two_mul]
  nth_rw 2 [show (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i from Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [f]
  ring

lemma tilt {N : Nat} (w x y : Fin N → ℚ) (hw : ∀ j, 0 ≤ w j)
    (hxy : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) :
    (∑ i, w i * x i) * (∑ i, w i * y i) ≤
      (∑ i, w i * (x i * y i)) * (∑ i, w i) := by
  have h := cov w x y
  have h' : 0 ≤ ∑ i, ∑ j, w i * w j * ((x i - x j) * (y i - y j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (hxy i j)
  linarith

lemma scaled {N R : Nat} (r a : Fin N → Nat) (hr : ∀ j, r j ≤ R) (p q : Nat) (hq : 0 < q) :
    let s : ℚ := (p : ℚ) / q
    let C : ℚ := (q : ℚ) ^ (2 * R)
    let w := fun j => (a j : ℚ) * s ^ (2 * r j)
    (knNormSq N r a R p q : ℚ) = C * (∑ j, w j) ∧
    (knMomentNum N r a R p q : ℚ) = C * (∑ j, w j * (r j : ℚ)) ∧
    (knSecondNum N r a R p q : ℚ) = C * (∑ j, w j * ((r j : ℚ) * r j)) := by
  dsimp
  have hw j : (wTerm r a R p q j : ℚ) =
      (q : ℚ) ^ (2 * R) * ((a j : ℚ) * ((p : ℚ) / q) ^ (2 * r j)) := by
    unfold wTerm
    push_cast
    have he : 2 * R = 2 * (R - r j) + 2 * r j := by have := hr j; omega
    rw [he, pow_add, div_pow]
    have hq' : (q : ℚ) ≠ 0 := by positivity
    field_simp
    <;> ring
  simp only [knNormSq, knMomentNum, knSecondNum, fold_sum, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, hw, Finset.mul_sum]
  exact ⟨trivial, Finset.sum_congr rfl (fun j _ => by ring), Finset.sum_congr rfl (fun j _ => by ring)⟩

end OMA.P_mo_501971

open OMA.P_mo_501971

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  constructor
  · intro N R r a hr ha
    let x := fun j : Fin N => (r j : ℚ)
    let w := fun (s : ℚ) (j : Fin N) => (a j : ℚ) * s ^ (2 * r j)
    have wn {s : ℚ} (hs : 0 ≤ s) (j : Fin N) : 0 ≤ w s j := by dsimp [w]; positivity
    have wp {s : ℚ} (hs : 0 < s) {j : Fin N} (hj : 0 < a j) : 0 < w s j := by
      dsimp [w]; positivity
    have wz {s : ℚ} {j : Fin N} (hj : ¬ 0 < a j) : w s j = 0 := by
      have h : a j = 0 := by omega
      simp [w, h]
    have sc p q hq :
        (knNormSq N r a R p q : ℚ) = (q : ℚ)^(2*R) * (∑ j, w (p / (q : ℚ)) j) ∧
        (knMomentNum N r a R p q : ℚ) = (q : ℚ)^(2*R) * (∑ j, w (p / (q : ℚ)) j * x j) ∧
        (knSecondNum N r a R p q : ℚ) = (q : ℚ)^(2*R) * (∑ j, w (p / (q : ℚ)) j * (x j * x j)) :=
      scaled r a hr p q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hp hq
      obtain ⟨hn, hm, hk⟩ := sc p q hq
      let s : ℚ := p / (q : ℚ)
      change _ = _ * (∑ j, w s j) at hn
      change _ = _ * (∑ j, w s j * x j) at hm
      change _ = _ * (∑ j, w s j * (x j * x j)) at hk
      have hs : 0 < s := by dsimp [s]; positivity
      have hc : 0 < (q : ℚ)^(2*R) := by positivity
      have hnon i j : 0 ≤ w s i * w s j * ((x i - x j) * (x i - x j)) :=
        mul_nonneg (mul_nonneg (wn hs.le _) (wn hs.le _)) (mul_self_nonneg _)
      have hv := cov (w s) x x
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := ha
        have hsum := (wp hs hj).trans_le (Finset.single_le_sum (fun k _ => wn hs.le k) (Finset.mem_univ j))
        exact_mod_cast (show 0 < (knNormSq N r a R p q : ℚ) by rw [hn]; exact mul_pos hc hsum)
      · have ht := tilt (w s) x x (wn hs.le) (fun i j => mul_self_nonneg _)
        have he : (knMomentNum N r a R p q : ℚ) * knMomentNum N r a R p q ≤
            (knSecondNum N r a R p q : ℚ) * knNormSq N r a R p q := by
          rw [hm, hk, hn]
          simp only [mul_mul_mul_comm ((q : ℚ)^(2*R)) _ ((q : ℚ)^(2*R))]
          exact mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le hc.le)
        exact_mod_cast he
      · have he :
            (knMomentNum N r a R p q : ℚ) * knMomentNum N r a R p q =
              (knSecondNum N r a R p q : ℚ) * knNormSq N r a R p q ↔
            (∑ j, w s j * x j) * (∑ j, w s j * x j) =
              (∑ j, w s j * (x j * x j)) * (∑ j, w s j) := by
          rw [hm, hk, hn]
          simp only [mul_mul_mul_comm ((q : ℚ)^(2*R)) _ ((q : ℚ)^(2*R))]
          exact mul_right_inj' (mul_pos hc hc).ne'
        rw [← Int.cast_inj (α := ℚ)]
        push_cast
        rw [he]
        constructor
        · intro h i j hi hj
          have hz : (∑ i, ∑ j, w s i * w s j * ((x i - x j) * (x i - x j))) = 0 := by linarith
          have hrow := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => Finset.sum_nonneg fun j _ => hnon i j)).mp hz i (Finset.mem_univ i)
          have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon i j)).mp hrow j (Finset.mem_univ j)
          have hx : x i = x j := by
            rcases mul_eq_zero.mp hij with h | h
            · exact ((mul_pos (wp hs hi) (wp hs hj)).ne' h).elim
            · rcases mul_eq_zero.mp h with h | h <;> linarith
          dsimp [x] at hx
          exact_mod_cast hx
        · intro h
          have hz : (∑ i, ∑ j, w s i * w s j * ((x i - x j) * (x i - x j))) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            apply Finset.sum_eq_zero
            intro j _
            by_cases hi : 0 < a i
            · by_cases hj : 0 < a j
              · simp [x, h i j hi hj]
              · simp [wz hj]
            · simp [wz hi]
          linarith
    · intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ h
      obtain ⟨hn₁, hm₁, _⟩ := sc p₁ q₁ hq₁
      obtain ⟨hn₂, hm₂, _⟩ := sc p₂ q₂ hq₂
      let s : ℚ := p₁ / (q₁ : ℚ)
      let t : ℚ := p₂ / (q₂ : ℚ)
      let u := t / s
      let y := fun j : Fin N => u ^ (2 * r j)
      have hs : 0 < s := by dsimp [s]; positivity
      have hu : 1 ≤ u := (one_le_div₀ hs).mpr <|
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h)
      have hy i j (hij : r i ≤ r j) : y i ≤ y j := pow_le_pow_right₀ hu (by omega)
      have ht := tilt (w s) x y (wn hs.le) (fun i j => by
        rcases le_total (r i) (r j) with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by dsimp [x]; exact_mod_cast h)) (sub_nonpos.mpr (hy i j h))
        · exact mul_nonneg (sub_nonneg.mpr (by dsimp [x]; exact_mod_cast h)) (sub_nonneg.mpr (hy j i h)))
      have hw j : w t j = w s j * y j := by
        have hst : s * u = t := by dsimp [u]; field_simp
        conv_lhs => rw [← hst]
        simp only [w, y, mul_pow, mul_assoc]
      have hv j : w t j * x j = w s j * (x j * y j) := by rw [hw]; ring
      have hmono : (∑ j, w s j * x j) * (∑ j, w t j) ≤ (∑ j, w t j * x j) * (∑ j, w s j) := by
        simp_rw [hv]
        rw [Finset.sum_congr rfl (fun j _ => hw j)]
        exact ht
      have he : (knMomentNum N r a R p₁ q₁ : ℚ) * knNormSq N r a R p₂ q₂ ≤
          (knMomentNum N r a R p₂ q₂ : ℚ) * knNormSq N r a R p₁ q₁ := by
        rw [hm₁, hn₂, hm₂, hn₁]
        rw [mul_mul_mul_comm ((q₁ : ℚ)^(2*R)), mul_mul_mul_comm ((q₂ : ℚ)^(2*R)),
          mul_comm ((q₂ : ℚ)^(2*R)) ((q₁ : ℚ)^(2*R))]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      exact_mod_cast he
    · intro r₀ h p q hp hq
      obtain ⟨hn, hm, _⟩ := sc p q hq
      have he : (knMomentNum N r a R p q : ℚ) = (r₀ : ℚ) * knNormSq N r a R p q := by
        rw [hm, hn, mul_left_comm (r₀ : ℚ), Finset.mul_sum _ _ (r₀ : ℚ)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < a i
        · simp [x, h i hi, mul_comm]
        · simp [wz hi]
      have he' : knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q := by exact_mod_cast he
      exact ⟨he', by rw [he', neg_mul]⟩
    · intro m hm₀ hmin
      constructor
      · intro p q hp hq
        obtain ⟨hn, hm, _⟩ := sc p q hq
        have he : (m : ℚ) * knNormSq N r a R p q ≤ (knMomentNum N r a R p q : ℚ) := by
          rw [hn, hm, mul_left_comm (m : ℚ), Finset.mul_sum _ _ (m : ℚ)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro j _
          rw [mul_comm (m : ℚ)]
          by_cases hj : 0 < a j
          · exact mul_le_mul_of_nonneg_left (by dsimp [x]; exact_mod_cast hm₀ j hj)
              (wn (show 0 ≤ (p : ℚ) / q by positivity) j)
          · simp [wz hj]
        exact_mod_cast he
      · intro e₁ e₂ he₁ he₂
        let B : Nat := ∑ j, r j * a j
        refine ⟨e₂ * B + 1, by omega, ?_⟩
        intro p q hp hq hpq
        let s : ℚ := p / (q : ℚ)
        have hs : 0 < s := by dsimp [s]; positivity
        have hB : (B : ℚ) = ∑ j, x j * (a j : ℚ) := by simp [B, x]
        have hd : s * ((e₂ : ℚ) * B + 1) < 1 := by
          dsimp [s]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
          exact_mod_cast hpq
        have hsb : (e₂ : ℚ) * B * s < 1 := by nlinarith
        have hs₁ : s ≤ 1 := by
          have hnon : 0 ≤ (e₂ : ℚ) * B * s := by positivity
          nlinarith
        have hb j : w s j * (x j - m) ≤ x j * (a j : ℚ) * (s ^ (2*m) * s) := by
          by_cases hj : 0 < a j
          · rcases (hm₀ j hj).eq_or_lt with he | he
            · simp only [x, ← he, sub_self, mul_zero]
              positivity
            · have hpow : s ^ (2 * r j) ≤ s ^ (2*m) * s := by
                rw [← pow_succ]
                apply pow_le_pow_of_le_one hs.le hs₁
                omega
              dsimp [w]
              calc
                _ ≤ (a j : ℚ) * s ^ (2 * r j) * x j :=
                  mul_le_mul_of_nonneg_left (by simp) (by positivity)
                _ = x j * (a j : ℚ) * s ^ (2 * r j) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [x]; positivity)
          · rw [wz hj, zero_mul]
            dsimp [x]
            positivity
        have hsum : (∑ j, w s j * x j) - (m : ℚ) * (∑ j, w s j) ≤ (B : ℚ) * (s ^ (2*m) * s) := by
          rw [hB, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum
          intro j _
          rw [mul_comm (m : ℚ), ← mul_sub]
          exact hb j
        obtain ⟨k, hk, hkm⟩ := hmin
        have hlow : s ^ (2*m) ≤ ∑ j, w s j := by
          refine le_trans ?_ (Finset.single_le_sum (fun j _ => wn hs.le j) (Finset.mem_univ k))
          change s ^ (2*m) ≤ (a k : ℚ) * s ^ (2 * r k)
          rw [hkm]
          have ha' : (1 : ℚ) ≤ a k := by exact_mod_cast hk
          simpa using mul_le_mul_of_nonneg_right ha' (pow_nonneg hs.le (2*m))
        have hfin : (e₂ : ℚ) * ((∑ j, w s j * x j) - (m : ℚ) * (∑ j, w s j)) <
            (e₁ : ℚ) * (∑ j, w s j) := by
          calc
            _ ≤ (e₂ : ℚ) * ((B : ℚ) * (s ^ (2*m) * s)) := mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = ((e₂ : ℚ) * B * s) * s ^ (2*m) := by ring
            _ < 1 * s ^ (2*m) := mul_lt_mul_of_pos_right hsb (by positivity)
            _ ≤ _ := by
              apply mul_le_mul (by exact_mod_cast he₁) hlow (by positivity) (by positivity)
        obtain ⟨hn, hm, _⟩ := sc p q hq
        have he : (e₂ : ℚ) * ((knMomentNum N r a R p q : ℚ) -
            (m : ℚ) * knNormSq N r a R p q) < (e₁ : ℚ) * knNormSq N r a R p q := by
          rw [hm, hn]
          rw [mul_left_comm (m : ℚ), ← mul_sub, mul_left_comm (e₂ : ℚ), mul_left_comm (e₁ : ℚ)]
          exact mul_lt_mul_of_pos_left hfin (by positivity)
        exact_mod_cast he
  · intro M n I vol S H hadd hmul hone
    have hn : 0 < factNat n := by induction n with
      | zero => decide
      | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih
    have hconst (c : Int) : I (fun _ => c) = c * vol := by
      simpa only [mul_one, hone] using hmul c (fun _ => 1)
    have hz : I (fun x => vol * S x - I S) = 0 := by
      simp only [sub_eq_add_neg]
      rw [hadd, hmul, hconst]
      ring
    have hshift (c : Int) : futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
      unfold futakiNum
      simp only [add_mul]
      rw [hadd, hmul, hz, mul_zero, add_zero]
    refine ⟨hn, hz, hshift, ?_, ?_⟩
    · intro cr ci F hF
      rw [hshift, hF]
      simp [futakiNum, hmul, hz]
    · intro c hc
      have hS : S = fun _ => c := funext hc
      subst S
      have hzero : I (fun _ => 0) = 0 := by rw [hconst, zero_mul]
      simp [futakiNum, hconst, mul_comm vol c, hzero]
