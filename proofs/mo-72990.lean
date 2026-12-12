import OMAStatements.S_mo_72990

namespace OMA.P_mo_72990

open OMA.S_mo_72990

private theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin, sumFin_zero n]
      omega

private theorem sumFin_congr :
    ∀ (n : Nat) (f g : Fin n → Int), (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [sumFin_congr n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFin_add :
    ∀ (n : Nat) (f g : Fin n → Int),
      sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin, sumFin_add n]
      omega

private theorem sumFin_sub :
    ∀ (n : Nat) (f g : Fin n → Int),
      sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin, sumFin_sub n]
      omega

private theorem sumFin_smul (c : Int) :
    ∀ (n : Nat) (f : Fin n → Int),
      sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
      simp only [sumFin, sumFin_smul c n]
      grind

private theorem sumFin_single :
    ∀ (n : Nat) (k : Fin n) (c : Int),
      sumFin n (fun i => if i.val = k.val then c else 0) = c
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, c => by
      simp only [sumFin]
      by_cases hk : k.val = n
      · have h1 : sumFin n (fun i : Fin n => if i.val = k.val then c else 0) = 0 := by
          rw [sumFin_congr n _ (fun _ => 0)]
          · exact sumFin_zero n
          · intro i
            have hne : i.val ≠ k.val := by omega
            simp [hne]
        rw [h1]
        have h2 : n = k.val := hk.symm
        simp [h2]
      · have hlt : k.val < n := by omega
        have h1 := sumFin_single n ⟨k.val, hlt⟩ c
        have h2 : ¬ (n = k.val) := by omega
        simp [h1, h2]

private theorem sumFin_sq_nonneg :
    ∀ (n : Nat) (f : Fin n → Int), 0 ≤ sumFin n (fun i => f i * f i)
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
      simp only [sumFin]
      have h1 := sumFin_sq_nonneg n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ := by
        by_cases h : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩
        · exact Int.mul_nonneg h h
        · have hn : 0 ≤ -f ⟨n, Nat.lt_succ_self n⟩ := by omega
          have heq : f ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ =
              (-f ⟨n, Nat.lt_succ_self n⟩) * (-f ⟨n, Nat.lt_succ_self n⟩) := by grind
          rw [heq]
          exact Int.mul_nonneg hn hn
      omega

private theorem sumFin_sq_ge_term :
    ∀ (n : Nat) (f : Fin n → Int) (k : Fin n),
      f k * f k ≤ sumFin n (fun i => f i * f i)
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k => by
      simp only [sumFin]
      by_cases hk : k.val = n
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        rw [hkeq]
        have h1 := sumFin_sq_nonneg n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        omega
      · have hlt : k.val < n := by omega
        have h1 := sumFin_sq_ge_term n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩
        have hkeq : (⟨k.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k := Fin.ext rfl
        rw [hkeq] at h1
        have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ := by
          by_cases h : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩
          · exact Int.mul_nonneg h h
          · have hn : 0 ≤ -f ⟨n, Nat.lt_succ_self n⟩ := by omega
            have heq : f ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ =
                (-f ⟨n, Nat.lt_succ_self n⟩) * (-f ⟨n, Nat.lt_succ_self n⟩) := by grind
            rw [heq]
            exact Int.mul_nonneg hn hn
        omega

private theorem bilin_symm {p q : Nat} (u v : LatVec p q) :
    bilin u v = bilin v u := by
  unfold bilin
  rw [sumFin_congr p (fun i => u.1 i * v.1 i) (fun i => v.1 i * u.1 i) (fun i => by grind),
      sumFin_congr q (fun j => u.2 j * v.2 j) (fun j => v.2 j * u.2 j) (fun j => by grind)]

private theorem bilin_sub_left {p q : Nat} (u v w : LatVec p q) :
    bilin (vecSub u v) w = bilin u w - bilin v w := by
  unfold bilin vecSub
  rw [sumFin_congr p (fun i => (u.1 i - v.1 i) * w.1 i)
        (fun i => u.1 i * w.1 i - v.1 i * w.1 i) (fun i => by grind),
      sumFin_congr q (fun j => (u.2 j - v.2 j) * w.2 j)
        (fun j => u.2 j * w.2 j - v.2 j * w.2 j) (fun j => by grind),
      sumFin_sub, sumFin_sub]
  omega

private theorem bilin_sub_right {p q : Nat} (u v w : LatVec p q) :
    bilin u (vecSub v w) = bilin u v - bilin u w := by
  rw [bilin_symm, bilin_sub_left, bilin_symm v u, bilin_symm w u]

private theorem bilin_smul_left {p q : Nat} (c : Int) (u v : LatVec p q) :
    bilin (vecSmul c u) v = c * bilin u v := by
  unfold bilin vecSmul
  rw [sumFin_congr p (fun i => c * u.1 i * v.1 i) (fun i => c * (u.1 i * v.1 i)) (fun i => by grind),
      sumFin_congr q (fun j => c * u.2 j * v.2 j) (fun j => c * (u.2 j * v.2 j)) (fun j => by grind),
      sumFin_smul, sumFin_smul]
  grind

private theorem bilin_smul_right {p q : Nat} (c : Int) (u v : LatVec p q) :
    bilin u (vecSmul c v) = c * bilin u v := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

private theorem refl_part (p q : Nat) (r u v : LatVec p q) (hr : isUnitRoot r) :
    refl r (refl r v) = v ∧
    bilin (refl r u) (refl r v) = bilin u v ∧
    quad (refl r v) = quad v ∧
    refl r r = vecNeg r ∧
    (refl r v = v ↔ bilin v r = 0) := by
  have hqr2 : quad r * quad r = 1 := by
    rcases hr with h | h <;> rw [h] <;> rfl
  have hbr : bilin (refl r v) r = -bilin v r := by
    unfold refl
    rw [bilin_sub_left, bilin_smul_left]
    change bilin v r - 2 * quad r * bilin v r * quad r = -bilin v r
    grind
  have hinv : refl r (refl r v) = v := by
    rw [refl, hbr]
    unfold refl
    apply Prod.ext <;> funext i <;> simp only [vecSub, vecSmul] <;> grind
  have hiso_gen : ∀ (x y : LatVec p q), bilin (refl r x) (refl r y) = bilin x y := by
    intro x y
    unfold refl
    rw [bilin_sub_left, bilin_sub_right, bilin_sub_right,
        bilin_smul_left, bilin_smul_left, bilin_smul_right, bilin_smul_right]
    have hrr : bilin r r = quad r := rfl
    rw [hrr, bilin_symm r y]
    grind
  have hiso : bilin (refl r u) (refl r v) = bilin u v := hiso_gen u v
  have hquad : quad (refl r v) = quad v := hiso_gen v v
  have hneg : refl r r = vecNeg r := by
    unfold refl
    apply Prod.ext <;> funext i <;> simp only [vecSub, vecSmul, vecNeg]
    · change r.1 i - 2 * quad r * quad r * r.1 i = -r.1 i
      grind
    · change r.2 i - 2 * quad r * quad r * r.2 i = -r.2 i
      grind
  have hfix : refl r v = v ↔ bilin v r = 0 := by
    constructor
    · intro h
      rw [h] at hbr
      omega
    · intro h
      unfold refl
      rw [h]
      apply Prod.ext <;> funext i <;> simp only [vecSub, vecSmul] <;> grind
  exact ⟨hinv, hiso, hquad, hneg, hfix⟩

private theorem bilin_posBasis {p q : Nat} (v : LatVec p q) (k : Fin p) :
    bilin v (posBasis k) = v.1 k := by
  unfold bilin posBasis
  have h1 : sumFin p (fun i => v.1 i * if i.val = k.val then 1 else 0) = v.1 k := by
    rw [sumFin_congr p _ (fun i => if i.val = k.val then v.1 k else 0)]
    · exact sumFin_single p k (v.1 k)
    · intro i
      by_cases hi : i.val = k.val
      · have heq : i = k := Fin.ext hi
        subst heq
        simp
      · simp [hi]
  have h2 : sumFin q (fun j => v.2 j * 0) = 0 := by
    rw [sumFin_congr q _ (fun _ => 0) (fun j => by grind)]
    exact sumFin_zero q
  rw [h1, h2]
  omega

private theorem bilin_negBasis {p q : Nat} (v : LatVec p q) (k : Fin q) :
    bilin v (negBasis k) = -v.2 k := by
  unfold bilin negBasis
  have h1 : sumFin p (fun i => v.1 i * 0) = 0 := by
    rw [sumFin_congr p _ (fun _ => 0) (fun i => by grind)]
    exact sumFin_zero p
  have h2 : sumFin q (fun j => v.2 j * if j.val = k.val then 1 else 0) = v.2 k := by
    rw [sumFin_congr q _ (fun j => if j.val = k.val then v.2 k else 0)]
    · exact sumFin_single q k (v.2 k)
    · intro j
      by_cases hj : j.val = k.val
      · have heq : j = k := Fin.ext hj
        subst heq
        simp
      · simp [hj]
  rw [h1, h2]
  omega

private theorem quad_posBasis {p q : Nat} (k : Fin p) :
    quad (posBasis (q := q) k) = 1 := by
  unfold quad
  rw [bilin_posBasis]
  simp [posBasis]

private theorem quad_negBasis {p q : Nat} (k : Fin q) :
    quad (negBasis (p := p) k) = -1 := by
  unfold quad
  rw [bilin_negBasis]
  simp [negBasis]

private theorem sumFin_two_terms (n : Nat) (k1 k2 : Fin n) (hne : k1.val ≠ k2.val)
    (c1 c2 : Int) :
    sumFin n (fun i => if i.val = k1.val then c1 else if i.val = k2.val then c2 else 0) =
      c1 + c2 := by
  rw [sumFin_congr n _ (fun i =>
        (if i.val = k1.val then c1 else 0) + (if i.val = k2.val then c2 else 0))]
  · rw [sumFin_add, sumFin_single, sumFin_single]
  · intro i
    by_cases h1 : i.val = k1.val
    · have h2 : ¬ (i.val = k2.val) := by omega
      rw [if_pos h1, if_neg h2]
      omega
    · by_cases h2 : i.val = k2.val
      · rw [if_neg h1, if_pos h2]
        omega
      · rw [if_neg h1, if_neg h2, if_neg h1]; rfl

private def repPair {p q : Nat} (r2 r1 : LatVec p q) : Nat → List (LatVec p q)
  | 0 => []
  | n + 1 => r2 :: r1 :: repPair r2 r1 n

private theorem isReflWord_repPair {p q : Nat} (r2 r1 : LatVec p q)
    (h2 : isUnitRoot r2) (h1 : isUnitRoot r1) :
    ∀ n, isReflWord (repPair r2 r1 n)
  | 0 => trivial
  | n + 1 => ⟨h2, h1, isReflWord_repPair r2 r1 h2 h1 n⟩

private theorem applyReflWord_fix {p q : Nat} (r2 r1 v : LatVec p q)
    (h1 : refl r1 v = v) (h2 : refl r2 v = v) :
    ∀ n, applyReflWord (repPair r2 r1 n) v = v
  | 0 => rfl
  | n + 1 => by
      simp only [repPair, applyReflWord, applyReflWord_fix r2 r1 v h1 h2 n, h1, h2]

private theorem quad_applyReflWord {p q : Nat} :
    ∀ (w : List (LatVec p q)) (v : LatVec p q),
      isReflWord w → quad (applyReflWord w v) = quad v
  | [], _, _ => rfl
  | r :: rs, v, ⟨hr, hrs⟩ => by
      simp only [applyReflWord]
      rw [(refl_part p q r (applyReflWord rs v) (applyReflWord rs v) hr).2.2.1,
          quad_applyReflWord rs v hrs]

private theorem sq_nat_inj (m n : Nat)
    (h : 2 * (m : Int) * (m : Int) + 1 = 2 * (n : Int) * (n : Int) + 1) :
    m = n := by
  have hsq : (m : Int) * (m : Int) = (n : Int) * (n : Int) := by grind
  have hfac : ((m : Int) - (n : Int)) * ((m : Int) + (n : Int)) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2 <;> omega

private theorem pos_quadric_infinite (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let e0 : LatVec p q := posBasis ⟨0, by omega⟩
    let e1 : LatVec p q := posBasis ⟨1, by omega⟩
    quad e0 = 1 ∧ quad e1 = 1 ∧
    ∃ (w : Nat → List (LatVec p q)),
      (∀ n, isReflWord (w n) ∧
        applyReflWord (w n) e0 = e0 ∧
        quad (applyReflWord (w n) e1) = 1 ∧
        (applyReflWord (w n) e1).1 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
      (∀ m n, applyReflWord (w m) e1 = applyReflWord (w n) e1 → m = n) := by
  intro e0 e1
  refine ⟨quad_posBasis _, quad_posBasis _, ?_⟩
  let r1 : LatVec p q := negBasis ⟨0, by omega⟩
  let r2 : LatVec p q :=
    (fun i => if i.val = 1 then 1 else 0,
     fun j => if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
  have hr1_q : quad r1 = -1 := quad_negBasis _
  have hr2_q : quad r2 = -1 := by
    unfold quad bilin
    have hpos : sumFin p (fun i => r2.1 i * r2.1 i) = 1 := by
      rw [sumFin_congr p _ (fun i => if i.val = 1 then 1 else 0)]
      · exact sumFin_single p ⟨1, by omega⟩ 1
      · intro i; simp only [r2]; split <;> simp
    have hneg : sumFin q (fun j => r2.2 j * r2.2 j) = 2 := by
      rw [sumFin_congr q _ (fun j => if j.val = 0 then 1 else if j.val = 1 then 1 else 0)]
      · exact sumFin_two_terms q ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) 1 1
      · intro j
        simp only [r2]
        by_cases h0 : j.val = 0
        · simp [h0]
        · by_cases h1 : j.val = 1
          · rw [if_neg h0, if_pos h1]; rfl
          · rw [if_neg h0, if_neg h1]; rfl
    rw [hpos, hneg]
    omega
  have hr1 : isUnitRoot r1 := Or.inr hr1_q
  have hr2 : isUnitRoot r2 := Or.inr hr2_q
  have hfix1 : refl r1 e0 = e0 := by
    rw [(refl_part p q r1 e0 e0 hr1).2.2.2.2, bilin_negBasis]
    simp [e0, posBasis]
  have hfix2 : refl r2 e0 = e0 := by
    rw [(refl_part p q r2 e0 e0 hr2).2.2.2.2, bilin_symm, bilin_posBasis]
    simp [r2]
  have horbit : ∀ (n : Nat),
      applyReflWord (repPair r2 r1 n) e1 =
        (fun i => if i.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0,
         fun j => if j.val = 0 then 2 * (n : Int)
                  else if j.val = 1 then 2 * (n : Int) * (n : Int) else 0) := by
    intro n
    induction n with
    | zero =>
        apply Prod.ext <;> funext i
        · simp [repPair, applyReflWord, e1, posBasis]
        · simp [repPair, applyReflWord, e1, posBasis]
    | succ n ih =>
        simp only [repPair, applyReflWord, ih]
        let v : LatVec p q :=
          (fun i => if i.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0,
           fun j => if j.val = 0 then 2 * (n : Int)
                    else if j.val = 1 then 2 * (n : Int) * (n : Int) else 0)
        have hstep1 : refl r1 v =
            (fun i => if i.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0,
             fun j => if j.val = 0 then -(2 * (n : Int))
                      else if j.val = 1 then 2 * (n : Int) * (n : Int) else 0) := by
          unfold refl
          rw [hr1_q, bilin_negBasis]
          apply Prod.ext <;> funext i
          · simp only [vecSub, vecSmul, r1, negBasis, v]
            grind
          · simp only [vecSub, vecSmul, r1, negBasis, v]
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceIte]
              grind
            · simp only [h0, ↓reduceIte]
              grind
        change refl r2 (refl r1 v) = _
        rw [hstep1]
        let u : LatVec p q :=
          (fun i => if i.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0,
           fun j => if j.val = 0 then -(2 * (n : Int))
                    else if j.val = 1 then 2 * (n : Int) * (n : Int) else 0)
        have hbu : bilin u r2 = 2 * (n : Int) + 1 := by
          unfold bilin
          have hp1 : sumFin p (fun i => u.1 i * r2.1 i) = 2 * (n : Int) * (n : Int) + 1 := by
            rw [sumFin_congr p _ (fun i => if i.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0)]
            · exact sumFin_single p ⟨1, by omega⟩ _
            · intro i; simp only [u, r2]; split <;> grind
          have hq1 : sumFin q (fun j => u.2 j * r2.2 j) =
              -(2 * (n : Int)) + 2 * (n : Int) * (n : Int) := by
            rw [sumFin_congr q _ (fun j =>
                  if j.val = 0 then -(2 * (n : Int))
                  else if j.val = 1 then 2 * (n : Int) * (n : Int) else 0)]
            · exact sumFin_two_terms q ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) _ _
            · intro j
              simp only [u, r2]
              by_cases h0 : j.val = 0
              · simp [h0]
              · by_cases h1 : j.val = 1
                · rw [if_neg h0, if_pos h1]; grind
                · rw [if_neg h0, if_neg h1]; grind
          rw [hp1, hq1]
          omega
        change refl r2 u = _
        unfold refl
        rw [hr2_q, hbu]
        apply Prod.ext <;> funext i
        · simp only [vecSub, vecSmul, u, r2]
          by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceIte]
            grind
          · simp only [h1, ↓reduceIte]
            grind
        · simp only [vecSub, vecSmul, u, r2]
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte]
            grind
          · by_cases h1 : i.val = 1
            · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
              grind
            · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
              grind
  refine ⟨repPair r2 r1, ?_, ?_⟩
  · intro n
    have hw := isReflWord_repPair r2 r1 hr2 hr1 n
    refine ⟨hw, applyReflWord_fix r2 r1 e0 hfix1 hfix2 n, ?_, ?_⟩
    · rw [quad_applyReflWord _ _ hw, quad_posBasis]
    · rw [horbit n]
      simp
  · intro m n heq
    have hc : (applyReflWord (repPair r2 r1 m) e1).1 ⟨1, by omega⟩ =
        (applyReflWord (repPair r2 r1 n) e1).1 ⟨1, by omega⟩ := by
      rw [heq]
    rw [horbit m, horbit n] at hc
    simp only [↓reduceIte] at hc
    exact sq_nat_inj m n hc

private theorem neg_quadric_infinite (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let f0 : LatVec p q := negBasis ⟨0, by omega⟩
    let f1 : LatVec p q := negBasis ⟨1, by omega⟩
    quad f0 = -1 ∧ quad f1 = -1 ∧
    ∃ (w : Nat → List (LatVec p q)),
      (∀ n, isReflWord (w n) ∧
        applyReflWord (w n) f0 = f0 ∧
        quad (applyReflWord (w n) f1) = -1 ∧
        (applyReflWord (w n) f1).2 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
      (∀ m n, applyReflWord (w m) f1 = applyReflWord (w n) f1 → m = n) := by
  intro f0 f1
  refine ⟨quad_negBasis _, quad_negBasis _, ?_⟩
  let s1 : LatVec p q := posBasis ⟨0, by omega⟩
  let s2 : LatVec p q :=
    (fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0,
     fun j => if j.val = 1 then 1 else 0)
  have hs1_q : quad s1 = 1 := quad_posBasis _
  have hs2_q : quad s2 = 1 := by
    unfold quad bilin
    have hpos : sumFin p (fun i => s2.1 i * s2.1 i) = 2 := by
      rw [sumFin_congr p _ (fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0)]
      · exact sumFin_two_terms p ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) 1 1
      · intro i
        simp only [s2]
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · rw [if_neg h0, if_pos h1]; rfl
          · rw [if_neg h0, if_neg h1]; rfl
    have hneg : sumFin q (fun j => s2.2 j * s2.2 j) = 1 := by
      rw [sumFin_congr q _ (fun j => if j.val = 1 then 1 else 0)]
      · exact sumFin_single q ⟨1, by omega⟩ 1
      · intro j; simp only [s2]; split <;> simp
    rw [hpos, hneg]
    omega
  have hs1 : isUnitRoot s1 := Or.inl hs1_q
  have hs2 : isUnitRoot s2 := Or.inl hs2_q
  have hfix1 : refl s1 f0 = f0 := by
    rw [(refl_part p q s1 f0 f0 hs1).2.2.2.2, bilin_posBasis]
    simp [f0, negBasis]
  have hfix2 : refl s2 f0 = f0 := by
    rw [(refl_part p q s2 f0 f0 hs2).2.2.2.2, bilin_symm, bilin_negBasis]
    simp [s2]
  have horbit : ∀ (n : Nat),
      applyReflWord (repPair s2 s1 n) f1 =
        (fun i => if i.val = 0 then 2 * (n : Int)
                  else if i.val = 1 then 2 * (n : Int) * (n : Int) else 0,
         fun j => if j.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0) := by
    intro n
    induction n with
    | zero =>
        apply Prod.ext <;> funext i
        · simp [repPair, applyReflWord, f1, negBasis]
        · simp [repPair, applyReflWord, f1, negBasis]
    | succ n ih =>
        simp only [repPair, applyReflWord, ih]
        let v : LatVec p q :=
          (fun i => if i.val = 0 then 2 * (n : Int)
                    else if i.val = 1 then 2 * (n : Int) * (n : Int) else 0,
           fun j => if j.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0)
        have hstep1 : refl s1 v =
            (fun i => if i.val = 0 then -(2 * (n : Int))
                      else if i.val = 1 then 2 * (n : Int) * (n : Int) else 0,
             fun j => if j.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0) := by
          unfold refl
          rw [hs1_q, bilin_posBasis]
          apply Prod.ext <;> funext i
          · simp only [vecSub, vecSmul, s1, posBasis, v]
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceIte]
              grind
            · simp only [h0, ↓reduceIte]
              grind
          · simp only [vecSub, vecSmul, s1, posBasis, v]
            grind
        change refl s2 (refl s1 v) = _
        rw [hstep1]
        let u : LatVec p q :=
          (fun i => if i.val = 0 then -(2 * (n : Int))
                    else if i.val = 1 then 2 * (n : Int) * (n : Int) else 0,
           fun j => if j.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0)
        have hbu : bilin u s2 = -(2 * (n : Int) + 1) := by
          unfold bilin
          have hp1 : sumFin p (fun i => u.1 i * s2.1 i) =
              -(2 * (n : Int)) + 2 * (n : Int) * (n : Int) := by
            rw [sumFin_congr p _ (fun i =>
                  if i.val = 0 then -(2 * (n : Int))
                  else if i.val = 1 then 2 * (n : Int) * (n : Int) else 0)]
            · exact sumFin_two_terms p ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) _ _
            · intro i
              simp only [u, s2]
              by_cases h0 : i.val = 0
              · simp [h0]
              · by_cases h1 : i.val = 1
                · rw [if_neg h0, if_pos h1]; grind
                · rw [if_neg h0, if_neg h1]; grind
          have hq1 : sumFin q (fun j => u.2 j * s2.2 j) = 2 * (n : Int) * (n : Int) + 1 := by
            rw [sumFin_congr q _ (fun j => if j.val = 1 then 2 * (n : Int) * (n : Int) + 1 else 0)]
            · exact sumFin_single q ⟨1, by omega⟩ _
            · intro j; simp only [u, s2]; split <;> grind
          rw [hp1, hq1]
          omega
        change refl s2 u = _
        unfold refl
        rw [hs2_q, hbu]
        apply Prod.ext <;> funext i
        · simp only [vecSub, vecSmul, u, s2]
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte]
            grind
          · by_cases h1 : i.val = 1
            · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
              grind
            · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
              grind
        · simp only [vecSub, vecSmul, u, s2]
          by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceIte]
            grind
          · simp only [h1, ↓reduceIte]
            grind
  refine ⟨repPair s2 s1, ?_, ?_⟩
  · intro n
    have hw := isReflWord_repPair s2 s1 hs2 hs1 n
    refine ⟨hw, applyReflWord_fix s2 s1 f0 hfix1 hfix2 n, ?_, ?_⟩
    · rw [quad_applyReflWord _ _ hw, quad_negBasis]
    · rw [horbit n]
      simp
  · intro m n heq
    have hc : (applyReflWord (repPair s2 s1 m) f1).2 ⟨1, by omega⟩ =
        (applyReflWord (repPair s2 s1 n) f1).2 ⟨1, by omega⟩ := by
      rw [heq]
    rw [horbit m, horbit n] at hc
    simp only [↓reduceIte] at hc
    exact sq_nat_inj m n hc

private theorem int_sq_le_one (x : Int) (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  by_cases h1 : 2 ≤ x
  · have : 4 ≤ x * x := by
      have := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega
    omega
  · by_cases h2 : x ≤ -2
    · have h3 : 2 ≤ -x := by omega
      have h4 : 4 ≤ (-x) * (-x) := by
        have := Int.mul_le_mul h3 h3 (by omega) (by omega)
        omega
      have heq : (-x) * (-x) = x * x := by grind
      omega
    · omega

private theorem hyperbolic_one_q (q : Nat) (v : LatVec 1 q)
    (horth : bilin v (posBasis ⟨0, by omega⟩) = 0) :
    quad v ≤ 0 ∧ (quad v = 0 ↔ v = vecZero 1 q) ∧
    (isUnitRoot v → ∀ (j : Fin q), -1 ≤ v.2 j ∧ v.2 j ≤ 1) := by
  rw [bilin_posBasis] at horth
  have hqv : quad v = -sumFin q (fun j => v.2 j * v.2 j) := by
    unfold quad bilin
    simp only [sumFin, horth]
    omega
  have hnn := sumFin_sq_nonneg q v.2
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h0
      apply Prod.ext
      · funext i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi, horth]
        rfl
      · funext j
        have hle := sumFin_sq_ge_term q v.2 j
        have hsq0 : v.2 j * v.2 j = 0 := by
          have hnnj : 0 ≤ v.2 j * v.2 j := by
            by_cases h : 0 ≤ v.2 j
            · exact Int.mul_nonneg h h
            · have hn : 0 ≤ -v.2 j := by omega
              have heq : v.2 j * v.2 j = (-v.2 j) * (-v.2 j) := by grind
              rw [heq]; exact Int.mul_nonneg hn hn
          omega
        rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
    · intro hz
      rw [hqv, hz]
      have h0 : sumFin q (fun j => (vecZero 1 q).2 j * (vecZero 1 q).2 j) = 0 := by
        rw [sumFin_congr q _ (fun _ => 0) (fun _ => by simp [vecZero])]
        exact sumFin_zero q
      rw [h0]
      omega
  · intro hr j
    have hsum1 : sumFin q (fun j => v.2 j * v.2 j) = 1 := by
      rcases hr with h | h <;> omega
    have hle := sumFin_sq_ge_term q v.2 j
    exact int_sq_le_one (v.2 j) (by omega)

private theorem hyperbolic_p_one (p : Nat) (v : LatVec p 1)
    (horth : bilin v (negBasis ⟨0, by omega⟩) = 0) :
    0 ≤ quad v ∧ (quad v = 0 ↔ v = vecZero p 1) ∧
    (isUnitRoot v → ∀ (i : Fin p), -1 ≤ v.1 i ∧ v.1 i ≤ 1) := by
  rw [bilin_negBasis] at horth
  have hv0 : v.2 ⟨0, by omega⟩ = 0 := by omega
  have hqv : quad v = sumFin p (fun i => v.1 i * v.1 i) := by
    unfold quad bilin
    simp only [sumFin, hv0]
    omega
  have hnn := sumFin_sq_nonneg p v.1
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h0
      apply Prod.ext
      · funext i
        have hle := sumFin_sq_ge_term p v.1 i
        have hsq0 : v.1 i * v.1 i = 0 := by
          have hnni : 0 ≤ v.1 i * v.1 i := by
            by_cases h : 0 ≤ v.1 i
            · exact Int.mul_nonneg h h
            · have hn : 0 ≤ -v.1 i := by omega
              have heq : v.1 i * v.1 i = (-v.1 i) * (-v.1 i) := by grind
              rw [heq]; exact Int.mul_nonneg hn hn
          omega
        rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
      · funext j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj, hv0]
        rfl
    · intro hz
      rw [hqv, hz]
      have h0 : sumFin p (fun i => (vecZero p 1).1 i * (vecZero p 1).1 i) = 0 := by
        rw [sumFin_congr p _ (fun _ => 0) (fun _ => by simp [vecZero])]
        exact sumFin_zero p
      exact h0
  · intro hr i
    have hsum1 : sumFin p (fun i => v.1 i * v.1 i) = 1 := by
      rcases hr with h | h <;> omega
    have hle := sumFin_sq_ge_term p v.1 i
    exact int_sq_le_one (v.1 i) (by omega)

private theorem wrong_sign_hyperbolic (p : Nat) (hp : 3 ≤ p) :
    let e0 : LatVec p 1 := posBasis ⟨0, by omega⟩
    let f0 : LatVec p 1 := negBasis ⟨0, by omega⟩
    quad e0 = 1 ∧
    ∃ (w : Nat → List (LatVec p 1)),
      (∀ n, isReflWord (w n) ∧
        applyReflWord (w n) e0 = e0 ∧
        (applyReflWord (w n) f0).2 ⟨0, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
      (∀ m n, applyReflWord (w m) f0 = applyReflWord (w n) f0 → m = n) := by
  intro e0 f0
  refine ⟨quad_posBasis _, ?_⟩
  let s1 : LatVec p 1 := posBasis ⟨1, by omega⟩
  let s2 : LatVec p 1 :=
    (fun i => if i.val = 1 then 1 else if i.val = 2 then 1 else 0,
     fun _ => 1)
  have hs1_q : quad s1 = 1 := quad_posBasis _
  have hs2_q : quad s2 = 1 := by
    unfold quad bilin
    have hpos : sumFin p (fun i => s2.1 i * s2.1 i) = 2 := by
      rw [sumFin_congr p _ (fun i => if i.val = 1 then 1 else if i.val = 2 then 1 else 0)]
      · exact sumFin_two_terms p ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) 1 1
      · intro i
        simp only [s2]
        by_cases h1 : i.val = 1
        · simp [h1]
        · by_cases h2 : i.val = 2
          · rw [if_neg h1, if_pos h2]; rfl
          · rw [if_neg h1, if_neg h2]; rfl
    have hneg : sumFin 1 (fun j => s2.2 j * s2.2 j) = 1 := by
      simp [sumFin, s2]
    rw [hpos, hneg]
    omega
  have hs1 : isUnitRoot s1 := Or.inl hs1_q
  have hs2 : isUnitRoot s2 := Or.inl hs2_q
  have hfix1 : refl s1 e0 = e0 := by
    rw [(refl_part p 1 s1 e0 e0 hs1).2.2.2.2, bilin_posBasis]
    simp [e0, posBasis]
  have hfix2 : refl s2 e0 = e0 := by
    rw [(refl_part p 1 s2 e0 e0 hs2).2.2.2.2, bilin_symm, bilin_posBasis]
    simp [s2]
  have horbit : ∀ (n : Nat),
      applyReflWord (repPair s2 s1 n) f0 =
        (fun i => if i.val = 1 then 2 * (n : Int)
                  else if i.val = 2 then 2 * (n : Int) * (n : Int) else 0,
         fun _ => 2 * (n : Int) * (n : Int) + 1) := by
    intro n
    induction n with
    | zero =>
        apply Prod.ext <;> funext i
        · simp [repPair, applyReflWord, f0, negBasis]
        · have hi : i.val = 0 := by omega
          simp only [repPair, applyReflWord, f0, negBasis, hi, ↓reduceIte]; grind
    | succ n ih =>
        simp only [repPair, applyReflWord, ih]
        let v : LatVec p 1 :=
          (fun i => if i.val = 1 then 2 * (n : Int)
                    else if i.val = 2 then 2 * (n : Int) * (n : Int) else 0,
           fun _ => 2 * (n : Int) * (n : Int) + 1)
        have hstep1 : refl s1 v =
            (fun i => if i.val = 1 then -(2 * (n : Int))
                      else if i.val = 2 then 2 * (n : Int) * (n : Int) else 0,
             fun _ => 2 * (n : Int) * (n : Int) + 1) := by
          unfold refl
          rw [hs1_q, bilin_posBasis]
          apply Prod.ext <;> funext i
          · simp only [vecSub, vecSmul, s1, posBasis, v]
            by_cases h1 : i.val = 1
            · simp only [h1, ↓reduceIte]
              grind
            · simp only [h1, ↓reduceIte]
              grind
          · simp only [vecSub, vecSmul, s1, posBasis, v]
            grind
        change refl s2 (refl s1 v) = _
        rw [hstep1]
        let u : LatVec p 1 :=
          (fun i => if i.val = 1 then -(2 * (n : Int))
                    else if i.val = 2 then 2 * (n : Int) * (n : Int) else 0,
           fun _ => 2 * (n : Int) * (n : Int) + 1)
        have hbu : bilin u s2 = -(2 * (n : Int) + 1) := by
          unfold bilin
          have hp1 : sumFin p (fun i => u.1 i * s2.1 i) =
              -(2 * (n : Int)) + 2 * (n : Int) * (n : Int) := by
            rw [sumFin_congr p _ (fun i =>
                  if i.val = 1 then -(2 * (n : Int))
                  else if i.val = 2 then 2 * (n : Int) * (n : Int) else 0)]
            · exact sumFin_two_terms p ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) _ _
            · intro i
              simp only [u, s2]
              by_cases h1 : i.val = 1
              · simp [h1]
              · by_cases h2 : i.val = 2
                · rw [if_neg h1, if_pos h2]; grind
                · rw [if_neg h1, if_neg h2]; grind
          have hq1 : sumFin 1 (fun j => u.2 j * s2.2 j) = 2 * (n : Int) * (n : Int) + 1 := by
            simp only [sumFin, u, s2]
            grind
          rw [hp1, hq1]
          omega
        change refl s2 u = _
        unfold refl
        rw [hs2_q, hbu]
        apply Prod.ext <;> funext i
        · simp only [vecSub, vecSmul, u, s2]
          by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceIte]
            grind
          · by_cases h2 : i.val = 2
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
              grind
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
              grind
        · simp only [vecSub, vecSmul, u, s2]
          grind
  refine ⟨repPair s2 s1, ?_, ?_⟩
  · intro n
    refine ⟨isReflWord_repPair s2 s1 hs2 hs1 n,
            applyReflWord_fix s2 s1 e0 hfix1 hfix2 n, ?_⟩
    rw [horbit n]
  · intro m n heq
    have hc : (applyReflWord (repPair s2 s1 m) f0).2 ⟨0, by omega⟩ =
        (applyReflWord (repPair s2 s1 n) f0).2 ⟨0, by omega⟩ := by
      rw [heq]
    rw [horbit m, horbit n] at hc
    exact sq_nat_inj m n hc

end OMA.P_mo_72990

theorem OMA.solution : type_of% @OMA.S_mo_72990.main :=
  ⟨OMA.P_mo_72990.refl_part,
   OMA.P_mo_72990.pos_quadric_infinite,
   OMA.P_mo_72990.neg_quadric_infinite,
   ⟨OMA.P_mo_72990.hyperbolic_one_q,
    OMA.P_mo_72990.hyperbolic_p_one,
    OMA.P_mo_72990.wrong_sign_hyperbolic⟩⟩
