import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1

-- Reduction oeis-a093811.R2.H2.R1.H2.R1.H1.R1 of step oeis-a093811.R2.H2.R1.H2.R1.H1
-- Proves K = 5 (recordAt 99996) directly via a sharded pure-kernel prime-tree and
-- last-digit interval digit-product certificate, and splits 6 <= K <= 15 into three ranges.
-- Credit: @Carson1903

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a093811

private def mx (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
private def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
private def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
private def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a
private def bsel (b : Bool) (t e : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) e t b

private def dRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, y => Nat.mul (Nat.add (Nat.mod y 10) (Nat.sub 1 y)) (dRec k (Nat.div y 10))

private def sumDp : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (dRec 5 x) (sumDp xs)

private def ubRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, L, R =>
    Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (let qL := Nat.div L 10
         let qR := Nat.div R 10
         Bool.rec (motive := fun _ => ℕ)
           (mx (Nat.mul (dRec k qL) 9)
             (mx (Nat.mul (dRec k qR) (Nat.mod R 10))
               (Nat.mul (ubRec k (Nat.add qL 1) (Nat.sub qR 1)) 9)))
           (Nat.mul (dRec k qL) (Nat.mod R 10))
           (Nat.beq qL qR))
        (dRec (k + 1) L)
        (Nat.beq L R))
      0
      (Nat.blt R L)

private def isPrime316 (p : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (band (bnot (Nat.beq (Nat.mod p 2) 0))
      (band (bnot (Nat.beq (Nat.mod p 3) 0))
      (band (bnot (Nat.beq (Nat.mod p 5) 0))
      (band (bnot (Nat.beq (Nat.mod p 7) 0))
      (band (bnot (Nat.beq (Nat.mod p 11) 0))
      (band (bnot (Nat.beq (Nat.mod p 13) 0))
            (bnot (Nat.beq (Nat.mod p 17) 0))))))))
      true
      (bor (Nat.beq p 2) (bor (Nat.beq p 3) (bor (Nat.beq p 5)
        (bor (Nat.beq p 7) (bor (Nat.beq p 11) (bor (Nat.beq p 13) (Nat.beq p 17))))))))
    false
    (Nat.blt p 2)

private def checkSumAll (L R : ℕ) : List ℕ → ℕ → Bool
  | [], acc => Nat.blt acc 72038
  | a :: as, acc =>
    let acc' := Nat.add acc (ubRec 5 (Nat.mul a L) (Nat.mul a R))
    band (Nat.blt acc' 72038) (checkSumAll L R as acc')

private def checkSumSingle (u : ℕ) : List ℕ → ℕ → Bool
  | [], acc => Nat.blt acc 72038
  | a :: as, acc =>
    let acc' := Nat.add acc (dRec 5 (Nat.mul a u))
    band (Nat.blt acc' 72038) (checkSumSingle u as acc')

private def checkSumQ (r uL uR : ℕ) : List ℕ → ℕ → Bool
  | [], acc => Nat.blt acc 72038
  | a :: as, acc =>
    let ld := Nat.mod (Nat.mul a r) 10
    let term := bsel (Nat.beq ld 0) 0
      (Nat.mul ld (ubRec 4 (Nat.div (Nat.mul a uL) 10) (Nat.div (Nat.mul a uR) 10)))
    let acc' := Nat.add acc term
    band (Nat.blt acc' 72038) (checkSumQ r uL uR as acc')

private def checkQ : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, D, dsum, r, qL, qR =>
    bor (Nat.blt qR qL)
      (checkSumQ r (Nat.add (Nat.mul 10 qL) r) (Nat.add (Nat.mul 10 qR) r) D dsum)
  | f + 1, D, dsum, r, qL, qR =>
    bor (Nat.blt qR qL)
      (bor (checkSumQ r (Nat.add (Nat.mul 10 qL) r) (Nat.add (Nat.mul 10 qR) r) D dsum)
        (Bool.rec (motive := fun _ => Bool)
          (let mid := Nat.div (Nat.add qL qR) 2
           band (checkQ f D dsum r qL mid) (checkQ f D dsum r (Nat.add mid 1) qR))
          false
          (Nat.beq qL qR)))

private def checkRes (D : List ℕ) (dsum L0 U r : ℕ) : Bool :=
  bor (Nat.blt U r)
    (checkQ 15 D dsum r (Nat.div (Nat.sub (Nat.add L0 9) r) 10) (Nat.div (Nat.sub U r) 10))

private def checkLeaf (D : List ℕ) (dsum lo U : ℕ) : Bool :=
  bor (Nat.blt U lo)
    (bor (checkSumAll lo U D dsum)
      (let c2 := bor (bor (Nat.blt 2 lo) (Nat.blt U 2)) (checkSumSingle 2 D dsum)
       let c3 := bor (bor (Nat.blt 3 lo) (Nat.blt U 3)) (checkSumSingle 3 D dsum)
       let c5 := bor (bor (Nat.blt 5 lo) (Nat.blt U 5)) (checkSumSingle 5 D dsum)
       let L0 := mx lo 6
       let cr := bor (Nat.blt U L0)
         (band (checkRes D dsum L0 U 1)
         (band (checkRes D dsum L0 U 3)
         (band (checkRes D dsum L0 U 7)
               (checkRes D dsum L0 U 9))))
       band c2 (band c3 (band c5 cr))))

private def newDivs (s p : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    Bool.rec (motive := fun _ => List ℕ)
      (Nat.mul a p :: newDivs s p as) (newDivs s p as)
      (Nat.beq (Nat.mod s (Nat.mul a p)) 0)

private def dfsLoop (step : ℕ → List ℕ → ℕ → ℕ → Bool)
    (s : ℕ) (D : List ℕ) (dsum : ℕ) : ℕ → ℕ → Bool
  | 0, p => band (Nat.blt 99995 (Nat.mul (Nat.mul s p) p)) (checkLeaf D dsum p (Nat.div 99995 s))
  | rem + 1, p =>
    Bool.rec (motive := fun _ => Bool)
      (band
        (Bool.rec (motive := fun _ => Bool)
          true
          (let nd := newDivs s p D
           step (Nat.mul s p) (D ++ nd) (Nat.add dsum (sumDp nd)) p)
          (isPrime316 p))
        (dfsLoop step s D dsum rem (Nat.add p 1)))
      (checkLeaf D dsum p (Nat.div 99995 s))
      (Nat.blt 99995 (Nat.mul (Nat.mul s p) p))

private def dfs : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, s, D, dsum, lo =>
    band (Nat.blt dsum 72038) (dfsLoop (dfs fuel) s D dsum (Nat.sub 318 lo) lo)

private lemma nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma natBeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl _

private lemma natBeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hq))

private lemma natBlt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr h

private lemma natBlt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hq : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (h (Nat.blt_eq.mp hq))

private lemma mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  simp only [nat_add, nat_sub]
  omega

private lemma band_eq_true {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bor_eq_true {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma bsel_eq (b : Bool) (t e : ℕ) : bsel b t e = if b then t else e := by
  cases b <;> rfl

private lemma dRec_zero (k : ℕ) : dRec k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [dRec] using ih

private lemma dRec_eq (k : ℕ) : ∀ y, y < 10 ^ k → dRec k y = (Nat.digits 10 y).prod := by
  induction k with
  | zero =>
    intro y hy
    have h0 : y = 0 := by omega
    subst h0
    simp [dRec]
  | succ k ih =>
    intro y hy
    rcases Nat.eq_zero_or_pos y with rfl | hpos
    · simpa [dRec] using dRec_zero k
    · have hsub : Nat.sub 1 y = 0 := by simp only [nat_sub]; omega
      have hdiv : y / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using hy
      change (y % 10 + Nat.sub 1 y) * dRec k (y / 10) = (Nat.digits 10 y).prod
      rw [hsub, add_zero, ih (y / 10) hdiv, Nat.digits_def' (by decide : 1 < 10) hpos, List.prod_cons]

private lemma dRec_le_ubRec (k : ℕ) :
    ∀ L R x, L ≤ x → x ≤ R → R < 10 ^ k → dRec k x ≤ ubRec k L R := by
  induction k with
  | zero =>
    intro L R x _ _ _
    simp [dRec, ubRec]
  | succ k ih =>
    intro L R x hLx hxR hR
    unfold ubRec
    have hblt : Nat.blt R L = false := natBlt_false (by omega)
    rw [hblt]
    dsimp only
    by_cases hLR : L = R
    · rw [natBeq_true hLR]
      have hxL : x = L := by omega
      simp [hxL]
    · rw [natBeq_false hLR]
      dsimp only
      have hqL_le : L / 10 ≤ x / 10 := Nat.div_le_div_right hLx
      have hqR_le : x / 10 ≤ R / 10 := Nat.div_le_div_right hxR
      have hqR_lt : R / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using hR
      have hdp_x : dRec (k + 1) x = dRec k (x / 10) * (x % 10) ∨ x = 0 := by
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · exact Or.inr rfl
        · left
          change (x % 10 + Nat.sub 1 x) * dRec k (x / 10) = _
          have hsub : Nat.sub 1 x = 0 := by simp only [nat_sub]; omega
          rw [hsub, add_zero, Nat.mul_comm]
      by_cases hq : L / 10 = R / 10
      · rw [natBeq_true (show Nat.div L 10 = Nat.div R 10 from hq)]
        dsimp only
        have hxq : x / 10 = L / 10 := by omega
        have hRmod : x % 10 ≤ R % 10 := by omega
        rcases hdp_x with heq | rfl
        · rw [heq, hxq]
          exact Nat.mul_le_mul_left _ hRmod
        · have hRpos : 1 ≤ R % 10 := by omega
          have hL0 : L / 10 = 0 := by omega
          change dRec (k + 1) 0 ≤ dRec k (L / 10) * (R % 10)
          rw [dRec_zero, hL0, dRec_zero, one_mul]
          exact hRpos
      · rw [natBeq_false (show Nat.div L 10 ≠ Nat.div R 10 from hq)]
        dsimp only
        rw [mx_eq, mx_eq]
        simp only [nat_add, nat_sub, nat_mul, nat_div, nat_mod]
        rcases hdp_x with heq | rfl
        · rw [heq]
          by_cases h1 : x / 10 = L / 10
          · rw [h1]
            exact (Nat.mul_le_mul_left _ (by omega : x % 10 ≤ 9)).trans (le_max_left _ _)
          · by_cases h2 : x / 10 = R / 10
            · rw [h2]
              have hmod : x % 10 ≤ R % 10 := by omega
              exact ((Nat.mul_le_mul_left _ hmod).trans (le_max_left _ _)).trans (le_max_right _ _)
            · have hrec := ih (L / 10 + 1) (R / 10 - 1) (x / 10) (by omega) (by omega) (by omega)
              have hstep : dRec k (x / 10) * (x % 10) ≤ ubRec k (L / 10 + 1) (R / 10 - 1) * 9 :=
                Nat.mul_le_mul hrec (by omega)
              exact (hstep.trans (le_max_right _ _)).trans (le_max_right _ _)
        · have hL0 : L / 10 = 0 := by omega
          rw [dRec_zero]
          refine le_trans ?_ (le_max_left _ _)
          rw [hL0, dRec_zero]
          decide

private lemma sumDp_eq_sum_map (L : List ℕ) : sumDp L = (L.map (dRec 5)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumDp, ih]

private lemma sumDp_append (A B : List ℕ) : sumDp (A ++ B) = sumDp A + sumDp B := by
  simp [sumDp_eq_sum_map]

private lemma isPrime316_of_prime {p : ℕ} (hp : p.Prime) (h316 : p ≤ 316) :
    isPrime316 p = true := by
  have hcheck : ∀ n : Fin 317, n.val.Prime → isPrime316 n.val = true := by decide +kernel
  exact hcheck ⟨p, by omega⟩ hp

private lemma sum_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma sum_toFinset_le_sum_map (L : List ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ L.toFinset, f x ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ as.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left ih _

private def ValidState (s : ℕ) (D : List ℕ) (dsum : ℕ) : Prop :=
  0 < s ∧ D.Nodup ∧ (∀ d, d ∈ D ↔ d ∣ s) ∧ dsum = sumDp D

private lemma validState_dps {s : ℕ} {D : List ℕ} {dsum : ℕ}
    (hv : ValidState s D dsum) (hs : s ≤ 99995) :
    digitProductSum s = dsum := by
  rcases hv with ⟨hpos, hnd, hmem, rfl⟩
  unfold digitProductSum
  have hset : s.divisors = D.toFinset := by
    ext d
    simp [Nat.mem_divisors, hpos.ne', hmem]
  rw [hset]
  have hcongr : ∑ d ∈ D.toFinset, (Nat.digits 10 d).prod = ∑ d ∈ D.toFinset, dRec 5 d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ s := (hmem d).mp (List.mem_toFinset.mp hd)
    have hdle : d ≤ s := Nat.le_of_dvd hpos hdvd
    exact (dRec_eq 5 d (by omega)).symm
  rw [hcongr, sum_toFinset_of_nodup hnd, sumDp_eq_sum_map]

private lemma mem_newDivs {s p : ℕ} (D : List ℕ) (x : ℕ) :
    x ∈ newDivs s p D ↔ (∃ a ∈ D, a * p = x) ∧ ¬ s % x = 0 := by
  induction D with
  | nil => simp [newDivs]
  | cons a as ih =>
    unfold newDivs
    by_cases hmod : s % (a * p) = 0
    · rw [natBeq_true (show Nat.mod s (Nat.mul a p) = 0 from hmod)]
      dsimp only
      rw [ih]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hne⟩
        exact ⟨⟨b, List.mem_cons_of_mem a hb, rfl⟩, hne⟩
      · rintro ⟨⟨b, hb, rfl⟩, hne⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact False.elim (hne hmod)
        · exact ⟨⟨b, hb', rfl⟩, hne⟩
    · rw [natBeq_false (show Nat.mod s (Nat.mul a p) ≠ 0 from hmod)]
      dsimp only
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨⟨b, hb, rfl⟩, hne⟩)
        · exact ⟨⟨a, List.mem_cons_self, rfl⟩, hmod⟩
        · exact ⟨⟨b, List.mem_cons_of_mem a hb, rfl⟩, hne⟩
      · rintro ⟨⟨b, hb, rfl⟩, hne⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨b, hb', rfl⟩, hne⟩

private lemma nodup_newDivs {s p : ℕ} (hp : 0 < p) {D : List ℕ} (hnd : D.Nodup) :
    (newDivs s p D).Nodup := by
  induction D with
  | nil => simp [newDivs]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    unfold newDivs
    by_cases hmod : s % (a * p) = 0
    · rw [natBeq_true (show Nat.mod s (Nat.mul a p) = 0 from hmod)]
      exact ih hnd.2
    · rw [natBeq_false (show Nat.mod s (Nat.mul a p) ≠ 0 from hmod)]
      dsimp only
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      obtain ⟨⟨b, hb, heq⟩, _⟩ := (mem_newDivs as (a * p)).mp hmem
      have hba : b = a := Nat.eq_of_mul_eq_mul_right hp heq
      exact hnd.1 (hba ▸ hb)

private lemma validState_mul_prime {s p : ℕ} {D : List ℕ} {dsum : ℕ}
    (hv : ValidState s D dsum) (hp : p.Prime) :
    ValidState (s * p) (D ++ newDivs s p D) (dsum + sumDp (newDivs s p D)) := by
  rcases hv with ⟨hpos, hnd, hmem, rfl⟩
  have hppos : 0 < p := hp.pos
  refine ⟨Nat.mul_pos hpos hppos, ?_, ?_, (sumDp_append D _).symm⟩
  · rw [List.nodup_append]
    refine ⟨hnd, nodup_newDivs hppos hnd, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxs : x ∣ s := (hmem x).mp hx
    exact ((mem_newDivs D x).mp hy).2 (Nat.mod_eq_zero_of_dvd hxs)
  · intro d
    rw [List.mem_append, mem_newDivs]
    constructor
    · rintro (hd | ⟨⟨a, ha, rfl⟩, _⟩)
      · exact dvd_mul_of_dvd_left ((hmem d).mp hd) p
      · exact Nat.mul_dvd_mul_right ((hmem a).mp ha) p
    · intro hdvd
      by_cases hds : d ∣ s
      · exact Or.inl ((hmem d).mpr hds)
      · right
        obtain ⟨a, b, has, hbp, rfl⟩ := Nat.dvd_mul.mp hdvd
        rcases (Nat.dvd_prime hp).mp hbp with rfl | rfl
        · exact False.elim (hds (by simpa using has))
        · refine ⟨⟨a, (hmem a).mpr has, rfl⟩, ?_⟩
          intro hmod
          exact hds (Nat.dvd_of_mod_eq_zero hmod)

private lemma dps_mul_prime_le {s p : ℕ} {D : List ℕ} {dsum : ℕ}
    (hv : ValidState s D dsum) (hp : p.Prime) (hsp : s * p ≤ 99995) :
    digitProductSum (s * p) ≤ dsum + sumDp (D.map (· * p)) := by
  rcases hv with ⟨hpos, hnd, hmem, rfl⟩
  unfold digitProductSum
  have hsppos : 0 < s * p := Nat.mul_pos hpos hp.pos
  have hsub : (s * p).divisors ⊆ D.toFinset ∪ (D.map (· * p)).toFinset := by
    intro d hd
    have hdvd : d ∣ s * p := (Nat.mem_divisors.mp hd).1
    obtain ⟨a, b, has, hbp, rfl⟩ := Nat.dvd_mul.mp hdvd
    rw [Finset.mem_union]
    rcases (Nat.dvd_prime hp).mp hbp with rfl | rfl
    · left
      exact List.mem_toFinset.mpr ((hmem _).mpr (by simpa using has))
    · right
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, (hmem a).mpr has, rfl⟩)
  have hcongr : ∑ d ∈ (s * p).divisors, (Nat.digits 10 d).prod =
      ∑ d ∈ (s * p).divisors, dRec 5 d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdle : d ≤ s * p := Nat.le_of_dvd hsppos (Nat.mem_divisors.mp hd).1
    exact (dRec_eq 5 d (by omega)).symm
  rw [hcongr]
  calc
    ∑ d ∈ (s * p).divisors, dRec 5 d
      ≤ ∑ d ∈ D.toFinset ∪ (D.map (· * p)).toFinset, dRec 5 d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ D.toFinset, dRec 5 d) + ∑ d ∈ (D.map (· * p)).toFinset, dRec 5 d := by
        have hu := Finset.sum_union_inter (s₁ := D.toFinset)
          (s₂ := (D.map (· * p)).toFinset) (f := dRec 5)
        omega
    _ ≤ sumDp D + sumDp (D.map (· * p)) := by
        rw [sum_toFinset_of_nodup hnd, sumDp_eq_sum_map, sumDp_eq_sum_map]
        exact Nat.add_le_add_left (sum_toFinset_le_sum_map _ _) _

private lemma checkSumAll_sound (L R u : ℕ) (hLu : L ≤ u) (huR : u ≤ R) :
    ∀ D acc, checkSumAll L R D acc = true → (∀ a ∈ D, a * R < 10 ^ 5) →
      acc + sumDp (D.map (· * u)) < 72038 := by
  intro D
  induction D with
  | nil =>
    intro acc h _
    simp only [checkSumAll, Nat.blt_eq] at h
    simpa [sumDp] using h
  | cons a as ih =>
    intro acc h hD
    simp only [checkSumAll, band_eq_true] at h
    have haR : a * R < 10 ^ 5 := hD a List.mem_cons_self
    have h1 : dRec 5 (a * u) ≤ ubRec 5 (a * L) (a * R) :=
      dRec_le_ubRec 5 (a * L) (a * R) (a * u)
        (Nat.mul_le_mul_left a hLu) (Nat.mul_le_mul_left a huR) haR
    have h2 := ih (acc + ubRec 5 (a * L) (a * R)) h.2
      (fun b hb => hD b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, sumDp, nat_add]
    omega

private lemma checkSumSingle_sound (u : ℕ) :
    ∀ D acc, checkSumSingle u D acc = true → acc + sumDp (D.map (· * u)) < 72038 := by
  intro D
  induction D with
  | nil =>
    intro acc h
    simp only [checkSumSingle, Nat.blt_eq] at h
    simpa [sumDp] using h
  | cons a as ih =>
    intro acc h
    simp only [checkSumSingle, band_eq_true] at h
    have h2 := ih (acc + dRec 5 (a * u)) h.2
    simp only [List.map_cons, sumDp, nat_add]
    omega

private lemma checkSumQ_sound' (r uL uR u : ℕ) (hupos : 0 < u) (hLu : uL ≤ u) (huR : u ≤ uR)
    (hmod : u % 10 = r) :
    ∀ D acc, checkSumQ r uL uR D acc = true → (∀ a ∈ D, 0 < a ∧ a * uR < 10 ^ 5) →
      acc + sumDp (D.map (· * u)) < 72038 := by
  intro D
  induction D with
  | nil =>
    intro acc h _
    simp only [checkSumQ, Nat.blt_eq] at h
    simpa [sumDp] using h
  | cons a as ih =>
    intro acc h hD
    simp only [checkSumQ, band_eq_true] at h
    have ha := hD a List.mem_cons_self
    have hau_pos : 0 < a * u := Nat.mul_pos ha.1 hupos
    have hld : (a * u) % 10 = (a * r) % 10 := by
      have hr : r < 10 := hmod ▸ Nat.mod_lt u (by decide)
      calc
        (a * u) % 10 = (a % 10 * (u % 10)) % 10 := Nat.mul_mod a u 10
        _ = (a % 10 * (r % 10)) % 10 := by rw [hmod, Nat.mod_eq_of_lt hr]
        _ = (a * r) % 10 := (Nat.mul_mod a r 10).symm
    have hd5 : dRec 5 (a * u) = ((a * r) % 10) * dRec 4 ((a * u) / 10) := by
      change ((a * u) % 10 + Nat.sub 1 (a * u)) * dRec 4 ((a * u) / 10) = _
      have hsub : Nat.sub 1 (a * u) = 0 := by simp only [nat_sub]; omega
      rw [hsub, add_zero, hld]
    have hdiv_lt : (a * uR) / 10 < 10 ^ 4 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      exact ha.2
    have hterm : dRec 5 (a * u) ≤ bsel (Nat.beq ((a * r) % 10) 0) 0
        (((a * r) % 10) * ubRec 4 ((a * uL) / 10) ((a * uR) / 10)) := by
      rw [bsel_eq, hd5]
      by_cases h0 : (a * r) % 10 = 0
      · simp [h0]
      · rw [natBeq_false h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.mul_le_mul_left _ (dRec_le_ubRec 4 ((a * uL) / 10) ((a * uR) / 10) ((a * u) / 10)
          (Nat.div_le_div_right (Nat.mul_le_mul_left a hLu))
          (Nat.div_le_div_right (Nat.mul_le_mul_left a huR)) hdiv_lt)
    have h2 := ih _ h.2 (fun b hb => hD b (List.mem_cons_of_mem a hb))
    simp only [nat_add, nat_mul, nat_div, nat_mod] at h2
    simp only [List.map_cons, sumDp, nat_add]
    omega

private lemma checkQ_sound (fuel : ℕ) :
    ∀ D dsum r qL qR, checkQ fuel D dsum r qL qR = true → r < 10 →
      ∀ s q, ValidState s D dsum → (10 * q + r).Prime →
        qL ≤ q → q ≤ qR → s * (10 * qR + r) ≤ 99995 →
        digitProductSum (s * (10 * q + r)) < 72038 := by
  induction fuel with
  | zero =>
    intro D dsum r qL qR hchk hr s q hv hp hLq hqR hsR
    simp only [checkQ, bor_eq_true, Nat.blt_eq] at hchk
    rcases hchk with hlt | hsum
    · omega
    · have hD : ∀ a ∈ D, 0 < a ∧ a * (10 * qR + r) < 10 ^ 5 := by
        intro a ha
        have hadvd : a ∣ s := (hv.2.2.1 a).mp ha
        have hapos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hv.1
        have hale : a ≤ s := Nat.le_of_dvd hv.1 hadvd
        have hmul : a * (10 * qR + r) ≤ s * (10 * qR + r) := Nat.mul_le_mul_right _ hale
        exact ⟨hapos, by omega⟩
      have hsp : s * (10 * q + r) ≤ 99995 :=
        (Nat.mul_le_mul_left s (by omega : 10 * q + r ≤ 10 * qR + r)).trans hsR
      have h1 := dps_mul_prime_le hv hp hsp
      have h2 := checkSumQ_sound' r (10 * qL + r) (10 * qR + r) (10 * q + r) hp.pos
        (by omega) (by omega) (by omega) D dsum hsum hD
      omega
  | succ f ih =>
    intro D dsum r qL qR hchk hr s q hv hp hLq hqR hsR
    simp only [checkQ, bor_eq_true, Nat.blt_eq] at hchk
    rcases hchk with hlt | hsum | hrec
    · omega
    · have hD : ∀ a ∈ D, 0 < a ∧ a * (10 * qR + r) < 10 ^ 5 := by
        intro a ha
        have hadvd : a ∣ s := (hv.2.2.1 a).mp ha
        have hapos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hv.1
        have hale : a ≤ s := Nat.le_of_dvd hv.1 hadvd
        have hmul : a * (10 * qR + r) ≤ s * (10 * qR + r) := Nat.mul_le_mul_right _ hale
        exact ⟨hapos, by omega⟩
      have hsp : s * (10 * q + r) ≤ 99995 :=
        (Nat.mul_le_mul_left s (by omega : 10 * q + r ≤ 10 * qR + r)).trans hsR
      have h1 := dps_mul_prime_le hv hp hsp
      have h2 := checkSumQ_sound' r (10 * qL + r) (10 * qR + r) (10 * q + r) hp.pos
        (by omega) (by omega) (by omega) D dsum hsum hD
      omega
    · by_cases heq : qL = qR
      · rw [natBeq_true heq] at hrec
        exact False.elim (Bool.false_ne_true hrec)
      · rw [natBeq_false heq] at hrec
        simp only [band_eq_true] at hrec
        set mid := (qL + qR) / 2
        by_cases hqm : q ≤ mid
        · exact ih D dsum r qL mid hrec.1 hr s q hv hp hLq hqm
            ((Nat.mul_le_mul_left s (by omega : 10 * mid + r ≤ 10 * qR + r)).trans hsR)
        · exact ih D dsum r (mid + 1) qR hrec.2 hr s q hv hp (by omega) hqR hsR

private lemma checkRes_sound {D : List ℕ} {dsum L0 U r s p : ℕ}
    (hchk : checkRes D dsum L0 U r = true) (hL0 : 6 ≤ L0) (hr : r < 10)
    (hv : ValidState s D dsum) (hp : p.Prime)
    (hLp : L0 ≤ p) (hpU : p ≤ U) (hmod : p % 10 = r) (hsU : s * U ≤ 99995) :
    digitProductSum (s * p) < 72038 := by
  simp only [checkRes, bor_eq_true, Nat.blt_eq] at hchk
  rcases hchk with hUr | hq
  · omega
  · let q := p / 10
    have hpq : p = 10 * q + r := by omega
    have hqL : (L0 + 9 - r) / 10 ≤ q := by omega
    have hqR : q ≤ (U - r) / 10 := by omega
    have hsR : s * (10 * ((U - r) / 10) + r) ≤ 99995 :=
      (Nat.mul_le_mul_left s (by omega : 10 * ((U - r) / 10) + r ≤ U)).trans hsU
    rw [hpq]
    exact checkQ_sound 15 D dsum r ((L0 + 9 - r) / 10) ((U - r) / 10) hq hr s q hv
      (hpq ▸ hp) hqL hqR hsR

private lemma checkLeaf_sound {D : List ℕ} {dsum lo U s p : ℕ}
    (hchk : checkLeaf D dsum lo U = true) (hv : ValidState s D dsum)
    (hp : p.Prime) (hlop : lo ≤ p) (hpU : p ≤ U) (hsU : s * U ≤ 99995) :
    digitProductSum (s * p) < 72038 := by
  simp only [checkLeaf, bor_eq_true, band_eq_true, Nat.blt_eq] at hchk
  rcases hchk with hUlo | hall | ⟨hc2, hc3, hc5, hcr⟩
  · omega
  · have hD : ∀ a ∈ D, a * U < 10 ^ 5 := by
      intro a ha
      have hale : a ≤ s := Nat.le_of_dvd hv.1 ((hv.2.2.1 a).mp ha)
      have hmul : a * U ≤ s * U := Nat.mul_le_mul_right U hale
      omega
    have hsp : s * p ≤ 99995 := (Nat.mul_le_mul_left s hpU).trans hsU
    have h1 := dps_mul_prime_le hv hp hsp
    have h2 := checkSumAll_sound lo U p hlop hpU D dsum hall hD
    omega
  · by_cases hp6 : p < 6
    · have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
        have h2 := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hsp : s * p ≤ 99995 := (Nat.mul_le_mul_left s hpU).trans hsU
      have h1 := dps_mul_prime_le hv hp hsp
      rcases hcases with rfl | rfl | rfl
      · rcases hc2 with (h | h) | hs
        · omega
        · omega
        · have := checkSumSingle_sound 2 D dsum hs; omega
      · rcases hc3 with (h | h) | hs
        · omega
        · omega
        · have := checkSumSingle_sound 3 D dsum hs; omega
      · rcases hc5 with (h | h) | hs
        · omega
        · omega
        · have := checkSumSingle_sound 5 D dsum hs; omega
    · rcases hcr with hUL0 | ⟨hr1, hr3, hr7, hr9⟩
      · rw [mx_eq] at hUL0; omega
      · have hL0_le_p : mx lo 6 ≤ p := by rw [mx_eq]; omega
        have hL0_6 : 6 ≤ mx lo 6 := by rw [mx_eq]; omega
        have hnot2 : ¬ 2 ∣ p := fun hd => by
          rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
        have hnot5 : ¬ 5 ∣ p := fun hd => by
          rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
        have hmod : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
        rcases hmod with hm | hm | hm | hm
        · exact checkRes_sound hr1 hL0_6 (by decide) hv hp hL0_le_p hpU hm hsU
        · exact checkRes_sound hr3 hL0_6 (by decide) hv hp hL0_le_p hpU hm hsU
        · exact checkRes_sound hr7 hL0_6 (by decide) hv hp hL0_le_p hpU hm hsU
        · exact checkRes_sound hr9 hL0_6 (by decide) hv hp hL0_le_p hpU hm hsU

private lemma leaf_sound {s : ℕ} {D : List ℕ} {dsum p u : ℕ}
    (hv : ValidState s D dsum) (hnot : 99995 < s * p * p)
    (hchk : checkLeaf D dsum p (99995 / s) = true)
    (hu1 : 1 < u) (hsu : s * u ≤ 99995)
    (hmin : ∀ q, q.Prime → q ∣ u → p ≤ q) :
    digitProductSum (s * u) < 72038 := by
  let q := u.minFac
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ u := Nat.minFac_dvd u
  have hpq : p ≤ q := hmin q hqprime hqdvd
  obtain ⟨u', hu'⟩ := hqdvd
  have hu'1 : u' = 1 := by
    by_contra hne
    have hu'pos : 0 < u' := by
      rcases Nat.eq_zero_or_pos u' with rfl | h
      · simp at hu'; omega
      · exact h
    have hrprime : u'.minFac.Prime := Nat.minFac_prime (by omega)
    have hrdvd : u'.minFac ∣ u := dvd_trans (Nat.minFac_dvd u') (hu' ▸ dvd_mul_left u' q)
    have hqr : q ≤ u'.minFac := Nat.minFac_le_of_dvd hrprime.two_le hrdvd
    have hqu' : q ≤ u' := hqr.trans (Nat.minFac_le hu'pos)
    have hmul1 : s * p * p ≤ s * q * q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left s hpq) hpq
    have hmul2 : s * q * q ≤ s * u := by
      rw [hu', ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left (s * q) hqu'
    omega
  have huq : u = q := by rw [hu', hu'1, mul_one]
  rw [huq]
  have hqle : q ≤ 99995 / s :=
    (Nat.le_div_iff_mul_le hv.1).mpr (by rw [Nat.mul_comm]; exact huq ▸ hsu)
  exact checkLeaf_sound hchk hv hqprime hpq hqle (Nat.mul_div_le 99995 s)

private lemma dfsLoop_sound (step : ℕ → List ℕ → ℕ → ℕ → Bool)
    (hstep : ∀ s' D' dsum' lo', step s' D' dsum' lo' = true →
      ValidState s' D' dsum' → 2 ≤ lo' → s' ≤ 99995 →
      ∀ u', 1 ≤ u' → s' * u' ≤ 99995 → (∀ q, q.Prime → q ∣ u' → lo' ≤ q) →
        digitProductSum (s' * u') < 72038)
    (s : ℕ) (D : List ℕ) (dsum : ℕ) (hv : ValidState s D dsum) (_hs : s ≤ 99995) :
    ∀ rem p, dfsLoop step s D dsum rem p = true → 2 ≤ p →
      ∀ u, 1 < u → s * u ≤ 99995 → (∀ q, q.Prime → q ∣ u → p ≤ q) →
        digitProductSum (s * u) < 72038 := by
  intro rem
  induction rem with
  | zero =>
    intro p hloop _ u hu1 hsu hmin
    simp only [dfsLoop, band_eq_true, Nat.blt_eq, nat_mul, nat_div] at hloop
    exact leaf_sound hv hloop.1 hloop.2 hu1 hsu hmin
  | succ rem ih =>
    intro p hloop hp2 u hu1 hsu hmin
    unfold dfsLoop at hloop
    by_cases hspp : 99995 < s * p * p
    · rw [natBlt_true (show 99995 < Nat.mul (Nat.mul s p) p from hspp)] at hloop
      exact leaf_sound hv hspp hloop hu1 hsu hmin
    · rw [natBlt_false (show ¬ 99995 < Nat.mul (Nat.mul s p) p from hspp)] at hloop
      simp only [band_eq_true] at hloop
      let q := u.minFac
      have hqprime : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ u := Nat.minFac_dvd u
      have hpq : p ≤ q := hmin q hqprime hqdvd
      by_cases hqp : q = p
      · have hpprime : p.Prime := hqp ▸ hqprime
        have hp316 : p ≤ 316 := by
          have hpp : p * p ≤ s * p * p := by
            rw [Nat.mul_assoc]
            exact Nat.le_mul_of_pos_left (p * p) hv.1
          nlinarith
        have hprb : isPrime316 p = true := isPrime316_of_prime hpprime hp316
        have hst : step (s * p) (D ++ newDivs s p D) (dsum + sumDp (newDivs s p D)) p = true := by
          have h1 := hloop.1
          rw [hprb] at h1
          exact h1
        obtain ⟨u', hu'⟩ : p ∣ u := hqp ▸ hqdvd
        have hu'pos : 1 ≤ u' := by
          rcases Nat.eq_zero_or_pos u' with rfl | h
          · simp at hu'; omega
          · exact h
        have hsp_le : s * p ≤ 99995 := by nlinarith
        have hsu' : (s * p) * u' ≤ 99995 := by
          rw [Nat.mul_assoc, ← hu']
          exact hsu
        have hmin' : ∀ r, r.Prime → r ∣ u' → p ≤ r := fun r hr hrd =>
          hmin r hr (dvd_trans hrd (hu' ▸ dvd_mul_left u' p))
        have hv' := validState_mul_prime hv hpprime
        have hres := hstep (s * p) (D ++ newDivs s p D) (dsum + sumDp (newDivs s p D)) p
          hst hv' hp2 hsp_le u' hu'pos hsu' hmin'
        rwa [Nat.mul_assoc, ← hu'] at hres
      · have hmin' : ∀ r, r.Prime → r ∣ u → p + 1 ≤ r := by
          intro r hr hrd
          have hqr : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
          omega
        exact ih (p + 1) hloop.2 (by omega) u hu1 hsu hmin'

private lemma dfs_sound (fuel : ℕ) :
    ∀ s D dsum lo, dfs fuel s D dsum lo = true →
      ValidState s D dsum → 2 ≤ lo → s ≤ 99995 →
      ∀ u, 1 ≤ u → s * u ≤ 99995 → (∀ q, q.Prime → q ∣ u → lo ≤ q) →
        digitProductSum (s * u) < 72038 := by
  induction fuel with
  | zero =>
    intro s D dsum lo h
    simp [dfs] at h
  | succ f ih =>
    intro s D dsum lo h hv hlo hs u hu1 hsu hmin
    simp only [dfs, band_eq_true, Nat.blt_eq, nat_sub] at h
    by_cases hu : u = 1
    · subst hu
      rw [mul_one, validState_dps hv hs]
      exact h.1
    · exact dfsLoop_sound (dfs f) ih s D dsum hv hs (318 - lo) lo h.2 hlo u (by omega) hsu hmin

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s16 : dfs 12 16 [1, 2, 4, 8, 16] 21 2 = true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s8 : dfs 10 8 [1, 2, 4, 8] 15 3 = true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s4 : dfs 10 4 [1, 2, 4] 7 3 = true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s6 : dfs 10 6 [1, 2, 3, 6] 12 3 = true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s2 : dfs 8 2 [1, 2] 3 5 = true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private lemma cert_s1 : dfs 11 1 [1] 1 3 = true := rfl

private lemma dps_99996_ge : 72038 ≤ digitProductSum 99996 := by
  let L : Finset ℕ :=
    {1, 2, 3, 4, 6, 12, 13, 26, 39, 52, 78, 156, 641, 1282, 1923,
     2564, 3846, 7692, 8333, 16666, 24999, 33332, 49998, 99996}
  have hsub : L ⊆ (99996 : ℕ).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  have hsum : ∑ d ∈ L, (Nat.digits 10 d).prod = 72038 := by decide
  unfold digitProductSum
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset hsub

private lemma recordAt_five : recordAt (10 ^ 5 - 4) := by
  change recordAt 99996
  have hv1 : ValidState 1 [1] 1 := by
    refine ⟨by decide, by simp, fun d => by simp [Nat.dvd_one], by decide⟩
  have hv2 : ValidState 2 [1, 2] 3 := validState_mul_prime hv1 Nat.prime_two
  have hv4 : ValidState 4 [1, 2, 4] 7 := validState_mul_prime hv2 Nat.prime_two
  have hv8 : ValidState 8 [1, 2, 4, 8] 15 := validState_mul_prime hv4 Nat.prime_two
  have hv16 : ValidState 16 [1, 2, 4, 8, 16] 21 := validState_mul_prime hv8 Nat.prime_two
  have hv6 : ValidState 6 [1, 2, 3, 6] 12 := validState_mul_prime hv2 Nat.prime_three
  refine ⟨by decide, fun m hm0 hm => ?_⟩
  suffices hlt : digitProductSum m < 72038 from lt_of_lt_of_le hlt dps_99996_ge
  by_cases h16 : 16 ∣ m
  · obtain ⟨u, rfl⟩ := h16
    exact dfs_sound 12 16 [1, 2, 4, 8, 16] 21 2 cert_s16 hv16 (by decide) (by decide)
      u (by omega) (by omega) (fun q hq _ => hq.two_le)
  by_cases h8 : 8 ∣ m
  · obtain ⟨u, rfl⟩ := h8
    have hodd : ¬ 2 ∣ u := fun ⟨v, hv⟩ => h16 ⟨v, by omega⟩
    exact dfs_sound 10 8 [1, 2, 4, 8] 15 3 cert_s8 hv8 (by decide) (by decide)
      u (by omega) (by omega) (fun q hq hqu => by
        have h2 := hq.two_le
        have hne : q ≠ 2 := fun he => hodd (he ▸ hqu)
        omega)
  by_cases h4 : 4 ∣ m
  · obtain ⟨u, rfl⟩ := h4
    have hodd : ¬ 2 ∣ u := fun ⟨v, hv⟩ => h8 ⟨v, by omega⟩
    exact dfs_sound 10 4 [1, 2, 4] 7 3 cert_s4 hv4 (by decide) (by decide)
      u (by omega) (by omega) (fun q hq hqu => by
        have h2 := hq.two_le
        have hne : q ≠ 2 := fun he => hodd (he ▸ hqu)
        omega)
  by_cases h2 : 2 ∣ m
  · obtain ⟨u, rfl⟩ := h2
    have hodd : ¬ 2 ∣ u := fun ⟨v, hv⟩ => h4 ⟨v, by omega⟩
    by_cases h3 : 3 ∣ u
    · obtain ⟨v, rfl⟩ := h3
      have hoddv : ¬ 2 ∣ v := fun hv => hodd (dvd_mul_of_dvd_right hv 3)
      have hres := dfs_sound 10 6 [1, 2, 3, 6] 12 3 cert_s6 hv6 (by decide) (by decide)
        v (by omega) (by omega) (fun q hq hqv => by
          have hq2 := hq.two_le
          have hne : q ≠ 2 := fun he => hoddv (he ▸ hqv)
          omega)
      rw [← Nat.mul_assoc]
      exact hres
    · exact dfs_sound 8 2 [1, 2] 3 5 cert_s2 hv2 (by decide) (by decide)
        u (by omega) (by omega) (fun q hq hqu => by
          have hq2 := hq.two_le
          have hne2 : q ≠ 2 := fun he => hodd (he ▸ hqu)
          have hne3 : q ≠ 3 := fun he => h3 (he ▸ hqu)
          have hne4 : q ≠ 4 := fun he => by subst he; exact absurd hq (by decide)
          omega)
  · have hres := dfs_sound 11 1 [1] 1 3 cert_s1 hv1 (by decide) (by decide)
      m (by omega) (by omega) (fun q hq hqm => by
        have hq2 := hq.two_le
        have hne : q ≠ 2 := fun he => h2 (he ▸ hqm)
        omega)
    simpa using hres

/-- Record indices for `6 ≤ K ≤ 8`. -/
def H1 : Prop := ∀ K : ℕ, 6 ≤ K → K ≤ 8 → recordAt (10 ^ K - 4)

/-- Record indices for `9 ≤ K ≤ 11`. -/
def H2 : Prop := ∀ K : ℕ, 9 ≤ K → K ≤ 11 → recordAt (10 ^ K - 4)

/-- Record indices for `12 ≤ K ≤ 15`. -/
def H3 : Prop := ∀ K : ℕ, 12 ≤ K → K ≤ 15 → recordAt (10 ^ K - 4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 K hlo hhi
  by_cases h5 : K = 5
  · subst h5
    exact recordAt_five
  by_cases h8 : K ≤ 8
  · exact h1 K (by omega) h8
  by_cases h11 : K ≤ 11
  · exact h2 K (by omega) h11
  · exact h3 K (by omega) hhi

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1
