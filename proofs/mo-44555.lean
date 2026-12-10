import OMAStatements.S_mo_44555

namespace OMA.P_mo_44555

open OMA.S_mo_44555

private lemma sumNat_zero (n : Nat) : sumNat (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumNat; rw [ih]; omega

private lemma sumNat_congr {f g : Nat → Int} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumNat
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

private lemma sumNat_add (f g : Nat → Int) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumNat; rw [ih]; omega

private lemma sumNat_neg (f : Nat → Int) (n : Nat) :
    sumNat (fun k => -f k) n = -sumNat f n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumNat; rw [ih]; omega

private lemma sumNat_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumNat (fun k => c * f k) n = c * sumNat f n := by
  induction n with
  | zero => unfold sumNat; rw [Int.mul_zero]
  | succ k ih => unfold sumNat; rw [ih, Int.mul_add]

private lemma sumNat_extend {f : Nat → Int} {n m : Nat} (hnm : n ≤ m)
    (hz : ∀ k, n ≤ k → f k = 0) : sumNat f m = sumNat f n := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]
  | succ k ih =>
    by_cases h : n ≤ k
    · change sumNat f k + f k = sumNat f n
      rw [ih h, hz k h]
      omega
    · have hk : n = k + 1 := by omega
      rw [hk]

private lemma sumNat_shift (f : Nat → Int) (n : Nat) :
    sumNat (fun k => match k with | 0 => 0 | k' + 1 => f k') (n + 1) = sumNat f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumNat
    rw [ih]

private lemma bounded_mono {N M : Nat} {p : Poly2} (hNM : N ≤ M) (hN : Bounded N p) :
    Bounded M p := by
  intro i j hij
  apply hN i j
  omega

private lemma evalBound_extend {N M : Nat} {p : Poly2} (hNM : N ≤ M) (hN : Bounded N p)
    (c d : Int) : evalBound M p c d = evalBound N p c d := by
  unfold evalBound
  have hinner : ∀ i : Nat,
      sumNat (fun j => p i j * powInt c i * powInt d j) M =
      sumNat (fun j => p i j * powInt c i * powInt d j) N := by
    intro i
    apply sumNat_extend hNM
    intro j hj
    rw [hN i j (Or.inr hj), Int.zero_mul, Int.zero_mul]
  rw [sumNat_congr (fun i _ => hinner i)]
  apply sumNat_extend hNM
  intro i hi
  have hzi : ∀ j, j < N → p i j * powInt c i * powInt d j = 0 := by
    intro j _
    rw [hN i j (Or.inl hi), Int.zero_mul, Int.zero_mul]
  rw [sumNat_congr hzi, sumNat_zero]

private lemma evalBound_at_zero {N : Nat} (p : Poly2) :
    evalBound (N + 1) p 0 0 = p 0 0 := by
  unfold evalBound
  have hinner0 : sumNat (fun j => p 0 j * powInt 0 0 * powInt 0 j) (N + 1) = p 0 0 := by
    have hrest : ∀ j, 1 ≤ j → p 0 j * powInt 0 0 * powInt 0 j = 0 := by
      intro j hj
      cases j with
      | zero => omega
      | succ j' => unfold powInt; rw [Int.zero_mul, Int.mul_zero]
    rw [sumNat_extend (n := 1) (by omega) hrest]
    simp only [sumNat, powInt]
    omega
  have houter : ∀ i, 1 ≤ i →
      sumNat (fun j => p i j * powInt 0 i * powInt 0 j) (N + 1) = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i' =>
      have hzi : ∀ j, j < N + 1 → p (i' + 1) j * powInt 0 (i' + 1) * powInt 0 j = 0 := by
        intro j _
        unfold powInt
        rw [Int.zero_mul, Int.mul_zero, Int.zero_mul]
      rw [sumNat_congr hzi, sumNat_zero]
  rw [sumNat_extend (n := 1) (by omega) houter]
  change sumNat (fun i => sumNat (fun j => p i j * powInt 0 i * powInt 0 j) (N + 1)) 0 +
    sumNat (fun j => p 0 j * powInt 0 0 * powInt 0 j) (N + 1) = p 0 0
  rw [hinner0]
  simp only [sumNat]
  omega

private lemma evalBound_mulX (N : Nat) (p : Poly2) (hN : Bounded N p) (c d : Int) :
    evalBound (N + 1) (mulX p) c d = c * evalBound N p c d := by
  unfold evalBound
  have hstep : ∀ i : Nat,
      sumNat (fun j => mulX p i j * powInt c i * powInt d j) (N + 1) =
      match i with
      | 0 => 0
      | i' + 1 => c * sumNat (fun j => p i' j * powInt c i' * powInt d j) N := by
    intro i
    cases i with
    | zero =>
      have hz : ∀ j, j < N + 1 → mulX p 0 j * powInt c 0 * powInt d j = 0 := by
        intro j _
        unfold mulX; rw [Int.zero_mul, Int.zero_mul]
      rw [sumNat_congr hz, sumNat_zero]
    | succ i' =>
      have hterm : ∀ j, j < N + 1 →
          mulX p (i' + 1) j * powInt c (i' + 1) * powInt d j =
          c * (p i' j * powInt c i' * powInt d j) := by
        intro j _
        change p i' j * (c * powInt c i') * powInt d j = c * (p i' j * powInt c i' * powInt d j)
        rw [Int.mul_assoc, Int.mul_assoc]
        rw [← Int.mul_assoc (p i' j) c (powInt c i' * powInt d j)]
        rw [Int.mul_comm (p i' j) c, Int.mul_assoc, ← Int.mul_assoc (p i' j)]
      rw [sumNat_congr hterm, sumNat_mul_left]
      congr 1
      apply sumNat_extend (by omega)
      intro j hj
      rw [hN i' j (Or.inr hj), Int.zero_mul, Int.zero_mul]
  rw [sumNat_congr (fun i _ => hstep i), sumNat_shift, sumNat_mul_left]

private lemma evalBound_mulY (N : Nat) (p : Poly2) (hN : Bounded N p) (c d : Int) :
    evalBound (N + 1) (mulY p) c d = d * evalBound N p c d := by
  unfold evalBound
  have hstep : ∀ i : Nat,
      sumNat (fun j => mulY p i j * powInt c i * powInt d j) (N + 1) =
      d * sumNat (fun j => p i j * powInt c i * powInt d j) N := by
    intro i
    have hinner : ∀ j : Nat,
        mulY p i j * powInt c i * powInt d j =
        match j with
        | 0 => 0
        | j' + 1 => d * (p i j' * powInt c i * powInt d j') := by
      intro j
      cases j with
      | zero => unfold mulY; rw [Int.zero_mul, Int.zero_mul]
      | succ j' =>
        change p i j' * powInt c i * (d * powInt d j') = d * (p i j' * powInt c i * powInt d j')
        rw [← Int.mul_assoc (p i j' * powInt c i) d (powInt d j')]
        rw [Int.mul_comm (p i j' * powInt c i) d, Int.mul_assoc]
    rw [sumNat_congr (fun j _ => hinner j), sumNat_shift, sumNat_mul_left]
  rw [sumNat_congr (fun i _ => hstep i), sumNat_mul_left]
  congr 1
  apply sumNat_extend (by omega)
  intro i hi
  have hz : ∀ j, j < N → p i j * powInt c i * powInt d j = 0 := by
    intro j _
    rw [hN i j (Or.inl hi), Int.zero_mul, Int.zero_mul]
  rw [sumNat_congr hz, sumNat_zero]

private lemma evalBound_neg (N : Nat) (p : Poly2) (c d : Int) :
    evalBound N (pNeg p) c d = -evalBound N p c d := by
  unfold evalBound
  have hinner : ∀ i : Nat,
      sumNat (fun j => pNeg p i j * powInt c i * powInt d j) N =
      -sumNat (fun j => p i j * powInt c i * powInt d j) N := by
    intro i
    have ht : ∀ j, j < N → pNeg p i j * powInt c i * powInt d j =
        -(p i j * powInt c i * powInt d j) := by
      intro j _
      unfold pNeg
      rw [Int.neg_mul, Int.neg_mul]
    rw [sumNat_congr ht, sumNat_neg]
  rw [sumNat_congr (fun i _ => hinner i), sumNat_neg]

private lemma bounded_mulX {N : Nat} {p : Poly2} (hN : Bounded N p) :
    Bounded (N + 1) (mulX p) := by
  intro i j hij
  cases i with
  | zero => rfl
  | succ i' =>
    unfold mulX
    apply hN i' j
    omega

private lemma bounded_mulY {N : Nat} {p : Poly2} (hN : Bounded N p) :
    Bounded (N + 1) (mulY p) := by
  intro i j hij
  cases j with
  | zero => rfl
  | succ j' =>
    unfold mulY
    apply hN i j'
    omega

private lemma bounded_neg {N : Nat} {p : Poly2} (hN : Bounded N p) :
    Bounded N (pNeg p) := by
  intro i j hij
  unfold pNeg
  rw [hN i j hij]
  rfl

private lemma bounded_const (c : Int) : Bounded 1 (pConst c) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ i' => rfl

private lemma inPointIdeal_zero_iff (p : Poly2) :
    inPointIdeal 0 0 p ↔ FinSupp2 p ∧ p 0 0 = 0 := by
  constructor
  · rintro ⟨N, hN, hev⟩
    refine ⟨⟨N, hN⟩, ?_⟩
    have h1 := evalBound_extend (M := N + 1) (by omega) hN 0 0
    rw [evalBound_at_zero, hev] at h1
    exact h1
  · rintro ⟨⟨N, hN⟩, hp0⟩
    refine ⟨N + 1, bounded_mono (by omega) hN, ?_⟩
    rw [evalBound_at_zero, hp0]

private lemma koszulD1_inj (f : Poly2) (h : koszulD1 f = (pZero, pZero)) : f = pZero := by
  funext i j
  have hx := congrFun (congrFun (congrArg Prod.snd h) (i + 1)) j
  exact hx

private lemma koszul_exact_A2 (g h : Poly2) (_hg : FinSupp2 g) (hh : FinSupp2 h) :
    koszulD0 (g, h) = pZero ↔ ∃ f : Poly2, FinSupp2 f ∧ koszulD1 f = (g, h) := by
  constructor
  · intro hgh
    let f : Poly2 := fun i j => h (i + 1) j
    have hf : FinSupp2 f := by
      rcases hh with ⟨N, hN⟩
      refine ⟨N, fun i j hij => ?_⟩
      apply hN (i + 1) j
      omega
    refine ⟨f, hf, ?_⟩
    apply Prod.ext
    · funext i j
      cases j with
      | zero =>
        have h0 := congrFun (congrFun hgh (i + 1)) 0
        unfold koszulD0 pAdd mulX mulY pZero at h0
        dsimp only at h0
        unfold koszulD1 pNeg mulY
        dsimp only
        omega
      | succ j' =>
        have h1 := congrFun (congrFun hgh (i + 1)) (j' + 1)
        unfold koszulD0 pAdd mulX mulY pZero at h1
        dsimp only at h1
        unfold koszulD1 pNeg mulY
        dsimp only [f]
        omega
    · funext i j
      cases i with
      | zero =>
        have h0 := congrFun (congrFun hgh 0) (j + 1)
        unfold koszulD0 pAdd mulX mulY pZero at h0
        dsimp only at h0
        unfold koszulD1 mulX
        dsimp only
        omega
      | succ i' =>
        rfl
  · rintro ⟨f, _, hf⟩
    rw [← hf]
    funext i j
    unfold koszulD0 koszulD1 pAdd pNeg mulX mulY pZero
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => dsimp only; omega
    | succ i' =>
      cases j with
      | zero => dsimp only; omega
      | succ j' => dsimp only; omega

private lemma koszulD1_preserves_ideal (c d : Int) (f : Poly2) (hf : inPointIdeal c d f) :
    inPointIdeal c d (koszulD1 f).1 ∧ inPointIdeal c d (koszulD1 f).2 := by
  rcases hf with ⟨N, hN, hev⟩
  constructor
  · refine ⟨N + 1, bounded_neg (bounded_mulY hN), ?_⟩
    unfold koszulD1; dsimp only
    rw [evalBound_neg, evalBound_mulY N f hN c d, hev, Int.mul_zero]
    rfl
  · refine ⟨N + 1, bounded_mulX hN, ?_⟩
    unfold koszulD1; dsimp only
    rw [evalBound_mulX N f hN c d, hev, Int.mul_zero]

end OMA.P_mo_44555

open OMA.S_mo_44555 OMA.P_mo_44555 in
theorem OMA.solution : type_of% @OMA.S_mo_44555.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: exactness of the Koszul free resolution of I_P = (x, y)
    refine ⟨?_, koszulD1_inj, ?_, koszul_exact_A2, ?_⟩
    · rintro f ⟨N, hN⟩
      exact ⟨⟨N + 1, bounded_neg (bounded_mulY hN)⟩, ⟨N + 1, bounded_mulX hN⟩⟩
    · intro f
      funext i j
      unfold koszulD0 koszulD1 pAdd pNeg mulX mulY pZero
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' => dsimp only; omega
      | succ i' =>
        cases j with
        | zero => dsimp only; omega
        | succ j' => dsimp only; omega
    · intro p
      rw [inPointIdeal_zero_iff]
      constructor
      · rintro ⟨⟨N, hN⟩, hp0⟩
        let g : Poly2 := fun i j => p (i + 1) j
        let h : Poly2 := fun i j => match i with | 0 => p 0 (j + 1) | _ + 1 => 0
        have hg : FinSupp2 g := ⟨N, fun i j hij => hN (i + 1) j (by omega)⟩
        have hh : FinSupp2 h := ⟨N, fun i j hij => by
          cases i with
          | zero => exact hN 0 (j + 1) (by omega)
          | succ i' => rfl⟩
        refine ⟨g, h, hg, hh, ?_⟩
        funext i j
        unfold koszulD0 pAdd mulX mulY
        cases i with
        | zero =>
          cases j with
          | zero => dsimp only; omega
          | succ j' => dsimp only [h]; omega
        | succ i' =>
          cases j with
          | zero => dsimp only [g]; omega
          | succ j' => dsimp only [g, h]; omega
      · rintro ⟨g, h, ⟨Ng, hNg⟩, ⟨Nh, hNh⟩, rfl⟩
        constructor
        · refine ⟨max Ng Nh + 1, fun i j hij => ?_⟩
          unfold koszulD0 pAdd
          have hx : mulX g i j = 0 :=
            bounded_mulX (bounded_mono (Nat.le_max_left Ng Nh) hNg) i j hij
          have hy : mulY h i j = 0 :=
            bounded_mulY (bounded_mono (Nat.le_max_right Ng Nh) hNh) i j hij
          rw [hx, hy]
          rfl
        · rfl
  · -- Part 2: Tor_1^A(I_P, I_Q) = 0 for all Q = (c, d) in A^2 (both Q != P and Q = P)
    intro c d
    exact ⟨koszulD1_preserves_ideal c d, fun f _ hf => koszulD1_inj f hf⟩
  · -- Part 3: ker(I_P tensor I_Q -> I_P I_Q) = Tor_1^A(I_P, k_Q)
    have htau1 : inPointIdeal 0 0 tauGen.1 := by
      rw [inPointIdeal_zero_iff]
      exact ⟨⟨2, bounded_mulY (bounded_const 1)⟩, rfl⟩
    have htau2 : inPointIdeal 0 0 tauGen.2 := by
      rw [inPointIdeal_zero_iff]
      exact ⟨⟨2, bounded_neg (bounded_mulX (bounded_const 1))⟩, rfl⟩
    have htau0 : koszulD0 tauGen = pZero := by
      funext i j
      unfold koszulD0 tauGen pAdd pNeg mulX mulY pConst pZero
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          cases j' with
          | zero => rfl
          | succ _ => rfl
      | succ i' =>
        cases j with
        | zero =>
          cases i' with
          | zero => rfl
          | succ _ => rfl
        | succ j' =>
          cases i' with
          | zero =>
            cases j' with
            | zero => decide
            | succ _ => rfl
          | succ _ => rfl
    refine ⟨?_, htau1, htau2, htau0, ?_, ?_, ?_, ?_, ?_⟩
    · -- Q != P: ker(I_P tensor I_Q -> I_P I_Q) = 0
      intro c d hcd g h hg hh hgh
      rcases hg with ⟨Ng, hNg, hevg⟩
      rcases hh with ⟨Nh, hNh, hevh⟩
      rcases (koszul_exact_A2 g h ⟨Ng, hNg⟩ ⟨Nh, hNh⟩).mp hgh with ⟨f, ⟨Nf, hNf⟩, hf⟩
      have hfg : pNeg (mulY f) = g := congrArg Prod.fst hf
      have hfh : mulX f = h := congrArg Prod.snd hf
      have hev_g : -d * evalBound Nf f c d = 0 := by
        have h1 : evalBound (max Ng (Nf + 1)) g c d = 0 := by
          rw [evalBound_extend (Nat.le_max_left Ng (Nf + 1)) hNg, hevg]
        have h2 : evalBound (max Ng (Nf + 1)) (pNeg (mulY f)) c d =
            evalBound (Nf + 1) (pNeg (mulY f)) c d :=
          evalBound_extend (Nat.le_max_right Ng (Nf + 1)) (bounded_neg (bounded_mulY hNf)) c d
        rw [← hfg, h2, evalBound_neg, evalBound_mulY Nf f hNf c d] at h1
        rw [Int.neg_mul]
        exact h1
      have hev_h : c * evalBound Nf f c d = 0 := by
        have h1 : evalBound (max Nh (Nf + 1)) h c d = 0 := by
          rw [evalBound_extend (Nat.le_max_left Nh (Nf + 1)) hNh, hevh]
        have h2 : evalBound (max Nh (Nf + 1)) (mulX f) c d =
            evalBound (Nf + 1) (mulX f) c d :=
          evalBound_extend (Nat.le_max_right Nh (Nf + 1)) (bounded_mulX hNf) c d
        rw [← hfh, h2, evalBound_mulX Nf f hNf c d] at h1
        exact h1
      have hfev : evalBound Nf f c d = 0 := by
        by_cases hc : c = 0
        · have hd : d ≠ 0 := by
            intro hd0; apply hcd; rw [hc, hd0]
          rcases Int.mul_eq_zero.mp hev_g with hnd | hf0
          · omega
          · exact hf0
        · rcases Int.mul_eq_zero.mp hev_h with hc0 | hf0
          · exact False.elim (hc hc0)
          · exact hf0
      exact ⟨f, ⟨Nf, hNf, hfev⟩, hf⟩
    · -- tauGen not in d_1(I_P)
      rintro ⟨f, hf, hftau⟩
      rw [inPointIdeal_zero_iff] at hf
      have h10 := congrFun (congrFun (congrArg Prod.snd hftau) 1) 0
      simp only [koszulD1, tauGen, pNeg, mulX, pConst] at h10
      have hf0 := hf.2
      omega
    · -- x * tauGen in d_1(I_P)
      refine ⟨pNeg (mulX (pConst 1)), ?_, ?_⟩
      · rw [inPointIdeal_zero_iff]
        exact ⟨⟨2, bounded_neg (bounded_mulX (bounded_const 1))⟩, rfl⟩
      · apply Prod.ext
        · funext i j
          unfold koszulD1 tauGen pNeg mulX mulY pConst
          cases i with
          | zero =>
            cases j with
            | zero => rfl
            | succ _ => rfl
          | succ i' =>
            cases j with
            | zero => rfl
            | succ j' =>
              cases i' with
              | zero =>
                cases j' with
                | zero => decide
                | succ _ => rfl
              | succ _ => rfl
        · rfl
    · -- y * tauGen in d_1(I_P)
      refine ⟨pNeg (mulY (pConst 1)), ?_, ?_⟩
      · rw [inPointIdeal_zero_iff]
        exact ⟨⟨2, bounded_neg (bounded_mulY (bounded_const 1))⟩, rfl⟩
      · apply Prod.ext
        · funext i j
          unfold koszulD1 tauGen pNeg mulY pConst
          cases j with
          | zero => dsimp only; omega
          | succ j' =>
            cases j' with
            | zero => dsimp only; omega
            | succ j'' =>
              cases i with
              | zero =>
                cases j'' with
                | zero => decide
                | succ _ => dsimp only; omega
              | succ _ => dsimp only; omega
        · funext i j
          unfold koszulD1 tauGen pNeg mulX mulY pConst
          cases i with
          | zero => cases j <;> simp
          | succ i' =>
            cases j with
            | zero => simp
            | succ j' =>
              cases i' with
              | zero =>
                cases j' with
                | zero => decide
                | succ _ => simp
              | succ _ => simp
    · -- Decomposition of ker(I_P tensor I_P -> I_P^2) as c * tauGen + d_1(f0)
      intro g h hg hh hgh
      rw [inPointIdeal_zero_iff] at hg hh
      rcases (koszul_exact_A2 g h hg.1 hh.1).mp hgh with ⟨f, ⟨Nf, hNf⟩, hf⟩
      let c : Int := -f 0 0
      let f0 : Poly2 := pAdd f (pConst c)
      have hf0 : inPointIdeal 0 0 f0 := by
        rw [inPointIdeal_zero_iff]
        constructor
        · refine ⟨max Nf 1, fun i j hij => ?_⟩
          dsimp only [f0]
          unfold pAdd
          rw [hNf i j (by omega), bounded_const c i j (by omega)]
          rfl
        · change f 0 0 + (-f 0 0) = 0; omega
      refine ⟨c, f0, hf0, ?_, ?_⟩
      · have hfg : (koszulD1 f).1 = g := congrArg Prod.fst hf
        rw [← hfg]
        funext i j
        dsimp only [f0, c]
        unfold koszulD1 tauGen pAdd pSmul pNeg mulY pConst
        cases j with
        | zero => simp
        | succ j' =>
          cases i with
          | zero =>
            cases j' with
            | zero => simp; omega
            | succ _ => simp
          | succ _ => simp
      · have hfh : (koszulD1 f).2 = h := congrArg Prod.snd hf
        rw [← hfh]
        funext i j
        dsimp only [f0, c]
        unfold koszulD1 tauGen pAdd pSmul pNeg mulX pConst
        cases i with
        | zero => simp
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => simp; omega
            | succ _ => simp
          | succ _ => simp
    · -- Uniqueness of c in Z (so ker(I_P tensor I_P -> I_P^2) = Z)
      intro c1 c2 f1 f2 hf1 hf2 _ h2
      rw [inPointIdeal_zero_iff] at hf1 hf2
      have h10 := congrFun (congrFun h2 1) 0
      unfold pAdd pSmul tauGen koszulD1 pNeg mulX pConst at h10
      simp at h10
      have h1 := hf1.2
      have h2' := hf2.2
      omega
