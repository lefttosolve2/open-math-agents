import OMAStatements.S_mo_265546

namespace OMA.P_mo_265546

open OMA.S_mo_265546

/-!
## Part 1: Binary Length & Smash Arithmetic
-/

private theorem bitLen_zero : bitLen 0 = 0 := by
  simp [bitLen]

private theorem bitLen_succ (n : Nat) : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by
  rw [bitLen]

private theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero =>
          simp [bitLen_zero]
      | succ n =>
          rw [bitLen_succ]
          have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
          have hih := ih ((n + 1) / 2) hlt
          have hpow : 2 ^ (bitLen ((n + 1) / 2) + 1) = 2 * 2 ^ bitLen ((n + 1) / 2) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow]
          omega

private theorem bitLen_mono : ∀ {m n : Nat}, m ≤ n → bitLen m ≤ bitLen n := by
  intro m n
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
      intro hmn
      cases m with
      | zero =>
          rw [bitLen_zero]
          exact Nat.zero_le _
      | succ m =>
          cases n with
          | zero => omega
          | succ n =>
              rw [bitLen_succ m, bitLen_succ n]
              have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
              have hdiv : (m + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right hmn
              exact Nat.succ_le_succ (ih ((n + 1) / 2) hlt hdiv)

private theorem bitLen_two_mul_add_one (n : Nat) : bitLen (2 * n + 1) = bitLen n + 1 := by
  rw [bitLen_succ (2 * n)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]

private theorem bitLen_two_mul_le (n : Nat) : bitLen (2 * n) ≤ bitLen n + 1 := by
  cases n with
  | zero =>
      simp [bitLen_zero]
  | succ k =>
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq, bitLen_succ]
      have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv]
      exact Nat.le_refl _

private theorem bitLen_two_pow : ∀ k : Nat, bitLen (2 ^ k) = k + 1
  | 0 => by
      simp [bitLen]
  | k + 1 => by
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
      have hpred : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
      rw [hpred, bitLen_succ]
      have hdiv : (2 ^ (k + 1) - 1 + 1) / 2 = 2 ^ k := by
        rw [← hpred, Nat.pow_succ]
        omega
      rw [hdiv, bitLen_two_pow k]

private theorem bitLen_smashHF (x y : Nat) : bitLen (smashHF x y) = bitLen x * bitLen y + 1 :=
  bitLen_two_pow (bitLen x * bitLen y)

/-!
## Part 2: Tuple Helpers & Fixed-Degree Polynomial Length and Time Bounds
-/

private theorem le_maxNatTuple : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ maxNatTuple v
  | 0, _, i => Fin.elim0 i
  | k + 1, v, i => by
      simp only [maxNatTuple]
      by_cases hi : i.1 < k
      · have h1 := le_maxNatTuple (fun j : Fin k => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, hi⟩
        exact Nat.le_trans h1 (Nat.le_max_left _ _)
      · have hi2 := i.2
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact Nat.le_max_right _ _

private theorem maxNatTuple_le : ∀ {k : Nat} (v : Fin k → Nat) (M : Nat),
    (∀ i : Fin k, v i ≤ M) → maxNatTuple v ≤ M
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, v, M, h => by
      simp only [maxNatTuple]
      exact Nat.max_le.2 ⟨maxNatTuple_le _ M (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
        h ⟨k, Nat.lt_succ_self k⟩⟩

private theorem sumNatTuple_le : ∀ {k : Nat} (v : Fin k → Nat) (M : Nat),
    (∀ i : Fin k, v i ≤ M) → sumNatTuple v ≤ k * M
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, v, M, h => by
      simp only [sumNatTuple]
      have h1 := sumNatTuple_le (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) M
        (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have h2 := h ⟨k, Nat.lt_succ_self k⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add h1 h2

private theorem fin_exists_max :
    ∀ {m : Nat} {P : Fin m → Nat → Prop},
      (∀ j r₁ r₂, r₁ ≤ r₂ → P j r₁ → P j r₂) →
      (∀ j : Fin m, ∃ r, P j r) →
      ∃ R, ∀ j : Fin m, P j R
  | 0, _, _, _ => ⟨0, fun j => Fin.elim0 j⟩
  | m + 1, P, hmono, hex => by
      rcases fin_exists_max
        (P := fun j : Fin m => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hmono ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hex ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with ⟨R₁, hR₁⟩
      rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨R₂, hR₂⟩
      refine ⟨Nat.max R₁ R₂, fun j => ?_⟩
      by_cases hj : j.1 < m
      · exact hmono j R₁ _ (Nat.le_max_left R₁ R₂) (hR₁ ⟨j.1, hj⟩)
      · have hj2 := j.2
        have heq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hmono _ R₂ _ (Nat.le_max_right R₁ R₂) hR₂

private theorem cobham_bounds :
    ∀ {k : Nat} (f : Cobham k), ∃ C : Nat, ∀ v : Fin k → Nat,
      bitLen (evalCobham f v) ≤ C * (maxBitLen v + 1) ^ lenDeg f ∧
      cobhamTime f v ≤ C * (maxBitLen v + 1) ^ timeDeg f
  | _, Cobham.zero =>
      ⟨1, fun _ => by simp [evalCobham, cobhamTime, lenDeg, timeDeg, bitLen_zero]⟩
  | _, Cobham.s0 =>
      ⟨1, fun v => by
        simp only [evalCobham, cobhamTime, lenDeg, timeDeg, Nat.one_mul, Nat.pow_one]
        have hmb : bitLen (v ⟨0, by decide⟩) ≤ maxBitLen v :=
          le_maxNatTuple (fun i => bitLen (v i)) ⟨0, by decide⟩
        exact ⟨Nat.le_trans (bitLen_two_mul_le _) (Nat.succ_le_succ hmb), Nat.succ_le_succ hmb⟩⟩
  | _, Cobham.s1 =>
      ⟨1, fun v => by
        simp only [evalCobham, cobhamTime, lenDeg, timeDeg, Nat.one_mul, Nat.pow_one]
        have hmb : bitLen (v ⟨0, by decide⟩) ≤ maxBitLen v :=
          le_maxNatTuple (fun i => bitLen (v i)) ⟨0, by decide⟩
        rw [bitLen_two_mul_add_one]
        exact ⟨Nat.succ_le_succ hmb, Nat.succ_le_succ hmb⟩⟩
  | _, Cobham.proj i =>
      ⟨1, fun v => by
        simp only [evalCobham, cobhamTime, lenDeg, timeDeg, Nat.one_mul, Nat.pow_one]
        have hmb : bitLen (v i) ≤ maxBitLen v := le_maxNatTuple (fun j => bitLen (v j)) i
        exact ⟨Nat.le_trans hmb (Nat.le_succ _), Nat.succ_le_succ hmb⟩⟩
  | _, Cobham.smash a b => by
      rcases cobham_bounds a with ⟨Ca, hCa⟩
      rcases cobham_bounds b with ⟨Cb, hCb⟩
      refine ⟨Ca + Cb + (Ca + 1) * (Cb + 1), fun v => ?_⟩
      let L := maxBitLen v + 1
      have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      have hpow1 : 1 ≤ L ^ (lenDeg a + lenDeg b) := Nat.pow_pos hLpos
      rcases hCa v with ⟨hLa, hTa⟩
      rcases hCb v with ⟨hLb, hTb⟩
      have hLa1 : bitLen (evalCobham a v) + 1 ≤ (Ca + 1) * L ^ lenDeg a := by
        have h1 : 1 ≤ L ^ lenDeg a := Nat.pow_pos hLpos
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hLa h1
      have hLb1 : bitLen (evalCobham b v) + 1 ≤ (Cb + 1) * L ^ lenDeg b := by
        have h1 : 1 ≤ L ^ lenDeg b := Nat.pow_pos hLpos
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hLb h1
      have hProd : (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) ≤
          (Ca + 1) * (Cb + 1) * L ^ (lenDeg a + lenDeg b) := by
        have hm := Nat.mul_le_mul hLa1 hLb1
        have hr : (Ca + 1) * L ^ lenDeg a * ((Cb + 1) * L ^ lenDeg b) =
            (Ca + 1) * (Cb + 1) * L ^ (lenDeg a + lenDeg b) := by
          rw [Nat.pow_add]
          ac_rfl
        rw [hr] at hm
        exact hm
      constructor
      · simp only [evalCobham, lenDeg, bitLen_smashHF]
        have hmul : bitLen (evalCobham a v) * bitLen (evalCobham b v) + 1 ≤
            (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) := by
          have : (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) =
              bitLen (evalCobham a v) * bitLen (evalCobham b v) +
              bitLen (evalCobham a v) + bitLen (evalCobham b v) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          omega
        exact Nat.le_trans hmul (Nat.le_trans hProd
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
      · simp only [cobhamTime, timeDeg]
        let D := Nat.max (Nat.max (timeDeg a) (timeDeg b)) (lenDeg a + lenDeg b)
        have hTa' : cobhamTime a v ≤ Ca * L ^ D :=
          Nat.le_trans hTa (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hLpos (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
        have hTb' : cobhamTime b v ≤ Cb * L ^ D :=
          Nat.le_trans hTb (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hLpos (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
        have hP' : (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) ≤
            (Ca + 1) * (Cb + 1) * L ^ D :=
          Nat.le_trans hProd (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)))
        have hsum : cobhamTime a v + cobhamTime b v +
            (bitLen (evalCobham a v) + 1) * (bitLen (evalCobham b v) + 1) ≤
            Ca * L ^ D + Cb * L ^ D + (Ca + 1) * (Cb + 1) * L ^ D :=
          Nat.add_le_add (Nat.add_le_add hTa' hTb') hP'
        have hfac : Ca * L ^ D + Cb * L ^ D + (Ca + 1) * (Cb + 1) * L ^ D =
            (Ca + Cb + (Ca + 1) * (Cb + 1)) * L ^ D := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        rw [hfac] at hsum
        exact hsum
  | k, Cobham.comp (m := m) g hs => by
      rcases cobham_bounds g with ⟨Cg, hCg⟩
      have hHs : ∃ Ch : Nat, ∀ (j : Fin m) (v : Fin k → Nat),
          bitLen (evalCobham (hs j) v) ≤ Ch * (maxBitLen v + 1) ^ lenDeg (hs j) ∧
          cobhamTime (hs j) v ≤ Ch * (maxBitLen v + 1) ^ timeDeg (hs j) := by
        apply fin_exists_max
        · intro j r₁ r₂ hr h v
          exact ⟨Nat.le_trans (h v).1 (Nat.mul_le_mul_right _ hr),
            Nat.le_trans (h v).2 (Nat.mul_le_mul_right _ hr)⟩
        · intro j
          exact cobham_bounds (hs j)
      rcases hHs with ⟨Ch, hCh⟩
      let dh := maxNatTuple (fun j => lenDeg (hs j))
      let th := maxNatTuple (fun j => timeDeg (hs j))
      let C := m * Ch + Cg * (Ch + 1) ^ lenDeg g + Cg * (Ch + 1) ^ timeDeg g
      refine ⟨C, fun v => ?_⟩
      let L := maxBitLen v + 1
      have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      let w : Fin m → Nat := fun j => evalCobham (hs j) v
      have hmaxW : maxBitLen w ≤ Ch * L ^ dh := by
        apply maxNatTuple_le
        intro j
        exact Nat.le_trans (hCh j v).1
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (le_maxNatTuple (fun i => lenDeg (hs i)) j)))
      have hmaxW1 : maxBitLen w + 1 ≤ (Ch + 1) * L ^ dh := by
        have h1 : 1 ≤ L ^ dh := Nat.pow_pos hLpos
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hmaxW h1
      rcases hCg w with ⟨hLg, hTg⟩
      constructor
      · simp only [evalCobham, lenDeg]
        have hpow : (maxBitLen w + 1) ^ lenDeg g ≤ (Ch + 1) ^ lenDeg g * L ^ (lenDeg g * dh) := by
          have h1 := Nat.pow_le_pow_left hmaxW1 (lenDeg g)
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dh (lenDeg g)] at h1
          exact h1
        have h1 : bitLen (evalCobham g w) ≤ Cg * (Ch + 1) ^ lenDeg g * L ^ (lenDeg g * dh) := by
          have := Nat.le_trans hLg (Nat.mul_le_mul_left Cg hpow)
          rwa [← Nat.mul_assoc] at this
        have hCge : Cg * (Ch + 1) ^ lenDeg g ≤ C := by omega
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hCge)
      · simp only [cobhamTime, timeDeg]
        let D := Nat.max th (timeDeg g * dh)
        have hsumHs : sumNatTuple (fun j => cobhamTime (hs j) v) ≤ m * Ch * L ^ D := by
          have h1 : sumNatTuple (fun j => cobhamTime (hs j) v) ≤ m * (Ch * L ^ D) := by
            apply sumNatTuple_le
            intro j
            exact Nat.le_trans (hCh j v).2
              (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right hLpos
                  (Nat.le_trans (le_maxNatTuple (fun i => timeDeg (hs i)) j) (Nat.le_max_left _ _))))
          rwa [← Nat.mul_assoc] at h1
        have hpow : (maxBitLen w + 1) ^ timeDeg g ≤ (Ch + 1) ^ timeDeg g * L ^ (timeDeg g * dh) := by
          have h1 := Nat.pow_le_pow_left hmaxW1 (timeDeg g)
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dh (timeDeg g)] at h1
          exact h1
        have hTg' : cobhamTime g w ≤ Cg * (Ch + 1) ^ timeDeg g * L ^ D := by
          have h1 : cobhamTime g w ≤ Cg * (Ch + 1) ^ timeDeg g * L ^ (timeDeg g * dh) := by
            have := Nat.le_trans hTg (Nat.mul_le_mul_left Cg hpow)
            rwa [← Nat.mul_assoc] at this
          exact Nat.le_trans h1
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)))
        have htot : sumNatTuple (fun j => cobhamTime (hs j) v) + cobhamTime g w ≤
            (m * Ch + Cg * (Ch + 1) ^ timeDeg g) * L ^ D := by
          rw [Nat.add_mul]
          exact Nat.add_le_add hsumHs hTg'
        have hCge : m * Ch + Cg * (Ch + 1) ^ timeDeg g ≤ C := by omega
        exact Nat.le_trans htot (Nat.mul_le_mul_right _ hCge)
  | k + 1, Cobham.brn base step0 step1 bound => by
      rcases cobham_bounds base with ⟨Cbase, hCbase⟩
      rcases cobham_bounds step0 with ⟨Cs0, hCs0⟩
      rcases cobham_bounds step1 with ⟨Cs1, hCs1⟩
      rcases cobham_bounds bound with ⟨Cbd, hCbd⟩
      let dLen := Nat.max (lenDeg base) (lenDeg bound)
      let dOut := Nat.max 1 dLen
      let dStep := Nat.max (timeDeg step0) (timeDeg step1)
      let Dstep := Nat.max (timeDeg bound) (Nat.max (lenDeg bound) (dOut * dStep))
      let C_out := Nat.max Cbase Cbd
      let C_step := Nat.max Cs0 Cs1
      let K := C_step * (C_out + 1) ^ dStep + Cbd + Cbd + 1
      let C := Nat.max C_out (Cbase + K)
      have hBrnLen : ∀ (u : Fin k → Nat) (y : Nat),
          bitLen (evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1)
            (evalCobham bound) u y) ≤
          C_out * (Nat.max (maxBitLen u) (bitLen y) + 1) ^ dLen := by
        intro u y
        let L := Nat.max (maxBitLen u) (bitLen y) + 1
        have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
        cases y with
        | zero =>
            rw [evalBrnRec]
            have h1 := (hCbase u).1
            have hmu : maxBitLen u + 1 ≤ L := Nat.succ_le_succ (Nat.le_max_left _ _)
            exact Nat.le_trans h1
              (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left Cbase Cbd))
                (Nat.mul_le_mul_left _
                  (Nat.le_trans (Nat.pow_le_pow_left hmu (lenDeg base))
                    (Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _)))))
        | succ y =>
            let bdArg : Fin (k + 1) → Nat := fun i =>
              if h : i.1 < k then u ⟨i.1, h⟩ else y + 1
            have hmin : evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1)
                (evalCobham bound) u (y + 1) ≤ evalCobham bound bdArg := by
              rw [evalBrnRec]
              exact Nat.min_le_right _ _
            have hmb : maxBitLen bdArg ≤ Nat.max (maxBitLen u) (bitLen (y + 1)) := by
              apply maxNatTuple_le
              intro i
              by_cases hi : i.1 < k
              · simp only [bdArg, hi, ↓reduceDIte]
                exact Nat.le_trans (le_maxNatTuple (fun j => bitLen (u j)) ⟨i.1, hi⟩)
                  (Nat.le_max_left _ _)
              · simp only [bdArg, hi, ↓reduceDIte]
                exact Nat.le_max_right _ _
            have hbd := (hCbd bdArg).1
            exact Nat.le_trans (bitLen_mono hmin)
              (Nat.le_trans hbd
                (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right Cbase Cbd))
                  (Nat.mul_le_mul_left _
                    (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hmb) (lenDeg bound))
                      (Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _))))))
      have hBrnTime : ∀ (u : Fin k → Nat) (y : Nat),
          evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1) (evalCobham bound)
            (cobhamTime base) (cobhamTime step0) (cobhamTime step1) (cobhamTime bound) u y ≤
          cobhamTime base u +
            bitLen y * (K * (Nat.max (maxBitLen u) (bitLen y) + 1) ^ Dstep) := by
        intro u y
        induction y using Nat.strongRecOn with
        | ind y ih =>
            cases y with
            | zero =>
                rw [evalBrnTime, bitLen_zero]
                simp
            | succ y =>
                rw [evalBrnTime]
                let L := Nat.max (maxBitLen u) (bitLen (y + 1)) + 1
                have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
                have hdiv_lt : (y + 1) / 2 < y + 1 := Nat.div_lt_self (Nat.succ_pos y) (by decide)
                have hdiv_le : (y + 1) / 2 ≤ y + 1 := Nat.le_of_lt hdiv_lt
                have hbl_div : bitLen ((y + 1) / 2) ≤ bitLen (y + 1) := bitLen_mono hdiv_le
                have hLdiv : Nat.max (maxBitLen u) (bitLen ((y + 1) / 2)) + 1 ≤ L :=
                  Nat.succ_le_succ (Nat.max_le.2 ⟨Nat.le_max_left _ _,
                    Nat.le_trans hbl_div (Nat.le_max_right _ _)⟩)
                have hrec_ih : evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1)
                    (evalCobham bound) (cobhamTime base) (cobhamTime step0) (cobhamTime step1)
                    (cobhamTime bound) u ((y + 1) / 2) ≤
                    cobhamTime base u + bitLen ((y + 1) / 2) * (K * L ^ Dstep) := by
                  have h1 := ih ((y + 1) / 2) hdiv_lt
                  exact Nat.le_trans h1
                    (Nat.add_le_add_left
                      (Nat.mul_le_mul_left _
                        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLdiv Dstep))) _)
                let prev := evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1)
                  (evalCobham bound) u ((y + 1) / 2)
                let stepArg : Fin (k + 2) → Nat := fun i =>
                  if h : i.1 < k then u ⟨i.1, h⟩
                  else if i.1 = k then y + 1
                  else prev
                let bdArg : Fin (k + 1) → Nat := fun i =>
                  if h : i.1 < k then u ⟨i.1, h⟩
                  else y + 1
                have hprev_len : bitLen prev ≤ C_out * L ^ dOut := by
                  have h1 := hBrnLen u ((y + 1) / 2)
                  exact Nat.le_trans h1
                    (Nat.mul_le_mul_left _
                      (Nat.le_trans (Nat.pow_le_pow_left hLdiv dLen)
                        (Nat.pow_le_pow_right hLpos (Nat.le_max_right 1 dLen))))
                have hstepArg_len : maxBitLen stepArg + 1 ≤ (C_out + 1) * L ^ dOut := by
                  have hLle : L ≤ L ^ dOut := by
                    have h1 : 1 ≤ dOut := Nat.le_max_left 1 dLen
                    calc L = L ^ 1 := (Nat.pow_one L).symm
                      _ ≤ L ^ dOut := Nat.pow_le_pow_right hLpos h1
                  have hmb' : maxBitLen stepArg ≤ C_out * L ^ dOut + (L - 1) := by
                    apply maxNatTuple_le
                    intro i
                    by_cases h1 : i.1 < k
                    · simp only [stepArg, h1, ↓reduceDIte]
                      have hle : bitLen (u ⟨i.1, h1⟩) ≤ L - 1 :=
                        Nat.le_trans (le_maxNatTuple (fun j => bitLen (u j)) ⟨i.1, h1⟩)
                          (Nat.le_max_left _ _)
                      exact Nat.le_trans hle (Nat.le_add_left _ _)
                    · by_cases h2 : i.1 = k
                      · simp only [stepArg]
                        rw [dif_neg h1, if_pos h2]
                        have hle : bitLen (y + 1) ≤ L - 1 := Nat.le_max_right _ _
                        exact Nat.le_trans hle (Nat.le_add_left _ _)
                      · simp only [stepArg]
                        rw [dif_neg h1, if_neg h2]
                        exact Nat.le_trans hprev_len (Nat.le_add_right _ _)
                  have hadd : C_out * L ^ dOut + (L - 1) + 1 = C_out * L ^ dOut + L := by omega
                  rw [Nat.add_mul, Nat.one_mul]
                  exact Nat.le_trans (Nat.add_le_add_right hmb' 1)
                    (by rw [hadd]; exact Nat.add_le_add_left hLle _)
                have hstep_cost : (if (y + 1) % 2 = 0 then cobhamTime step0 stepArg else cobhamTime step1 stepArg) ≤
                    C_step * (C_out + 1) ^ dStep * L ^ Dstep := by
                  have hpow_step : (maxBitLen stepArg + 1) ^ dStep ≤
                      (C_out + 1) ^ dStep * L ^ (dOut * dStep) := by
                    have h1 := Nat.pow_le_pow_left hstepArg_len dStep
                    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
                    exact h1
                  have hD : dOut * dStep ≤ Dstep :=
                    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
                  by_cases hpar : (y + 1) % 2 = 0
                  · simp only [hpar, ↓reduceIte]
                    have h0 := (hCs0 stepArg).2
                    have h0' : cobhamTime step0 stepArg ≤
                        C_step * (maxBitLen stepArg + 1) ^ dStep :=
                      Nat.le_trans h0
                        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left Cs0 Cs1))
                          (Nat.mul_le_mul_left _
                            (Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _))
                              (Nat.le_max_left _ _))))
                    have h1 := Nat.le_trans h0' (Nat.mul_le_mul_left C_step hpow_step)
                    rw [← Nat.mul_assoc] at h1
                    exact Nat.le_trans h1
                      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos hD))
                  · simp only [hpar, ↓reduceIte]
                    have h0 := (hCs1 stepArg).2
                    have h0' : cobhamTime step1 stepArg ≤
                        C_step * (maxBitLen stepArg + 1) ^ dStep :=
                      Nat.le_trans h0
                        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right Cs0 Cs1))
                          (Nat.mul_le_mul_left _
                            (Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _))
                              (Nat.le_max_right _ _))))
                    have h1 := Nat.le_trans h0' (Nat.mul_le_mul_left C_step hpow_step)
                    rw [← Nat.mul_assoc] at h1
                    exact Nat.le_trans h1
                      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos hD))
                have hbdArg_len : maxBitLen bdArg + 1 ≤ L := by
                  apply Nat.succ_le_succ
                  apply maxNatTuple_le
                  intro i
                  by_cases hi : i.1 < k
                  · simp only [bdArg, hi, ↓reduceDIte]
                    exact Nat.le_trans (le_maxNatTuple (fun j => bitLen (u j)) ⟨i.1, hi⟩)
                      (Nat.le_max_left _ _)
                  · simp only [bdArg, hi, ↓reduceDIte]
                    exact Nat.le_max_right _ _
                have hbd_time : cobhamTime bound bdArg ≤ Cbd * L ^ Dstep := by
                  exact Nat.le_trans (hCbd bdArg).2
                    (Nat.mul_le_mul_left _
                      (Nat.le_trans (Nat.pow_le_pow_left hbdArg_len (timeDeg bound))
                        (Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _))))
                have hbd_len : bitLen (evalCobham bound bdArg) ≤ Cbd * L ^ Dstep := by
                  exact Nat.le_trans (hCbd bdArg).1
                    (Nat.mul_le_mul_left _
                      (Nat.le_trans (Nat.pow_le_pow_left hbdArg_len (lenDeg bound))
                        (Nat.pow_le_pow_right hLpos
                          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))
                have h1le : 1 ≤ 1 * L ^ Dstep := by
                  rw [Nat.one_mul]
                  exact Nat.pow_pos hLpos
                have hone_step :
                    (if (y + 1) % 2 = 0 then cobhamTime step0 stepArg else cobhamTime step1 stepArg) +
                      cobhamTime bound bdArg + bitLen (evalCobham bound bdArg) + 1 ≤
                    K * L ^ Dstep := by
                  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hstep_cost hbd_time) hbd_len) h1le
                  have hfac : C_step * (C_out + 1) ^ dStep * L ^ Dstep + Cbd * L ^ Dstep +
                      Cbd * L ^ Dstep + 1 * L ^ Dstep = K * L ^ Dstep := by
                    simp only [K, Nat.add_mul]
                  rw [hfac] at hsum
                  exact hsum
                have htot := Nat.add_le_add hrec_ih hone_step
                have hrhs : cobhamTime base u + bitLen ((y + 1) / 2) * (K * L ^ Dstep) + K * L ^ Dstep =
                    cobhamTime base u + bitLen (y + 1) * (K * L ^ Dstep) := by
                  rw [bitLen_succ y, Nat.succ_mul (bitLen ((y + 1) / 2)) (K * L ^ Dstep), Nat.add_assoc]
                rw [← hrhs]
                have hlhs_assoc :
                    evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1)
                      (evalCobham bound) (cobhamTime base) (cobhamTime step0) (cobhamTime step1)
                      (cobhamTime bound) u ((y + 1) / 2) +
                    (if (y + 1) % 2 = 0 then cobhamTime step0 stepArg else cobhamTime step1 stepArg) +
                    cobhamTime bound bdArg + bitLen (evalCobham bound bdArg) + 1 =
                    evalBrnTime (evalCobham base) (evalCobham step0) (evalCobham step1)
                      (evalCobham bound) (cobhamTime base) (cobhamTime step0) (cobhamTime step1)
                      (cobhamTime bound) u ((y + 1) / 2) +
                    ((if (y + 1) % 2 = 0 then cobhamTime step0 stepArg else cobhamTime step1 stepArg) +
                      cobhamTime bound bdArg + bitLen (evalCobham bound bdArg) + 1) := by
                  omega
                rw [hlhs_assoc]
                exact htot
      refine ⟨C, fun v => ?_⟩
      let u : Fin k → Nat := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let y : Nat := v ⟨k, Nat.lt_succ_self k⟩
      have hmax_eq : maxBitLen v = Nat.max (maxBitLen u) (bitLen y) := rfl
      let L := maxBitLen v + 1
      have hLpos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      constructor
      · simp only [evalCobham, lenDeg]
        have h1 := hBrnLen u y
        rw [← hmax_eq] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      · simp only [cobhamTime, timeDeg]
        have h1 := hBrnTime u y
        rw [← hmax_eq] at h1
        let Dtot := Nat.max (timeDeg base) (Dstep + 1)
        have hbase_t : cobhamTime base u ≤ Cbase * L ^ Dtot := by
          have hmu : maxBitLen u + 1 ≤ L := by
            dsimp [L]
            rw [hmax_eq]
            exact Nat.succ_le_succ (Nat.le_max_left _ _)
          exact Nat.le_trans (hCbase u).2
            (Nat.mul_le_mul_left _
              (Nat.le_trans (Nat.pow_le_pow_left hmu (timeDeg base))
                (Nat.pow_le_pow_right hLpos (Nat.le_max_left _ _))))
        have hloop_t : bitLen y * (K * L ^ Dstep) ≤ K * L ^ Dtot := by
          have hby : bitLen y ≤ L := by
            dsimp [L]
            rw [hmax_eq]
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
          have hstep1 : bitLen y * (K * L ^ Dstep) ≤ L * (K * L ^ Dstep) :=
            Nat.mul_le_mul_right _ hby
          have heq1 : L * (K * L ^ Dstep) = K * L ^ (Dstep + 1) := by
            rw [Nat.pow_succ]
            ac_rfl
          rw [heq1] at hstep1
          exact Nat.le_trans hstep1
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_max_right _ _)))
        have hsum : cobhamTime base u + bitLen y * (K * L ^ Dstep) ≤ (Cbase + K) * L ^ Dtot := by
          have hadd := Nat.add_le_add hbase_t hloop_t
          rwa [← Nat.add_mul] at hadd
        exact Nat.le_trans h1
          (Nat.le_trans hsum (Nat.mul_le_mul_right _ (Nat.le_max_right C_out (Cbase + K))))

/-!
## Part 3: Strict Infinite Fixed-Degree Hierarchy
-/

private def polySmash : Nat → Cobham 1
  | 0 => Cobham.proj ⟨0, by decide⟩
  | d + 1 => Cobham.smash (Cobham.proj ⟨0, by decide⟩) (polySmash d)

private theorem lenDeg_polySmash : ∀ d : Nat, lenDeg (polySmash d) = d + 1
  | 0 => rfl
  | d + 1 => by
      simp only [polySmash, lenDeg, lenDeg_polySmash d]
      omega

private theorem bitLen_polySmash_ge : ∀ (d x : Nat),
    (bitLen x) ^ (d + 1) ≤ bitLen (evalCobham (polySmash d) (fun _ => x))
  | 0, x => by
      simp [polySmash, evalCobham]
  | d + 1, x => by
      simp only [polySmash, evalCobham, bitLen_smashHF]
      have ih := bitLen_polySmash_ge d x
      have hpow : (bitLen x) ^ (d + 2) = bitLen x * (bitLen x) ^ (d + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.le_trans (Nat.mul_le_mul_left (bitLen x) ih) (Nat.le_succ _)

private theorem strict_degree_hierarchy (d : Nat) :
    ∃ P : Cobham 1, lenDeg P = d + 1 ∧
      ∀ f : Cobham 1, lenDeg f ≤ d →
        ∃ x : Nat, bitLen (evalCobham f (fun _ => x)) < bitLen (evalCobham P (fun _ => x)) := by
  refine ⟨polySmash d, lenDeg_polySmash d, fun f hf => ?_⟩
  rcases cobham_bounds f with ⟨C, hC⟩
  let m := C * 2 ^ d + 1
  refine ⟨2 ^ m, ?_⟩
  have h1 := (hC (fun _ => 2 ^ m)).1
  have hmb : maxBitLen (fun _ : Fin 1 => 2 ^ m) = m + 1 := by
    simp [maxBitLen, maxNatTuple, bitLen_two_pow]
  rw [hmb] at h1
  have hpow_le : (m + 2) ^ lenDeg f ≤ (m + 2) ^ d :=
    Nat.pow_le_pow_right (by omega) hf
  have h2 : bitLen (evalCobham f (fun _ => 2 ^ m)) ≤ C * (m + 2) ^ d :=
    Nat.le_trans h1 (Nat.mul_le_mul_left C hpow_le)
  have h3 : (m + 2) ^ d ≤ (2 * (m + 1)) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have h4 : C * (m + 2) ^ d ≤ (C * 2 ^ d) * (m + 1) ^ d := by
    have := Nat.mul_le_mul_left C h3
    rw [Nat.mul_pow, ← Nat.mul_assoc] at this
    exact this
  have h5 : (C * 2 ^ d) * (m + 1) ^ d < (m + 1) * (m + 1) ^ d := by
    have hlt : C * 2 ^ d < m + 1 := by omega
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (Nat.succ_pos m))
  have h6 : (m + 1) * (m + 1) ^ d = (bitLen (2 ^ m)) ^ (d + 1) := by
    rw [bitLen_two_pow, Nat.pow_succ, Nat.mul_comm]
  rw [h6] at h5
  exact Nat.lt_of_le_of_lt (Nat.le_trans h2 h4) (Nat.lt_of_lt_of_le h5 (bitLen_polySmash_ge d (2 ^ m)))

/-!
## Part 4: Strict Separation from Exponential Time
-/

private theorem sq_le_two_pow : ∀ {t : Nat}, 4 ≤ t → t * t ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases h4 : 4 ≤ t
      · have hih := ih h4
        have hstep : (t + 1) * (t + 1) ≤ 2 * (t * t) := by
          have : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          have h2t : 2 * t + 1 ≤ t * t := by
            have h4t : 4 * t ≤ t * t := Nat.mul_le_mul_right t h4
            omega
          omega
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hih)
      · have ht4 : t + 1 = 4 := by omega
        rw [ht4]
        decide

private theorem poly_lt_two_pow (C d : Nat) : ∃ m : Nat, C * (m + 2) ^ d < 2 ^ m := by
  let t := C + d + 4
  let m := d * t + C
  refine ⟨m, ?_⟩
  have ht4 : 4 ≤ t := by omega
  have hsq : t * t ≤ 2 ^ t := sq_le_two_pow ht4
  have hm2 : m + 2 ≤ t * t := by
    have h1 : d * t + (C + 2) * t = (d + C + 2) * t := by rw [← Nat.add_mul, Nat.add_assoc]
    have h2 : C + 2 ≤ (C + 2) * t := Nat.le_mul_of_pos_right (C + 2) (by omega)
    have h3 : (d + C + 2) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hpow : (m + 2) ^ d ≤ 2 ^ (t * d) := by
    have h1 := Nat.pow_le_pow_left (Nat.le_trans hm2 hsq) d
    rwa [← Nat.pow_mul] at h1
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hpos : 0 < (m + 2) ^ d := Nat.pow_pos (by omega)
  have hlt : C * (m + 2) ^ d < 2 ^ C * (m + 2) ^ d := Nat.mul_lt_mul_of_pos_right hC hpos
  have hle : 2 ^ C * (m + 2) ^ d ≤ 2 ^ C * 2 ^ (t * d) := Nat.mul_le_mul_left _ hpow
  have heq : 2 ^ C * 2 ^ (t * d) = 2 ^ m := by
    rw [← Nat.pow_add, Nat.add_comm, Nat.mul_comm]
  rw [heq] at hle
  exact Nat.lt_of_lt_of_le hlt hle

private theorem exp_not_cobham :
    ¬ ∃ f : Cobham 1, ∀ n : Nat, evalCobham f (fun _ => n) = 2 ^ n := by
  rintro ⟨f, hf⟩
  rcases cobham_bounds f with ⟨C, hC⟩
  rcases poly_lt_two_pow C (lenDeg f) with ⟨m, hm⟩
  have h1 := (hC (fun _ => 2 ^ m)).1
  have hmb : maxBitLen (fun _ : Fin 1 => 2 ^ m) = m + 1 := by
    simp [maxBitLen, maxNatTuple, bitLen_two_pow]
  rw [hf (2 ^ m), bitLen_two_pow, hmb] at h1
  have h12 : m + 1 + 1 = m + 2 := rfl
  rw [h12] at h1
  omega

end OMA.P_mo_265546

theorem OMA.solution : type_of% @OMA.S_mo_265546.main :=
  ⟨⟨OMA.P_mo_265546.lt_two_pow_bitLen,
    fun _ _ h => OMA.P_mo_265546.bitLen_mono h,
    OMA.P_mo_265546.bitLen_two_mul_add_one,
    OMA.P_mo_265546.bitLen_smashHF⟩,
   fun _ f => OMA.P_mo_265546.cobham_bounds f,
   OMA.P_mo_265546.strict_degree_hierarchy,
   OMA.P_mo_265546.exp_not_cobham⟩
